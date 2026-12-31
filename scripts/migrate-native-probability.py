#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Rewrite Lean sources from VCVio's discrete probability API to its measure-based API.

Usage:
  uv run --no-project --python 3.12 python scripts/migrate-native-probability.py [--dry-run] PATH...

Use --from-tag OLD --to-tag NEW to apply only the upgrades of the releases after OLD up to
NEW: the import moves in each release's note `docs/upgrades/<tag>.md` and the source rewrites
`CODE_MIGRATIONS` registers for it.

Each PATH is a Lean file or a directory searched recursively for `*.lean`. Files are rewritten
in place unless `--dry-run` is given, in which case a unified diff is printed instead.

Rewrites:
- legacy events: `Pr[= a | mx]` and `Pr[(· = a) | mx]` become `Pr{let x ← mx}[x = a]`;
  `Pr[fun x => p | mx]` becomes `Pr{let x ← mx}[p]`; `Pr[p | mx]` becomes `Pr{let x ← mx}[p x]`;
  `Pr[⊥ | mx]` becomes `prFail mx`;
- singleton events `Pr{mx}[= a]` of earlier versions become `Pr{let x ← mx}[x = a]`;
- bare draws `Pr{x ← e}[…]` become the `do` statements `Pr{let x ← e}[…]`, parenthesizing a
  right-hand side that spans several lines;
- `GameEquiv` becomes `EvalDistEq` and `≡ₚ` becomes `=ᵈ`;
- oracle answer-type binders `[∀ t, MeasurableSpace (spec.Range t)]`,
  `[∀ t, DiscreteMeasurableSpace (spec.Range t)]` and `[∀ t, MeasurableSingletonClass …]` are
  deleted, with the `omit … in` and `variable` lines they leave empty;
- `IsProbabilitySpec` and `IsUniformSpec` binders become `OracleSpec.AnswerMeasure` and
  `OracleSpec.UniformAnswerMeasure`, and `IsUniformSpec.ofFintypeInhabited` becomes
  `UniformAnswerMeasure.ofFiniteNonempty`;
- equations of output distributions `𝒮[A] = 𝒮[B]` become `A =ᵈ B`;
- renamed declarations (`RENAMES`), including the names of the measure API's first release
  (`IsMeasureSpec`, `MeasureDistEquiv`, `MeasureSemanticsVia`, `MeasureProgramLogic`, the
  `Qualitative` and `Quantitative` readings), and removed or moved modules (`MODULES`).

Everything the script cannot rewrite is reported as `path:line: …` with a pointer into
`docs/agents/probability-migration.md`. The exit status is 0 whether or not anything was
reported; the build is the judge of the result.
"""

from __future__ import annotations

import argparse
import difflib
import re
import sys
from pathlib import Path
from typing import Callable, NamedTuple

from lean_source_tokens import token_matches

GUIDE = "docs/agents/probability-migration.md"

# Declarations renamed between the discrete API and the measure API, keyed by the old name.
# A chain of renames is recorded by its final name.
RENAMES: dict[str, str] = {
    # Probability heads.
    "AdvBound.of_tvDist": "AdvBound.of_measureETVDist",
    "AdvBound.of_gameEquiv": "AdvBound.of_evalDistEq",
    # Failure probability.
    "probFailure": "prFail",
    "probFailure_le_one": "prFail_le_one",
    "probFailure_ne_top": "prFail_ne_top",
    "probFailure_pure": "prFail_pure",
    "probFailure_failure": "prFail_failure",
    "probFailure_map": "prFail_map",
    "le_probEvent_iff_triple_indicator": "le_prEvent_iff_triple_indicator",
    "le_probEvent_isSome_contextFork": "le_prEvent_isSome_contextFork",
    "le_probEvent_isSome_seededFork": "le_prEvent_isSome_seededFork",
    "le_probEvent_isSome_seededFork_sq": "le_prEvent_isSome_seededFork_sq",
    "le_probOutput_iff_triple_indicator": "le_prEvent_iff_triple_indicator",
    "le_probOutput_seededFork": "le_prEvent_seededFork",
    "probEvent_adaptivePrefixRunFrom_le": "prEvent_adaptivePrefixRunFrom_le",
    "probEvent_bind_eq_sum_fintype": "prEvent_bind_eq_sum_fintype",
    "probEvent_bind_le_add_bad_disagree": "prEvent_bind_le_add_bad_disagree",
    "probEvent_bind_le_add_bad_of_disagree": "prEvent_bind_le_add_bad_of_disagree",
    "probEvent_bind_le_add_bad_of_disagree'": "prEvent_bind_le_add_bad_of_disagree'",
    "probEvent_bind_le_add_of_disagree": "prEvent_bind_le_add_of_disagree",
    "probEvent_bind_le_probEvent_add": "prEvent_bind_le_prEvent_add",
    "probEvent_cacheCollision_le_birthday": "prEvent_cacheCollision_le_birthday",
    "probEvent_cacheCollision_le_birthday_total": "prEvent_cacheCollision_le_birthday_total",
    "probEvent_cacheCollision_le_birthday_total_tight":
        "prEvent_cacheCollision_le_birthday_total_tight",
    "probEvent_cache_has_value_le": "prEvent_cache_has_value_le",
    "probEvent_cache_has_value_le_of_noCollision": "prEvent_cache_has_value_le_of_noCollision",
    "probEvent_cache_has_value_le_of_unique_preimage":
        "prEvent_cache_has_value_le_of_unique_preimage",
    "probEvent_cache_hits_targets_le_of_noCollision":
        "prEvent_cache_hits_targets_le_of_noCollision",
    "probEvent_cache_hits_targets_le_of_noCollision_homogeneous":
        "prEvent_cache_hits_targets_le_of_noCollision_homogeneous",
    "probEvent_cache_hits_targets_le_of_unique_preimage":
        "prEvent_cache_hits_targets_le_of_unique_preimage",
    "probEvent_cost_gt_le_expectedCost_div": "prEvent_cost_gt_le_expectedCost_div",
    "probEvent_cost_gt_mul_le_expectedCost": "prEvent_cost_gt_mul_le_expectedCost",
    "probEvent_dist_simulateQ_mono": "prEvent_dist_simulateQ_mono",
    "probEvent_eq_one_simulateQ_randomOracle_run_iff":
        "prEvent_eq_one_simulateQ_randomOracle_run_iff",
    "probEvent_eq_one_simulateQ_romImpl_run_iff": "prEvent_eq_one_simulateQ_romImpl_run_iff",
    "probEvent_eq_wp_indicator": "prEvent_eq_wp_indicator",
    "probEvent_eq_wp_propInd": "prEvent_eq_wp_propInd",
    "probEvent_le_of_relTriple": "prEvent_le_of_relTriple",
    "probEvent_le_of_relTriple_simulateQ_run": "prEvent_le_of_relTriple_simulateQ_run",
    "probEvent_logCollision_le_birthday_total": "prEvent_logCollision_le_birthday_total",
    "probEvent_logCollision_le_birthday_total_tight":
        "prEvent_logCollision_le_birthday_total_tight",
    "probEvent_log_entry_eq_le": "prEvent_log_entry_eq_le",
    "probEvent_log_output_heq_le": "prEvent_log_output_heq_le",
    "probEvent_log_output_match_le": "prEvent_log_output_match_le",
    "probEvent_marginal_simulateQ_mono": "prEvent_marginal_simulateQ_mono",
    "probEvent_mem_support": "prEvent_mem_support",
    "probEvent_mono": "prEvent_mono",
    "probEvent_onlineAdaptivePrefixRunFrom_le": "prEvent_onlineAdaptivePrefixRunFrom_le",
    "probEvent_onlineAdaptivePrefixRunFrom_logged_le":
        "prEvent_onlineAdaptivePrefixRunFrom_logged_le",
    "probEvent_pair_collision_le": "prEvent_pair_collision_le",
    "probEvent_stablePhaseRunFrom_exact_le": "prEvent_stablePhaseRunFrom_exact_le",
    "probEvent_stablePhaseRunFrom_le": "prEvent_stablePhaseRunFrom_le",
    "probEvent_stablePhaseRunFrom_logged_le": "prEvent_stablePhaseRunFrom_logged_le",
    "probEvent_val_gt_uniformSample": "prEvent_val_gt_uniformSample",
    "probEvent_withQueryLog_stablePhase_le": "prEvent_withQueryLog_stablePhase_le",
    "probOutput_fresh_cachingOracle_query": "prEvent_fresh_cachingOracle_query",
    "probOutput_generateSeed": "prEvent_generateSeed",
    "probOutput_generateSeed_cons_eq_mul": "prEvent_generateSeed_cons_eq_mul",
    "probOutput_generateSeed_prependValues": "prEvent_generateSeed_prependValues",
    "probOutput_replicate_uniformSample": "prEvent_replicate_uniformSample",
    "probOutput_uniformSample_fun_eval": "prEvent_uniformSample_fun_eval",
    "probOutput_decide_eq_uniformBool_half": "evalDist_decide_eq_uniformBool_half",
    "probOutput_xor_uniform": "evalDist_xor_uniform",
    "probOutput_pair_xor_uniform": "evalDist_pair_xor_uniform",
    "sum_probEvent_option_map_eq_some_le_isSome": "sum_prEvent_option_map_eq_some_le_isSome",
    "triple_probEvent_eq_one": "triple_prEvent_eq_one",
    "triple_probEvent_indicator": "triple_prEvent_indicator",
    "triple_probOutput_eq_one": "triple_prEvent_eq_one",
    "triple_probOutput_indicator": "triple_prEvent_indicator",
    "triple_propInd_iff_le_probEvent": "triple_propInd_iff_le_prEvent",
    "triple_propInd_iff_probEvent_eq_one": "triple_propInd_iff_prEvent_eq_one",
    "tvDist_simulateQ_le_probEvent_bad": "measureETVDist_simulateQ_run'_le_prEvent_bad",
    # Identical-until-bad and per-query slack.
    "tvDist_simulateQ_run_le_probEvent_output_bad": "measureETVDist_simulateQ_run_le_prEvent_bad",
    "tvDist_simulateQ_le_qeps_plus_probEvent_output_bad":
        "measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad",
    "tvDist_simulateQ_run_le_queryBound_mul_slack_plus_probEvent_bad":
        "measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad",
    "tvDist_simulateQ_le_queryBound_mul_slack_plus_probEvent_bad":
        "measureETVDist_simulateQ_run'_le_queryBoundP_mul_add_prEvent_bad",
    "tvDist_simulateQ_run_le_queryBoundP_mul": "measureETVDist_simulateQ_run_le_queryBoundP_mul",
    "ofReal_tvDist_simulateQ_run_le_expectedQuerySlack_plus_probEvent_output_bad":
        "measureETVDist_simulateQ_run_le_expectedQuerySlack_add_prEvent_bad",
    "ofReal_tvDist_simulateQ_le_expectedQuerySlack_plus_probEvent_output_bad":
        "measureETVDist_simulateQ_run'_le_expectedQuerySlack_add_prEvent_bad",
    "ofReal_tvDist_simulateQ_run_le_queryBound_mul_slack_plus_probEvent_bad":
        "measureETVDist_simulateQ_run_le_queryBoundP_mul_add_prEvent_bad",
    "probEvent_bad_simulateQ_run_le_expectedQuerySlack":
        "prEvent_bad_simulateQ_run_le_expectedQuerySlack",
    "advantage_le_expectedQuerySlack_plus_probEvent_bad":
        "advantage_le_expectedQuerySlack_add_prEvent_bad",
    "advantage_le_expectedQuerySlack_plus_probEvent_bad_of_inv":
        "advantage_le_expectedQuerySlack_add_prEvent_bad_of_inv",
    "advantage_le_expectedQuerySlack_plus_probEvent_bad_of_inv_preserved":
        "advantage_le_expectedQuerySlack_add_prEvent_bad_of_inv_preserved",
    "advantage_le_queryBound_mul_slack_plus_probEvent_bad":
        "advantage_le_queryBound_mul_slack_add_prEvent_bad",
    # Coinductive responders.
    "ofStateQueryImpl": "ofQueryImpl",
    "ofStateQueryImpl_state": "ofQueryImpl_state",
    "answerSPMF": "answerComp",
    "answerSPMF_ofSPMF": "answerComp_ofQueryImpl",
    "answerKernel_eq_toMeasure": "answerKernel_eq_evalDist",
    "stepAgainstKernel_eq_toMeasure": "stepAgainstKernel_eq_evalDist",
    "iterateAgainstKernel_eq_toMeasure": "iterateAgainstKernel_eq_evalDist",
    "probOutput_none_runWithInput": "prEvent_none_runWithInput",
    # Fiat–Shamir and ML-DSA zero knowledge.
    "cmaReal_probEvent_bad_eq_zero": "cmaReal_prEvent_bad_eq_zero",
    "cmaReal_cmaSim_tv_sign_le_cmaSignEpsCore_of_valid":
        "cmaReal_cmaSim_measureETVDist_sign_le_cmaSignEpsCore_of_valid",
    "cmaReal_cmaSim_tv_costly_le_cmaSignEpsCore_of_valid":
        "cmaReal_cmaSim_measureETVDist_costly_le_cmaSignEpsCore_of_valid",
    "evalSPMF_honest_pregate": "honest_pregate_evalDistEq",
    "evalSPMF_honestExecution_eq_gated": "honestExecution_evalDistEq_gated",
    # Equality in distribution.
    "GameEquiv.prEvent_eq": "EvalDistEq.prEvent_eq",
    "GameEquiv.rfl": "EvalDistEq.rfl",
    "GameEquiv.symm": "EvalDistEq.symm",
    "GameEquiv.trans": "EvalDistEq.trans",
    "GameEquiv.bind_congr": "EvalDistEq.bind_congr",
    "GameEquiv.map_congr": "EvalDistEq.map_congr",
    "GameEquiv.of_approxRelTriple_zero": "evalDistEq_of_approxRelTriple_zero",
    "GameEquiv.map_uniformSample_bij": "SampleableType.map_uniformSample_evalDistEq_of_bijective",
    "evalDist_eq_of_approxRelTriple_zero": "evalDistEq_of_approxRelTriple_zero",
    "evalDist_eq_of_forall_prEvent_eq": "evalDistEq_of_forall_prEvent_eq_output",
    "evalSPMF_eq_of_relTriple_eqRel": "evalDistEq_of_relTriple_eqRel",
    "evalSPMF_map_eq_of_relTriple": "evalDistEq_map_of_relTriple",
    "evalDist_map_eq_of_relTriple": "evalDistEq_map_of_relTriple",
    "evalSPMF_generateSeed_eq_of_countEq": "evalDistEq_generateSeed_of_countEq",
    "evalDist_generateSeed_eq_of_countEq": "evalDistEq_generateSeed_of_countEq",
    "evalDist_generateSeed_eq_prependValues": "evalDistEq_generateSeed_prependValues",
    "evalDist_liftComp_generateSeed_eq_prependValues":
        "evalDistEq_liftComp_generateSeed_prependValues",
    "evalDist_liftComp_generateSeed_takeAtIndex_run'":
        "evalDistEq_liftComp_generateSeed_takeAtIndex_run'",
    "probOutput_simulateQ_run_eq_of_impl_eq_queryBound":
        "evalDistEq_simulateQ_run_of_impl_eq_queryBound",
    "evalDist_simulateQ_run_eq_of_impl_eq_queryBound":
        "evalDistEq_simulateQ_run_of_impl_eq_queryBound",
    "evalSPMF_step_commute_tape": "evalDistEq_step_commute_tape",
    "evalDist_step_commute_tape": "evalDistEq_step_commute_tape",
    "evalSPMF_uniformSample_vector_succ": "evalDistEq_uniformSample_vector_succ",
    "evalDist_uniformSample_vector_succ": "evalDistEq_uniformSample_vector_succ",
    "relTriple_eqRel_of_evalSPMF_eq": "relTriple_eqRel_of_evalDistEq",
    "relTriple_eqRel_of_probOutput_eq": "relTriple_eqRel_of_evalDistEq",
    "relTriple_eqRel_of_evalDist_eq": "relTriple_eqRel_of_evalDistEq",
    "relTriple_of_evalSPMF_eq": "relTriple_of_evalDistEq",
    "relTriple_of_evalDist_eq": "relTriple_of_evalDistEq",
    "relTriple_of_evalSPMF_eq_left": "relTriple_of_evalDistEq_left",
    "relTriple_of_evalDist_eq_left": "relTriple_of_evalDistEq_left",
    "relTriple_of_evalSPMF_eq_right": "relTriple_of_evalDistEq_right",
    "relTriple_of_evalDist_eq_right": "relTriple_of_evalDistEq_right",
    "relTriple_simulateQ_run'_of_impl_evalSPMF_eq": "relTriple_simulateQ_run'_of_impl_evalDistEq",
    "relTriple_simulateQ_run'_of_impl_evalDist_eq": "relTriple_simulateQ_run'_of_impl_evalDistEq",
    "support_eq_of_evalDist_eq": "support_eq_of_evalDistEq",
    "measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDist_eq":
        "measureETVDist_simulateQ_run'_le_prEvent_bad_of_evalDistEq",
    "evalSPMF_simulateQ_run_congr": "evalDist_simulateQ_run_congr",
    # Discrete answer measures.
    "evalDist_liftM_query_eq_uniformOn_top": "evalDist_liftM_query_uniform",
    "evalDist_simulateQ_run_congr_of_forall": "evalDist_simulateQ_run_congr",
    "evalDist_liftComp_of_evalDist": "evalDist_liftComp_of_evalDistEq",
    "wp_liftComp_of_evalDist": "wp_liftComp_of_evalDistEq",
    # Classes.
    "IsUniformSpec.ofFintypeInhabited": "UniformAnswerMeasure.ofFiniteNonempty",
    "GameEquiv": "EvalDistEq",
    # Lemmas the measure API's first release renamed after this table was written.
    "tsum_probOutput_bind_mul": "OracleComp.tsum_prEvent_bind_mul",
    "tsum_probOutput_pure_mul": "OracleComp.tsum_prEvent_pure_mul",
    "tsum_probOutput_map_mul": "OracleComp.tsum_prEvent_map_mul",
    "probOutput_ne_zero_of_mem_support": "OracleComp.prEvent_ne_zero_of_mem_support",
    "probEvent_uniformSample": "SampleableType.prEvent_uniformSample",
    "probEvent_or_le": "prEvent_or_le",
    "probEvent_le_of_eq_bind_hiddenReadList": "prEvent_le_of_eq_bind_hiddenReadList",
    "probEvent_bind_fire_le_of_gen": "prEvent_bind_fire_le_of_gen",
    "SPMFSemantics.withStateOracle": "SemanticsVia.withStateOracle",
    # Names of the measure API's first release: the qualifiers that set it apart from the
    # discrete layer are gone with that layer. Only library names are mapped; names local to
    # the test libraries are not downstream API. Answer measures.
    "IsUniformMeasureSpec": "UniformAnswerMeasure",
    "IsMeasureSpec": "AnswerMeasure",
    "toIsMeasureSpec": "toAnswerMeasure",
    "instIsUniformMeasureSpecChalSingleton": "instUniformAnswerMeasureChalSingleton",
    "unitArrowSpecIsUniformMeasureSpec": "unitArrowSpecUniformAnswerMeasure",
    "fairCoinMeasureSpec": "fairCoinAnswerMeasure",
    "simulateQ_probHandler": "simulateQ_uniformHandler",
    "probHandler": "uniformHandler",
    # Equality in distribution of packages, and bundled semantics.
    "MeasureDistEquiv₀": "DistEquiv₀",
    "MeasureDistEquiv": "DistEquiv",
    "measureDistEquiv_dhToLR_left_link_real_eq_elgamalLR_left":
        "distEquiv_dhToLR_left_link_real_eq_elgamalLR_left",
    "measureDistEquiv_dhToLR_right_link_real_eq_elgamalLR_right":
        "distEquiv_dhToLR_right_link_real_eq_elgamalLR_right",
    "measureDistEquiv_dhToLR_link_rand_swap": "distEquiv_dhToLR_link_rand_swap",
    "MeasureSemanticsVia": "SemanticsVia",
    "toMeasureSemanticsVia": "toSemanticsVia",
    # Symmetric encryption with explicit semantics, and the restricted Schnorr statement.
    "measureComplete": "completeWith",
    "measureComplete_iff_completeKernel_eq_dirac": "completeWith_iff_completeKernel_eq_dirac",
    "measureComplete_toSymmEncAlg": "completeWith_toSymmEncAlg",
    "coinOneTimePad_measureComplete": "coinOneTimePad_completeWith",
    "measurePerfectSecrecyAt": "ciphertextRowsEqualWith",
    "measurePerfectSecrecyAt_iff_kernel_rows_eq": "ciphertextRowsEqualWith_iff_kernel_rows_eq",
    "measurePerfectSecrecyAt_of_constant": "ciphertextRowsEqualWith_of_constant",
    "coinOneTimePad_measurePerfectSecrecyAt": "coinOneTimePad_ciphertextRowsEqualWith",
    "restrictedSigma_hvzk_measure": "restrictedSigma_hvzk",
    # The expectation interpretation and the unary readings.
    "MeasureProgramLogic.toMAlgOrdered": "ExpectationWP.algebra",
    "MeasureProgramLogic.Probabilistic.toMAlgOrdered": "ExpectationWP.Probabilistic.algebra",
    "MeasureProgramLogic.Quantitative": "ExpectationWP.Lower",
    "MeasureProgramLogic": "ExpectationWP",
    "OracleComp.Qualitative": "OracleComp.Necessary",
    "OracleComp.Quantitative": "OracleComp.Lower",
    # Event lemmas whose measure twins are stated on the singleton shapes the discrete lemmas had.
    "probOutput_bind_eq_tsum": "OracleComp.prEvent_bind_eq_tsum",
    "probEvent_bind_eq_tsum": "OracleComp.prEvent_bind_eq_tsum",
    "tsum_probOutput_eq_one": "OracleComp.tsum_prEvent_eq_one",
    "tsum_probOutput_eq_one'": "OracleComp.tsum_prEvent_eq_one",
    "tsum_probOutput_mul_of_const_on_support": "OracleComp.tsum_prEvent_mul_of_const_on_support",
    "tsum_probOutput_mul_le_add_of_le": "OracleComp.tsum_prEvent_mul_le_add_of_le",
    "probOutput_pure": "prEvent_pure",
    "probEvent_pure": "prEvent_pure",
    "probOutput_map": "prEvent_map",
    "probEvent_map": "prEvent_map",
    "probOutput_map_injective": "prEvent_map_injective",
    "probOutput_def": "prEvent_eq_evalDist_singleton",
    "probOutput_bind_bind_swap": "OracleComp.prEvent_bind_bind_swap",
    "probEvent_bind_bind_swap": "OracleComp.prEvent_bind_bind_swap",
    "probOutput_bind_const": "prEvent_bind_const",
    "probEvent_eq_tsum_ite": "OracleComp.prEvent_eq_tsum_ite",
    "probEvent_bind_le_of_forall_le": "prEvent_bind_le_of_forall_le",
    "probFailure_eq_zero": "OracleComp.prFail_eq_zero",
    # Output measures and equality in distribution.
    "evalSPMF_bind": "evalDist_bind_of_discrete",
    "evalSPMF_map": "evalDist_map_of_discrete",
    "evalSPMF_pure": "evalDist_pure",
    "evalSPMF_map_eq_of_evalSPMF_eq": "EvalDistEq.map",
    "evalDist_map_eq_of_evalDist_eq": "EvalDistEq.map",
    "SPMFSemantics": "SemanticsVia",
    "probEvent_le_of_relTriple_imp": "prEvent_le_of_relTriple",
}

# Renames whose replacement takes the computation explicitly where the removed lemma left every
# argument implicit: an occurrence becomes `(new _)`, so `le_antisymm probEvent_le_one h` and
# `probEvent_le_one.trans h` keep their meaning; a code span in prose keeps the bare name.
EXPLICIT_COMPUTATION_RENAMES: dict[str, str] = {
    "probOutput_ne_top": "prEvent_ne_top",
    "probEvent_ne_top": "prEvent_ne_top",
    "probOutput_le_one": "prEvent_le_one",
    "probEvent_le_one": "prEvent_le_one",
    "probOutput_eq_zero_of_not_mem_support": "prEvent_eq_zero_of_not_mem_support",
    "tsum_probOutput_le_one": "OracleComp.tsum_prEvent_le_one",
    "probOutput_bind_eq_sum_fintype": "prEvent_bind_eq_sum_fintype",
}

# Declarations whose replacement changes the argument shape; reported, not rewritten.
REPORT_NAMES: dict[str, str] = {
    "evalDist_apply_true_le_add_ofReal_boolDistAdvantage":
        "`MeasureTheory.Measure.apply_true_le_add_boolDist 𝒟[pc₀] 𝒟[pc₁]`, in `ℝ≥0∞`",
    "hvzkBoundReal": "`identificationSchemeFull_perfectHVZK` is `PerfectHVZK`, so the bound is `0` "
        "(`IdenSchemeWithAbort.perfectHVZK_iff_hvzk_zero`)",
    "prEvent_congr_of_evalDist_eq":
        "use `(EvalDistEq.of_evalDist_eq h).prEvent_eq p`",
    "evalDist_bind_congr_of_evalDist_eq":
        "use `((EvalDistEq.of_evalDist_eq h).bind_left f).evalDist_eq`",
    "evalDist_map_congr_of_evalDist_eq":
        "use `((EvalDistEq.of_evalDist_eq h).map f).evalDist_eq`",
    "evalDist_simulateQ_run_congr":
        "step hypotheses are now `=ᵈ` (see *Query and handler laws*)",
    "evalDist_simulateQ_run'_eq_of_forall":
        "step hypotheses are now `=ᵈ` (see *Query and handler laws*)",
    "DistEquiv.of_step":
        "step hypotheses are now `=ᵈ` (see *Query and handler laws*)",
    "wp_simulateQ_eq":
        "the per-query hypothesis is now `=ᵈ` (see *Query and handler laws*)",
    "wp_simulateQ_run'_eq":
        "the per-query hypothesis is now `=ᵈ` (see *Query and handler laws*)",
    "evalDist_liftM_query":
        "now gives `(toMeasure t).trim le_top` (see *Query and handler laws*)",
    "prEvent_bind_congr_of_support":
        "now stated for continuations `f g : α → m Prop`; pass `_ _ _ h` and let unification "
        "choose them",
    "prEvent_le_one": "now takes the event computation `mx : m Prop` alone",
    "evalDist_apply_singleton":
        "targets the removed `Pr[= x | mx]`; `prEvent_eq_evalDist_singleton` relates "
        "`Pr{let y ← mx}[y = x]` and `𝒟[mx] {x}`",
    "evalDist_apply_setOf":
        "targets the removed `Pr[p | mx]`; `prEvent_eq_evalDist_of_discrete` relates "
        "`Pr{let x ← mx}[p x]` and `𝒟[mx] {x | p x}`",
    "evalDist_apply_univ":
        "targets the removed `Pr[⊥ | mx]`; `prFail_eq_one_sub_evalDist_univ` relates "
        "`prFail mx` and `𝒟[mx] Set.univ`",
}

# Modules removed from VCVio, keyed by the old module name.
MODULES: dict[str, list[str]] = {
    "VCVio.OracleComp.QueryTracking.LoggingOracle":
        ["VCVio.OracleComp.QueryTracking.LoggingOracle.Core"],
    "VCVio.OracleComp.QueryTracking.CountingOracle":
        ["VCVio.OracleComp.QueryTracking.CountingOracle.Core"],
    "VCVio.OracleComp.QueryTracking.Tracing": ["VCVio.OracleComp.QueryTracking.Tracing.Core"],
    "VCVio.OracleComp.SimSemantics.QueryImpl.Constructions":
        ["VCVio.OracleComp.SimSemantics.QueryImpl.Constructions.Core"],
    "VCVio.OracleComp.SimSemantics.StateT.Basic.Native":
        ["VCVio.OracleComp.SimSemantics.StateT.Basic"],
    "VCVio.OracleComp.Coercions.Add": ["VCVio.OracleComp.Coercions.Add.Basic"],
    "VCVio.OracleComp.Constructions.Fork": ["VCVio.OracleComp.Constructions.Fork.Basic"],
    "VCVio.CryptoFoundations.ForkMeasure":
        ["VCVio.CryptoFoundations.ReplayFork", "VCVio.CryptoFoundations.SeededFork"],
    "VCVio.CryptoFoundations.SymmEncAlg.MeasureCompatibility":
        ["VCVio.CryptoFoundations.SymmEncAlg"],
    "VCVio.EvalDist.TVDist": ["VCVio.EvalDist.MeasureTVDist.Basic"],
    "VCVio.EvalDist.TVDist.Positivity": ["VCVio.EvalDist.MeasureTVDist.Positivity"],
    "VCVio.EvalDist.MeasureTVDist": ["VCVio.EvalDist.MeasureTVDist.Basic"],
    "VCVio.ProgramLogic.Relational.SimulateQ.Epsilon":
        ["VCVio.ProgramLogic.Relational.SimulateQ.UntilBad"],
    "VCVio.EvalDist.Expectation": ["VCVio.ProgramLogic.Unary.HoareTriple"],
    "VCVio.EvalDist.ExpectationMeasure": ["VCVio.ProgramLogic.Unary.HoareTriple"],
    "VCVio.EvalDist.RenyiDivergence": ["ToMathlib.Probability.Divergence.Renyi"],
    "ToMathlib.Probability.ProbabilityMassFunction.RenyiDivergence":
        ["ToMathlib.Probability.Divergence.Renyi"],
    "ToMathlib.Probability.Divergence.RenyiDiscrete":
        ["ToMathlib.Probability.Divergence.RenyiTotalVariation"],
    "ToMathlib.Probability.ProbabilityMassFunction.RadonNikodym":
        ["ToMathlib.Probability.Divergence.Renyi"],
    "ToMathlib.Probability.ProbabilityMassFunction.TotalVariation":
        ["ToMathlib.MeasureTheory.Measure.TotalVariation"],
    "VCVio.StateSeparating.Advantage": ["VCVio.StateSeparating.Advantage.Measure"],
    "VCVio.EvalDist.Monad.Disagreement": ["VCVio.EvalDist.Monad.Disagreement.Measure"],
    "VCVio.EvalDist.Instances.FinRatPMF": ["ToMathlib.ProbabilityTheory.FinRatPMF.Measure"],
    "ToMathlib.ProbabilityTheory.FinRatPMF.PMF": ["ToMathlib.ProbabilityTheory.FinRatPMF.Measure"],
    "VCVio.EvalDist.Instances.ReaderT": ["VCVio.EvalDist.MeasureSemantics"],
    "VCVio.EvalDist.Defs.Semantics": ["VCVio.EvalDist.MeasureSemantics"],
    "ToMathlib.ProbabilityTheory.Coupling":
        ["ToCslib.MeasureTheory.Measure.Coupling",
         "ToMathlib.MeasureTheory.Measure.Coupling.Maximal"],
    "ToMathlib.ProbabilityTheory.OptimalCoupling":
        ["ToCslib.MeasureTheory.Measure.Coupling",
         "ToMathlib.MeasureTheory.Measure.Coupling.Maximal"],
    "VCVio.ProgramLogic.Relational.Measure.Oracle": ["VCVio.ProgramLogic.Relational.Basic"],
    "VCVio.ProgramLogic.Relational.SimulateQ.Basic":
        ["VCVio.ProgramLogic.Relational.SimulateQ.Coupling",
         "VCVio.ProgramLogic.Relational.SimulateQ.UntilBad"],
    "VCVio.ProgramLogic.Relational.WP.Coherence": ["VCVio.ProgramLogic.Relational.WP.Quantitative"],
    "VCVio.Prelude": ["VCVio.Prelude.Core"],
    # Modules of the measure API's first release.
    "VCVio.OracleComp.EvalDist.MeasureSpec": ["VCVio.OracleComp.EvalDist.AnswerMeasure"],
    "VCVio.StateSeparating.MeasureDistEquiv": ["VCVio.StateSeparating.DistEquiv"],
    "VCVio.ProgramLogic.Unary.WP.Qualitative": ["VCVio.ProgramLogic.Unary.WP.Necessary"],
    "VCVio.ProgramLogic.Unary.WP.Quantitative": ["VCVio.ProgramLogic.Unary.WP.Lower"],
    # The public imports of the former probability forwarding modules.
    "ToMathlib.MeasureTheory.DiscreteInstances": [
        "ToCslib.MeasureTheory.MeasurableSpace.Instances",
    ],
    "ToMathlib.MeasureTheory.Function.AEMeasurable": [
        "ToCslib.MeasureTheory.Function.AEMeasurable",
    ],
    "ToMathlib.MeasureTheory.MeasurableSpace.Except": [
        "ToCslib.MeasureTheory.MeasurableSpace.Except",
    ],
    "ToMathlib.MeasureTheory.MeasurableSpace.Option": [
        "ToCslib.MeasureTheory.MeasurableSpace.Option",
    ],
    "ToMathlib.MeasureTheory.Measure.Coupling": ["ToCslib.MeasureTheory.Measure.Coupling"],
    "ToMathlib.MeasureTheory.Measure.Coupling.Bind": [
        "ToCslib.MeasureTheory.Measure.Coupling.Bind",
        "ToCslib.MeasureTheory.Function.AEMeasurable",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "ToMathlib.MeasureTheory.Measure.Monotone",
    ],
    "ToMathlib.MeasureTheory.Measure.Except": [
        "ToCslib.MeasureTheory.Measure.Except",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
    ],
    "ToMathlib.MeasureTheory.Measure.Option": [
        "ToCslib.MeasureTheory.Measure.Option",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
    ],
    "ToMathlib.MeasureTheory.Measure.Prop": ["ToCslib.MeasureTheory.Measure.Prop"],
    "ToMathlib.MeasureTheory.Measure.Subprobability": [
        "ToCslib.MeasureTheory.Measure.Subprobability",
    ],
    "ToMathlib.Probability.Kernel.Subprobability": ["ToCslib.Probability.Kernel.Subprobability"],
    "ToMathlib.Probability.UniformOn": ["ToCslib.Probability.UniformOn"],
    "VCVio.EvalDist.Defs.Measure.Deterministic": [
        "PolyFun.Control.Monad.Measure.Deterministic",
        "ToMathlib.Control.Except",
        "ToMathlib.Control.Option",
        "VCVio.EvalDist.ProbabilityNotation",
    ],
    "VCVio.EvalDist.Defs.Measure.ExceptT": [
        "PolyFun.Control.Monad.Measure.ExceptT",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.Defs.Measure.Failure": [
        "PolyFun.Control.Monad.Measure.Failure",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.Defs.Measure.OptionT": [
        "PolyFun.Control.Monad.Measure.OptionT",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.Defs.Semantics.Core": [
        "PolyFun.Control.Monad.Measure.SemanticsVia",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.Lossless": [
        "PolyFun.Control.Monad.Measure.Lossless",
        "Mathlib.MeasureTheory.Measure.ProbabilityMeasure",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.Monad.Failure": [
        "PolyFun.Control.Monad.Measure.Failure",
        "VCVio.EvalDist.ProbabilityNotation",
    ],
    "VCVio.EvalDist.PFunctorKernel": [
        "PolyFun.PFunctor.Free.Measure.Kernel",
        "ToCslib.MeasureTheory.Function.AEMeasurable",
        "ToCslib.MeasureTheory.Measure.Coupling.Bind",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "ToMathlib.MeasureTheory.Measure.Monotone",
    ],
    "VCVio.EvalDist.PFunctorKernelTransport": [
        "PolyFun.PFunctor.Free.Measure.Kernel.Transport",
        "ToCslib.MeasureTheory.Function.AEMeasurable",
        "ToCslib.MeasureTheory.Measure.Coupling.Bind",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "ToMathlib.MeasureTheory.Measure.Monotone",
    ],
    "VCVio.EvalDist.PFunctorMeasure.Core": [
        "PolyFun.PFunctor.Free.Measure.EvalDist",
        "Mathlib.MeasureTheory.Measure.ProbabilityMeasure",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.PFunctorPath": [
        "PolyFun.PFunctor.Free.Measure.Path",
        "Mathlib.MeasureTheory.Measure.ProbabilityMeasure",
        "PolyFun.PFunctor.Free.Measure.EvalDist",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.EvalDist.WiringKernel": [
        "PolyFun.PFunctor.Wiring.Measure",
        "ToCslib.MeasureTheory.Function.AEMeasurable",
        "ToCslib.MeasureTheory.Measure.Coupling.Bind",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "ToMathlib.MeasureTheory.Measure.Monotone",
    ],
    "VCVio.EvalDist.WithFailure": [
        "PolyFun.Control.Monad.Measure.WithFailure",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "VCVio.EvalDist.ProbabilityNotation",
    ],
    "VCVio.ProgramLogic.Relational.Measure": [
        "PolyFun.Control.Monad.Measure.Relational",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.ProgramLogic.Relational.Measure.Bind": [
        "PolyFun.Control.Monad.Measure.Relational.Bind",
        "ToMathlib.MeasureTheory.Measure.GiryMonad",
        "ToMathlib.MeasureTheory.Measure.Monotone",
        "VCVio.EvalDist.Defs.Measure.Core",
    ],
    "VCVio.ProgramLogic.Relational.Measure.Deterministic": [
        "PolyFun.Control.Monad.Measure.Relational.Deterministic",
        "ToMathlib.Control.Except",
        "ToMathlib.Control.Option",
        "VCVio.EvalDist.ProbabilityNotation",
    ],
    # The discrete layer itself.
    "ToMathlib.ProbabilityTheory.SPMF": [],
    "ToMathlib.Probability.ProbabilityMassFunction.Lemmas":
        ["Mathlib.Probability.Distributions.Uniform"],
    "ToMathlib.Probability.ProbabilityMassFunction.Measure": [],
    "VCVio.EvalDist.Defs.Basic":
        ["VCVio.EvalDist.Defs.Measure", "VCVio.EvalDist.ProbabilityNotation"],
    "VCVio.EvalDist.Defs.AlternativeMonad":
        ["VCVio.EvalDist.Defs.Support.Failure", "VCVio.EvalDist.ProbabilityNotation"],
    "VCVio.EvalDist.Defs.NeverFails":
        ["VCVio.EvalDist.Defs.Support.Failure", "VCVio.EvalDist.Monad.Seq"],
    "VCVio.EvalDist.FailureMeasure":
        ["VCVio.EvalDist.Defs.Measure", "PolyFun.Control.Monad.Measure.WithFailure",
         "ToMathlib.MeasureTheory.Measure.GiryMonad", "VCVio.EvalDist.ProbabilityNotation"],
    "VCVio.EvalDist.Bool": ["VCVio.EvalDist.Monad.Map"],
    "VCVio.EvalDist.BitVec": ["VCVio.EvalDist.Monad.Map"],
    "VCVio.EvalDist.Option": ["VCVio.EvalDist.Monad.Map"],
    "VCVio.EvalDist.Fintype": ["VCVio.EvalDist.Monad.Basic"],
    "VCVio.EvalDist.PFunctor": ["VCVio.EvalDist.PFunctorSupport"],
    "VCVio.EvalDist.PFunctorMeasure":
        ["PolyFun.PFunctor.Free.Measure.EvalDist", "VCVio.EvalDist.Defs.Measure.Core",
         "Mathlib.MeasureTheory.Measure.ProbabilityMeasure"],
    "VCVio.OracleComp.EvalDist.UniformCompatibility":
        ["VCVio.OracleComp.EvalDist.Measure", "VCVio.OracleComp.EvalDist.AnswerMeasure"],
    "VCVio.OracleComp.Constructions.SampleableType.MeasureCompatibility":
        ["VCVio.OracleComp.Constructions.SampleableType.Measure"],
    "VCVio.OracleComp.Constructions.SampleableType.NativeMeasure":
        ["VCVio.OracleComp.Constructions.SampleableType.Measure"],
    "VCVio.Native": ["VCVio.Foundations"],
    "VCVio.OracleComp.SimSemantics.WriterT.Basic": ["VCVio.OracleComp.SimSemantics.WriterT.Core"],
}

# Native analogues of the most used discrete lemmas, reported where the legacy name appears.
LEGACY_HINTS: dict[str, str] = {
    "tvDist_bind_left_le":
        "`OracleComp.measureTVDist_bind_left_le_tsum` (real) or "
        "`OracleComp.measureETVDist_bind_left_le_tsum`",
    "probEvent_bind_eq_expectedValue": "`prEvent_bind_eq_lintegral`",
    "probEvent_def": "`prEvent_def`",
    "evalSPMF_def": "`𝒟[mx]` is primitive; unfold events with `prEvent_def`",
    "evalSPMF_ext":
        "`OracleComp.evalDistEq_of_forall_prEvent_eq_output` pointwise, or `EvalDistEq.of_forall_prEvent_eq`",
    "evalSPMF_eq_of_evalDist_eq":
        "state the result with `𝒟[…]` or `=ᵈ` (`EvalDistEq.of_evalDist_eq`)",
    "probEvent_eq_eq_probOutput":
        "drop it: `Pr{let y ← mx}[y = x]` is already the singleton event "
        "(`prEvent_eq_evalDist_singleton` for its measure)",
    "probEvent_eq_tsum_indicator":
        "`prEvent_eq_evalDist_of_discrete`, then Mathlib's `Measure` sums",
    "probOutput_eq_zero_iff": "`prEvent_eq_zero_iff`",
    "probEvent_eq_zero_iff": "`prEvent_eq_zero_iff`",
    "probEvent_eq_one_iff":
        "`prEvent_eq_one_iff` (uniform answers) or `prEvent_eq_one_of_forall_mem_support`",
    "probFailure_def": "`prFail_def`",
    "probFailure_bind_eq_add_tsum": "`prFail_bind_eq_add_lintegral_of_discrete`",
    "probOutput_uniformSample":
        "`SampleableType.prEvent_uniformSample_eq_singleton`, or "
        "`SampleableType.evalDist_uniformSample`",
    "probOutput_query": "`evalDist_liftM_query_apply` or `prEvent_query_eq_card_div`",
    "probOutput_congr": "`EvalDistEq.prEvent_eq h p`: an `=ᵈ` hypothesis gives every event",
    "probEvent_congr'": "`prEvent_congr _ _ q (fun z => …)`, or `prEvent_congr_of_support`",
    "probOutput_bind_congr'": "`prEvent_bind_congr` or `evalDist_bind_congr_of_support`",
    "probEvent_bind_congr'": "`prEvent_bind_congr` or `prEvent_bind_congr_of_support`",
    "tvDist_le_one": "`measureTVDist_le_one` (real) or `measureETVDist_le_one`",
    "tvDist_map_le": "`measureTVDist_map_le` (real) or `measureETVDist_map_le`",
    "tvDist_eq_zero_iff": "`measureTVDist_eq_zero_iff` (real) or `measureETVDist_eq_zero_iff`",
    "tvDist_triangle": "`measureTVDist_triangle` (real) or `measureETVDist_triangle`",
    "tvDist_self": "`measureTVDist_self` (real) or `measureETVDist_self`",
    "tvDist_comm": "`measureTVDist_comm` (real) or `measureETVDist_comm`",
    "tvDist_nonneg": "`measureTVDist_nonneg` (real); `measureETVDist` is `ℝ≥0∞`-valued",
    "tvDist_bind_right_le":
        "`OracleComp.measureTVDist_bind_right_le` (real) or "
        "`OracleComp.measureETVDist_bind_right_le`",
    "abs_probOutput_toReal_sub_le_tvDist": "`abs_prEvent_toReal_sub_le_measureTVDist`",
    "probOutput_bind_mono":
        "`prEvent_bind_mono_of_forall_le_of_support`, or `OracleComp.prEvent_bind_mono_of_support` "
        "once the event is inside the bind",
    "probEvent_bind_eq_tsum_subtype":
        "`prEvent_bind_mono_of_forall_le_of_support` for a bound; "
        "`OracleComp.prEvent_bind_eq_tsum` for the sum",
    "probEvent_eq_zero": "`prEvent_eq_zero_of_forall_mem_support`",
    "probEvent_compl": "`OracleComp.prEvent_not_eq_one_sub`",
    "evalSPMF_bind_congr": "`EvalDistEq.bind_right`, or `EvalDistEq.bind_congr_of_support`",
    "evalSPMF_bind_congr'": "`EvalDistEq.bind_right`, or `EvalDistEq.bind_congr_of_support`",
    "probFailure_uniformSample": "`OracleComp.prFail_eq_zero`: `OracleComp` never fails",
    "probFailure_drawList": "`OracleComp.prFail_eq_zero`: `OracleComp` never fails",
    "probFailure_bind_eq_zero_iff": "`OracleComp.prFail_eq_zero`: `OracleComp` never fails",
    "neverFail_bind_iff": "delete: `OracleComp` never fails",
    "neverFail_iff": "delete: `OracleComp` never fails",
    "NeverFail.bind_of_forall": "delete: `OracleComp` never fails",
    "tsum_probOutput_drawList_eq_one": "`OracleComp.tsum_prEvent_eq_one`",
    "tsum_probOutput_of_liftM_PMF": "`OracleComp.tsum_prEvent_eq_one`",
    "tsum_probOutput_fresh_mul_count_le":
        "`DeferredSampling.lintegral_count_le`, then `lintegral_evalDist_eq_tsum` and "
        "`OracleComp.tsum_prEvent_map_mul`",
    "evalSPMF_bind_comm_probComp": "`OracleComp.EvalDistEq.bind_bind_swap`",
    "evalSPMF_bind_comm": "`OracleComp.EvalDistEq.bind_bind_swap`",
    "evalSPMF_bind_const_neverFails": "`OracleComp.EvalDistEq.bind_const`",
    "probEvent_output_bad_eq":
        "`prEvent_simulateQ_run_bad_eq` with the flag event `fun p => p.2 = true` and start state "
        "`(s₀, false)`",
    "probEvent_bind_congr":
        "`OracleComp.prEvent_bind_congr_of_support`, or `congr 2` and `bind_congr`",
    "evalSPMF_bind_congr_left":
        "`EvalDistEq.bind_right mx hfg`: the computation explicit, the continuations implicit, and "
        "`hfg : ∀ a, f a =ᵈ g a`",
    "evalDist_bind_congr_left":
        "`EvalDistEq.bind_right mx hfg`: the computation explicit, the continuations implicit, and "
        "`hfg : ∀ a, f a =ᵈ g a`",
    "tsum_probOutput_simulateQ_run_mul_of_rel":
        "`DeferredSampling.lintegral_simulateQ_run_eq_of_rel`, then `lintegral_evalDist_eq_tsum`",
    "probOutput_map_eq_tsum_ite":
        "`prEvent_map`, then `prEvent_congr` or `prEvent_eq_zero_of_forall_not`",
    "probOutput_pure_eq_indicator": "`prEvent_pure`, whose condition reads `if v = x`",
    "mem_support_evalSPMF_iff": "`support_eq_of_evalDistEq` from an `=ᵈ` hypothesis",
    "tvDist_bind_le_of_forall_le": "`OracleComp.measureTVDist_bind_left_le_of_forall_le`",
    "probEvent_bind_le_add": "`prEvent_bind_le_prEvent_add_of_support`",
    "probEvent_eq_one": "`prEvent_eq_one_of_forall_mem_support _ _ h`; the never-fail half goes",
    "one_le_probEvent_iff": "`le_antisymm (prEvent_le_one _)`",
}

# Legacy forms left for a person, with the guide section that converts them.
LEGACY_TOKENS: list[tuple[str, str]] = [
    (r"(?<![\w'])evalSPMF(?![\w'])|𝒮\[", "`𝒟[mx]`; see *Notation and definitions*"),
    (r"(?<![\w'.])probOutput(?![\w'])", "`Pr{let y ← mx}[y = x]` or `𝒟[mx] {x}`"),
    (r"(?<![\w'.])probEvent(?![\w'])", "`Pr{let x ← mx}[p x]`"),
    (r"(?<![\w'.])expectedValue(?![\w'])", "`∫⁻ x, f x ∂𝒟[mx]`"),
    (r"(?<![\w'.])NeverFail(?![\w'])", "nothing on `OracleComp`; see *Classes and binders*"),
    (r"EvalDistCompatible", "operational support lemmas; see *Classes and binders*"),
    (r"PFunctor\.IsProbabilitySpec|PFunctor\.IsUniformSpec",
     "`PFunctor.AnswerMeasure`; see *Classes and binders*"),
    # A measurable structure on every answer type that `delete_answer_binders` left (a binder split
    # across lines, a hypothesis); one on a single answer type (`{_ : MeasurableSpace (spec.Range
    # t)}`, a local `let` in a proof) is how the measure API states a query law.
    (r"∀[^,\n]*,\s*(?P<tok>(?:Discrete)?MeasurableSpace\s*\([^\n]*?\.Range\b)",
     "answer measures are discrete; see *Classes and binders*"),
    (r"@(?:OracleSpec\.)?UniformAnswerMeasure\.ofFiniteNonempty\b",
     "takes the specification and its `Finite` and `Nonempty` instances only"),
    (r"(?<![\w'.])SPMF(?![\w'])", "`Measure`; see *Notation and definitions*"),
    (r"(?<![\w'.])[\w'.]*?(?:evalSPMF|probOutput|probEvent|probFailure)_[\w'.]*",
     "a legacy lemma name; see *Lemma names*"),
]

# The same patterns check retired names in documentation. In source they apply only
# to complete identifier tokens, since a Lean literal can contain an old spelling.
LEGACY_DISTANCE_TOKENS = [
    (r"(?<![\w'.])tvDist(?![\w'])", "`measureTVDist` (real) or `measureETVDist` (`ℝ≥0∞`)"),
    (r"(?<![\w'.])(?![\w'.]*MeasureTheory\.e?tvDist)[\w'.]*?(?<!e)tvDist_[\w'.]*",
     "a legacy lemma name; see *Lemma names*"),
]

OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
CLOSE = {v: k for k, v in OPEN.items()}
IDENT_CHARS = r"[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]"
SIMPLE_BINDER = re.compile(r"_|[^\W\d]" + IDENT_CHARS + r"*")


class Report:
    def __init__(self) -> None:
        self.items: list[tuple[str, int, str]] = []

    def add(self, path: str, text: str, offset: int, message: str) -> None:
        item = (path, text.count("\n", 0, offset) + 1, message)
        if item not in self.items:
            self.items.append(item)


def match_close(s: str, i: int) -> int:
    """Index of the bracket closing the one at `s[i]`, skipping strings and comments."""
    stack = [s[i]]
    j = i + 1
    while j < len(s):
        c = s[j]
        if c == '"':
            j = skip_string(s, j)
            continue
        if s.startswith("--", j):
            nl = s.find("\n", j)
            j = len(s) if nl < 0 else nl
            continue
        if s.startswith("/-", j):
            j = skip_block_comment(s, j)
            continue
        if c in OPEN:
            stack.append(c)
        elif c in CLOSE:
            if stack[-1] != CLOSE[c]:
                raise ValueError(f"mismatched {c!r} at offset {j}")
            stack.pop()
            if not stack:
                return j
        j += 1
    raise ValueError("unclosed bracket")


def skip_string(s: str, j: int) -> int:
    j += 1
    while j < len(s) and s[j] != '"':
        j += 2 if s[j] == "\\" else 1
    return j + 1


def skip_block_comment(s: str, j: int) -> int:
    depth = 0
    while j < len(s):
        if s.startswith("/-", j):
            depth += 1
            j += 2
        elif s.startswith("-/", j):
            depth -= 1
            j += 2
            if depth == 0:
                return j
        else:
            j += 1
    return j


def top_level(s: str, token: str) -> int:
    """Offset of the first occurrence of `token` outside brackets, or -1."""
    depth = 0
    j = 0
    while j < len(s):
        c = s[j]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and s.startswith(token, j):
            return j
        j += 1
    return -1


def split_top_level(s: str, sep: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    for j, c in enumerate(s):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif c == sep and depth == 0:
            parts.append(s[start:j])
            start = j + 1
    parts.append(s[start:])
    return parts


def strip_parens(term: str) -> str:
    term = term.strip()
    while term.startswith("(") and match_close(term, 0) == len(term) - 1:
        term = term[1:-1].strip()
    return term


FUN_TYPED_BINDER = (r"fun\s+\(\s*([^\s():]+)\s*:[^()]*(?:\([^()]*\)[^()]*)*\)"
                    r"\s*(?:=>|↦)\s*(.+)")
FUN_BINDER = r"fun\s+(⟨[^⟩]*⟩|[^\s:()]+)(?:\s*:\s*[^=↦]+?)?\s*(?:=>|↦)\s*(.+)"


def is_atomic(term: str) -> bool:
    term = term.strip()
    if re.fullmatch(r"@?[^\W\d][\w'.!?₀-₉]*", term):
        return True
    return bool(term) and term[0] in OPEN and match_close(term, 0) == len(term) - 1


def fresh_name(*terms: str) -> str:
    used = set(re.findall(r"[^\W\d][\w']*", " ".join(terms)))
    for name in ["x", "y", "z", "w", "v", "u", "a", "b"]:
        if name not in used:
            return name
    n = 0
    while f"x{n}" in used:
        n += 1
    return f"x{n}"


def draw(x: str, comp: str) -> str:
    """The `do` statement `let x ← comp`, parenthesizing a computation spanning several lines."""
    comp = comp.strip()
    if "\n" in comp and not is_parenthesized(comp):
        comp = f"({comp})"
    return f"let {x} ← {comp}"


def singleton(comp: str, value: str) -> str:
    """`Pr{let x ← comp}[x = value]`, with `x` fresh for `comp` and `value`."""
    x = fresh_name(comp, value)
    return f"Pr{{{draw(x, comp)}}}[{x} = {value}]"


def convert_legacy_event(event: str, comp: str, prose: bool = False) -> str | None:
    """The native form of `Pr[event | comp]`, or `None` if the event is not understood.

    In a comment (`prose`), only the syntactic event forms are converted: text such as
    `Pr[ |S| ≤ ℓ ]` is mathematics, not a legacy term."""
    event = event.strip()
    comp = comp.strip()
    if not event or not comp:
        return None
    if event == "⊥":
        return f"prFail {comp}" if is_atomic(comp) else f"prFail ({comp})"
    m = re.fullmatch(r"=\s*(.+)", event, re.S)
    if m:
        return singleton(comp, m.group(1).strip())
    inner = strip_parens(event)
    m = re.fullmatch(r"·\s*=\s*(.+)", inner, re.S)
    if m and "·" not in m.group(1):
        return singleton(comp, m.group(1).strip())
    m = (re.fullmatch(FUN_TYPED_BINDER, inner, re.S)
         or re.fullmatch(FUN_BINDER, inner, re.S))
    if m:
        binder, body = m.group(1), m.group(2).strip()
        if SIMPLE_BINDER.fullmatch(binder) or binder.startswith("⟨"):
            return f"Pr{{{draw(binder, comp)}}}[{body}]"
        return None
    if "·" in inner:
        # A section `(· op e)` with one hole: substitute a fresh name for the hole.
        if inner.count("·") != 1 or not event.strip().startswith("("):
            return None
        x = fresh_name(inner, comp)
        return f"Pr{{{draw(x, comp)}}}[{inner.replace('·', x)}]"
    if prose:
        return None
    x = fresh_name(event, comp)
    pred = event if is_atomic(event) else f"({event})"
    return f"Pr{{{draw(x, comp)}}}[{pred} {x}]"


def plain_application(term: str) -> bool:
    """Whether `term` is an identifier applied to identifiers and bracketed groups, which binds
    tighter than `=ᵈ` and needs no parentheses."""
    term = term.strip()
    if is_atomic(term):
        return True
    rest, j = [], 0
    while j < len(term):
        if term[j] in OPEN:
            try:
                j = match_close(term, j) + 1
            except ValueError:
                return False
            rest.append(" ")
            continue
        rest.append(term[j])
        j += 1
    return re.fullmatch(r"@?[^\W\d][\w'.!?₀-₉ₐ-ₜᵢ-ᵪ]*(?:\s+[\w'.!?₀-₉ₐ-ₜᵢ-ᵪ@]*)*",
                        "".join(rest).strip()) is not None


def rewrite_spmf_equations(text: str) -> str:
    """`𝒮[A] = 𝒮[B]` becomes `A =ᵈ B`, unless a side is applied to an argument (a pointwise mass)
    or the left side is itself an argument; a side that is not an application is parenthesized."""
    out: list[str] = []
    i = 0
    while True:
        k = text.find("𝒮[", i)
        if k < 0:
            out.append(text[i:])
            return "".join(out)
        try:
            close = match_close(text, k + 1)
            m = re.match(r"\s*=\s*𝒮\[", text[close + 1:])
            close2 = match_close(text, close + 1 + m.end() - 1) if m else -1
        except ValueError:
            close2 = -1
        before = text[:k].rstrip()
        argument = bool(before) and (before[-1] in ")]}⟩" or re.match(r"[\w'!?₀-₉]", before[-1]))
        after = text[close2 + 1:close2 + 2] if close2 >= 0 else ""
        applied = bool(re.match(r"[ \t]+[\w(⟨@'!?]", text[close2 + 1:close2 + 3])) or after == "("
        if close2 < 0 or argument or applied:
            out.append(text[i:k + 2])
            i = k + 2
            continue
        sides = []
        for term in (text[k + 2:close], text[close + 1 + m.end():close2]):
            term = term.strip()
            sides.append(term if plain_application(term) else f"({term})")
        out.append(text[i:k])
        out.append(f"{sides[0]} =ᵈ {sides[1]}")
        i = close2 + 1


def rewrite_eq_events(text: str) -> str:
    """Write the singleton events `Pr{mx}[= a]` and `Pr{mx}[(· = a)]` of earlier versions of the
    measure API as `Pr{let x ← mx}[x = a]`."""
    out: list[str] = []
    i = 0
    while True:
        k = text.find("Pr{", i)
        if k < 0:
            out.append(text[i:])
            return "".join(out)
        try:
            close = match_close(text, k + 2)
        except ValueError:
            out.append(text[i:k + 3])
            i = k + 3
            continue
        rest = text[close + 1:]
        m = re.match(r"\[\s*=(?!=)", rest) or re.match(r"\[\s*\(\s*·\s*=(?!=)", rest)
        if not m or not rest.startswith("["):
            out.append(text[i:close + 1])
            i = close + 1
            continue
        try:
            end = match_close(text, close + 1)
        except ValueError:
            out.append(text[i:close + 1])
            i = close + 1
            continue
        value = text[close + 1 + m.end():end].strip()
        if m.group(0).rstrip().endswith("=") and "(" in m.group(0):
            if not value.endswith(")"):
                out.append(text[i:close + 1])
                i = close + 1
                continue
            value = value[:-1].strip()
        comp = text[k + 3:close].strip()
        out.append(f"{text[i:k]}{singleton(comp, value)}")
        i = end + 1


def comment_spans(text: str) -> list[tuple[int, int]]:
    spans: list[tuple[int, int]] = []
    j = 0
    while j < len(text):
        if text[j] == '"':
            j = skip_string(text, j)
        elif text.startswith("--", j):
            end = text.find("\n", j)
            end = len(text) if end < 0 else end
            spans.append((j, end))
            j = end
        elif text.startswith("/-", j):
            end = skip_block_comment(text, j)
            spans.append((j, end))
            j = end
        else:
            j += 1
    return spans


def in_spans(offset: int, spans: list[tuple[int, int]]) -> bool:
    return any(a <= offset < b for a, b in spans)


def rewrite_legacy_events(text: str, report: Report, path: str) -> str:
    if "Pr[" not in text:
        return text
    spans = comment_spans(text)
    out: list[str] = []
    i = 0
    while True:
        k = text.find("Pr[", i)
        if k < 0:
            out.append(text[i:])
            return "".join(out)
        out.append(text[i:k])
        try:
            close = match_close(text, k + 2)
        except ValueError:
            out.append(text[k:k + 3])
            i = k + 3
            continue
        body = text[k + 3:close]
        bar = top_level(body, "|")
        native = None
        if bar >= 0:
            native = convert_legacy_event(body[:bar], body[bar + 1:], in_spans(k, spans))
        if native is None:
            if not in_spans(k, spans):
                report.add(path, text, k,
                           "legacy event left as is; see *Notation and definitions*")
            out.append(text[k:close + 1])
        else:
            out.append(native)
        i = close + 1


DRAW_ITEM = re.compile(r"(\s*)(_|[^\W\d][\w'₀-₉]*)((?:\s*:\s*[^←]+?)?)\s*←(.*)", re.S)


def is_parenthesized(term: str) -> bool:
    """Whether `term` is one parenthesized group."""
    if not term.startswith("("):
        return False
    try:
        return match_close(term, 0) == len(term) - 1
    except ValueError:
        return False


def rewrite_draw_items(text: str, report: Report, path: str) -> str:
    """Write each bare draw `x ← e` of a `Pr{…}` sequence as the `do` statement `let x ← e`.

    A right-hand side spanning several lines is parenthesized, since the layout of a `do`
    statement requires its continuation lines to sit right of the `let`; a sequence continuing
    after such a draw is reported for layout by hand."""
    if "Pr{" not in text:
        return text
    spans = comment_spans(text)
    out: list[str] = []
    i = 0
    while True:
        k = text.find("Pr{", i)
        if k < 0:
            out.append(text[i:])
            return "".join(out)
        try:
            close = match_close(text, k + 2)
        except ValueError:
            out.append(text[i:k + 3])
            i = k + 3
            continue
        parts = split_top_level(text[k + 3:close], ";")
        for n, part in enumerate(parts):
            m = DRAW_ITEM.fullmatch(part)
            if not m:
                continue
            lead, name, ty, rhs = m.groups()
            body = rhs.rstrip()
            trail = rhs[len(body):]
            if "\n" in body and not is_parenthesized(body.strip()):
                # The parenthesis opens on the arrow's line, before the action's first line.
                body = " (" + body.lstrip() + ")"
                if n + 1 < len(parts) and not in_spans(k, spans):
                    report.add(path, text, k, "an event sequence continues after a multi-line "
                               "draw; lay it out as a `do` block, one statement per line")
            parts[n] = f"{lead}let {name}{ty} ←{body}{trail}"
        out.append(text[i:k + 3] + ";".join(parts) + "}")
        i = close + 1


BINDER_FAMILY = re.compile(
    r"\[\s*(?:∀|Π)\s*\(?\s*[^\W\d][\w'₀-₉]*\s*(?::\s*[^,\]]+?)?\)?\s*,\s*"
    r"(?:Discrete)?MeasurableSpace\s*\((?:[^()\[\]]|\([^()]*\))*?\.Range\s+[^()\s]+\s*\)\s*\]"
    r"|\[\s*∀\s*[^\W\d][\w'₀-₉]*\s*(?::\s*[^,\]]+?)?\s*,\s*MeasurableSingletonClass\s*"
    r"\((?:[^()\[\]]|\([^()]*\))*?\.Range\s+[^()\s]+\s*\)\s*\]"
    r"|\[\s*\(\s*[^\W\d][\w'₀-₉]*\s*:\s*[^()]*?\)\s*→\s*(?:Discrete)?MeasurableSpace\s*"
    r"\((?:[^()\[\]]|\([^()]*\))*?\.Range\s+[^()\s]+\s*\)\s*\]"
)


def delete_answer_binders(text: str) -> str:
    lines = text.split("\n")
    out: list[str] = []
    for line in lines:
        new = BINDER_FAMILY.sub("\0", line)
        if new == line:
            out.append(line)
            continue
        new = re.sub(r"[ \t]*\0", "", new)
        stripped = new.strip()
        if stripped in ("", "omit in", "include in"):
            continue
        if re.fullmatch(r"omit\s+in", stripped):
            continue
        out.append(new.rstrip() if new.strip() else new)
    text = "\n".join(out)
    # A `variable` keyword left with no binders on its line or the next.
    text = re.sub(r"(?m)^variable[ \t]*\n(?![ \t]+\S)", "", text)
    return text


CLASS_BINDERS = [
    (re.compile(r"\[\s*(?:OracleSpec\.)?IsProbabilitySpec\s+"), "[OracleSpec.AnswerMeasure "),
    (re.compile(r"\[\s*(?:OracleSpec\.)?IsUniformSpec\s+"), "[OracleSpec.UniformAnswerMeasure "),
]


def rewrite_classes(text: str, report: Report, path: str) -> str:
    for regex, replacement in CLASS_BINDERS:
        for m in regex.finditer(text):
            if "Uniform" in replacement:
                report.add(path, text, m.start(),
                           "add `[Fintype (spec.Range t)]` where a cardinality appears")
        text = regex.sub(replacement, text)
    return text


def rename_pattern(name: str) -> re.Pattern[str]:
    """Occurrences of the name `name`, except as a quoted Lean name `` `name ``, which denotes
    the name itself (as in a list of retired names) rather than the declaration. A code span
    `` `name` `` in prose is an occurrence."""
    return re.compile(r"(?<![\w'!?])(?:(?<!`)|(?=" + re.escape(name) + r"`))" + re.escape(name)
                      + r"(?![\w'!?₀-₉])")


RENAME_PATTERNS = sorted(((old, rename_pattern(old), new) for old, new in RENAMES.items()),
                         key=lambda p: -len(p[1].pattern))


# Namespaces the renamed declarations moved into: a qualified occurrence of a retired name keeps
# its qualifier, so the qualifier appears twice after the rename and is collapsed.
NAMESPACE_PREFIXES = sorted({new.rsplit(".", 1)[0] + "." for new in RENAMES.values() if "." in new},
                            key=len, reverse=True)


EXPLICIT_COMPUTATION_PATTERNS = [(old, rename_pattern(old), new)
                                 for old, new in EXPLICIT_COMPUTATION_RENAMES.items()]


# VCVio's sup-event statistical distance has different normalization from Mathlib's
# total variation. Only these declaration names appear in the manual migration hints.
STAT_DISTANCE_RENAMES: dict[str, str] = {}
for namespaces, current_names in (
    (("MeasureTheory.Measure", "Measure"), (
        "absDiff_apply_le_statEDist",
        "absDiff_lintegral_le_statEDist",
        "lintegral_le_add_statEDist",
        "statDist",
        "statDist_bind_bind_le_lintegral",
        "statDist_bind_le",
        "statDist_comm",
        "statDist_dirac_dirac_of_ne",
        "statDist_eq_half_sum_abs",
        "statDist_eq_zero_iff",
        "statDist_le_one",
        "statDist_le_tvDist",
        "statDist_map_le",
        "statDist_nonneg",
        "statDist_punit",
        "statDist_self",
        "statDist_triangle",
        "statEDist",
        "statEDist_bind_bind_le_add_lintegral",
        "statEDist_bind_bind_le_add_lintegral_of_bad",
        "statEDist_bind_bind_le_lintegral",
        "statEDist_bind_bind_le_of_bad",
        "statEDist_bind_le",
        "statEDist_comm",
        "statEDist_dirac_dirac_of_ne",
        "statEDist_eq_max_of_isHahnDecomposition",
        "statEDist_eq_one_sub_sum_min",
        "statEDist_eq_sum_tsub",
        "statEDist_eq_zero_iff",
        "statEDist_le_etvDist",
        "statEDist_le_one",
        "statEDist_le_one_sub_of_le",
        "statEDist_map_le",
        "statEDist_ne_top",
        "statEDist_nonneg",
        "statEDist_self",
        "statEDist_triangle",
        "two_mul_statDist_eq_tvDist_add_abs",
        "two_mul_statEDist_eq_etvDist_add_absDiff",
    )),
    (("MeasureTheory",), (
        "etvDist_eq_two_mul_statEDist",
        "tvDist_eq_two_mul_statDist",
    )),
    (("InformationTheory",), (
        "statEDist_le_lintegral_absDiff_rnDeriv_div_two",
        "statEDist_le_one_sub_inv_maxDiv",
        "statEDist_rpow_two_le_one_sub_inv_renyiDiv",
        "statEDist_rpow_two_le_one_sub_renyiMGF_half",
    )),
    (("ProbabilityTheory.Kernel", "Kernel"), (
        "statEDist_comp_comp_le_add_lintegral",
        "statEDist_comp_comp_le_lintegral",
        "statEDist_comp_comp_le_of_bad",
        "statEDist_comp_le",
    )),
    (("Interaction.UC.ReactiveSecurity",), (
        "advantage_eq_statEDist",
    )),
    (("OracleComp.ProgramLogic.Relational",), (
        "approxRelTriple_eqRel_iff_statEDist_le",
        "statEDist_eq_one_sub_eRelWP_eqRel",
    )),
):
    for namespace in namespaces:
        for current in current_names:
            old = current.replace("statEDist", "etvDist").replace("statDist", "tvDist")
            STAT_DISTANCE_RENAMES[f"{namespace}.{old}"] = f"{namespaces[0]}.{current}"


def report_stat_distance(text: str, report: Report, path: str) -> None:
    if "tvDist" not in text:
        return
    for match in token_matches(text):
        token = match[0]
        if "tvDist" not in token:
            continue
        name = token.removeprefix("_root_.")
        if match.start() and text[match.start() - 1] in ".«»":
            continue
        if text[match.end():match.end() + 1] in {".", "!", "?", "«", "»"}:
            continue
        # A single backtick constructs a Name as data. Two backticks resolve a declaration.
        if match.start() and text[match.start() - 1] == "`" and not text.startswith(
                "``", max(0, match.start() - 2)):
            continue
        if name in STAT_DISTANCE_RENAMES:
            target = STAT_DISTANCE_RENAMES[name]
            hint = f"if this denotes VCVio's statistical distance, use `{target}`"
        else:
            namespace, _, leaf = name.rpartition(".")
            if namespace not in ("", "OracleComp") or "statDist" in leaf:
                continue
            hint = next((hint for pattern, hint in LEGACY_DISTANCE_TOKENS
                         if re.fullmatch(pattern, leaf)), None)
            if hint is None:
                continue
            hint = LEGACY_HINTS.get(leaf, hint)
        report.add(path, text, match.start(), f"`{token}`: {hint}")


def rewrite_names(text: str) -> str:
    # A rename can introduce another name. Test the current text at each step.
    for old, pattern, new in RENAME_PATTERNS:
        if old in text:
            text = pattern.sub(new, text)
    for old, pattern, new in EXPLICIT_COMPUTATION_PATTERNS:
        if old in text:
            text = pattern.sub(lambda m, new=new: new if text_at(m, "`") else f"({new} _)", text)
    for prefix in NAMESPACE_PREFIXES:
        text = text.replace(prefix + prefix, prefix)
    # `prEvent_le_one` takes the event computation alone.
    text = re.sub(r"(?<![\w'.])prEvent_le_one _ _(?![\w'])", "prEvent_le_one _", text)
    return text.replace("≡ₚ", "=ᵈ")


def text_at(m: re.Match[str], ch: str) -> bool:
    """Whether the character right after a match is `ch`."""
    return m.string[m.end():m.end() + 1] == ch


IMPORT_LINE = re.compile(
    r"^(?P<public>public[ \t]+)?(?P<kind>(?:meta[ \t]+)?import(?:[ \t]+all)?)[ \t]+"
    r"(?P<module>[^ \t]+)[ \t]*$"
)


def rewrite_imports(text: str, modules: dict[str, list[str]] = MODULES,
                    code_lines: set[int] | None = None) -> str:
    """Expand old imports in place, preserving visibility, meta imports and `import all`."""
    lines = text.split("\n")
    moves = []
    # A normal import, a meta import and an `import all` grant different access.
    # Keep an existing destination at its original position, preferring a public copy.
    slots: dict[tuple[str, str], tuple[int, int]] = {}
    for i, line in enumerate(lines):
        match = IMPORT_LINE.fullmatch(line)
        if not match or (code_lines is not None and i not in code_lines):
            continue
        module = match["module"]
        kind = " ".join(match["kind"].split())
        public = bool(match["public"])
        if module in modules:
            moves.append((i, kind, public, modules[module]))
        elif public or (module, kind) not in slots:
            slots[module, kind] = (i, 0)
    if not moves:
        return text

    # Each original line can expand to several imports. Remember the exact output slot so
    # a later public reexport can upgrade an earlier private one, including a generated one.
    output = [[line] for line in lines]
    for i, kind, public, targets in moves:
        output[i] = []
        for target in targets:
            key = (target, kind)
            if key in slots:
                row, col = slots[key]
                if public and not output[row][col].startswith("public"):
                    output[row][col] = "public " + output[row][col]
            else:
                slots[key] = i, len(output[i])
                output[i].append(("public " if public else "") + kind + " " + target)
    return "\n".join(line for group in output for line in group)


OPEN_LINE = re.compile(r"^([ \t]*open(?:[ \t]+scoped)?)[ \t]+(.*?)([ \t]+in)?[ \t]*$")

# Namespaces that removed modules defined and no remaining import provides.
REMOVED_NAMESPACES = {"OracleComp.EvalDist"}


def rewrite_opens(text: str) -> str:
    """Drop removed namespaces from `open` commands, deleting a command left with none."""
    out: list[str] = []
    for line in text.split("\n"):
        m = OPEN_LINE.match(line)
        if not m:
            out.append(line)
            continue
        names = m.group(2).split()
        kept = [name for name in names if name not in REMOVED_NAMESPACES]
        if kept == names:
            out.append(line)
        elif kept:
            out.append(f"{m.group(1)} {' '.join(kept)}{m.group(3) or ''}")
    return "\n".join(out)


def report_legacy(text: str, report: Report, path: str) -> None:
    report_stat_distance(text, report, path)
    spans = comment_spans(text)
    for regex, hint in LEGACY_TOKENS:
        for m in re.finditer(regex, text):
            # A pattern names the reported token `tok` when it also matches context.
            tok = "tok" if "tok" in m.re.groupindex else 0
            if not in_spans(m.start(tok), spans):
                name = m.group(tok).rsplit(".", 1)[-1]
                report.add(path, text, m.start(tok),
                           f"`{m.group(tok)}`: {LEGACY_HINTS.get(name, hint)}")
    for name, hint in REPORT_NAMES.items():
        if name not in text:
            continue
        for m in rename_pattern(name).finditer(text):
            if name == "prEvent_le_one" and re.match(r"prEvent_le_one _(?![\w' ]*_)",
                                                     text[m.start():]):
                continue
            if not in_spans(m.start(), spans):
                report.add(path, text, m.start(), f"`{name}`: {hint}")


def migrate(text: str, path: str, report: Report) -> str:
    text = rewrite_imports(text)
    text = rewrite_opens(text)
    text = rewrite_legacy_events(text, report, path)
    text = rewrite_eq_events(text)
    text = rewrite_spmf_equations(text)
    text = rewrite_draw_items(text, report, path)
    text = delete_answer_binders(text)
    text = rewrite_classes(text, report, path)
    text = rewrite_names(text)
    report_legacy(text, report, path)
    return text


def migrate_436_names(text: str, report: Report, path: str) -> str:
    """Repair the finite-sum lemma and flag tactic or field syntax needing elaboration."""
    old = "MeasureTheory.Measure.etvDist_eq_sum_tsub"
    new = "MeasureTheory.Measure.statEDist_eq_sum_tsub"
    edits = []
    for token in token_matches(text):
        start = token.start()
        if start and text[start - 1] == "`" and text[max(0, start - 2):start] != "``":
            continue
        if token[0].removeprefix("_root_.") == old:
            edits.append((start, token.end(), token[0].replace(old, new)))
        elif token[0] == "vcgen":
            report.add(path, text, start, "use pvcgen for the VCVio driver and vcgen for Lean's core tactic")
        elif token[0] == "etvDist" and text[max(0, start - 2):start] == ").":
            report.add(path, text, start, "if the receiver is a measure using VCVio's event distance, use .statEDist")
    for start, end, replacement in reversed(edits):
        text = text[:start] + replacement + text[end:]
    report_stat_distance(text, report, path)
    return text


# Source rewrites a release needs besides its import moves, keyed by the release's tag.
CODE_MIGRATIONS: dict[str, Callable[[str, Report, str], str]] = {
    "v4.35.0": rewrite_legacy_events,
    "v4.36.0": migrate_436_names,
}

UPGRADE_NOTES = Path(__file__).resolve().parent.parent / "docs" / "upgrades"
NOTE_TITLE = re.compile(r"# (\S+) → (\S+)")
IMPORT_ROW = re.compile(r"\| `([^`]+)` \| (.+?) \|")
MODULE_CELL = re.compile(r"`[^`]+`(?:, `[^`]+`)*")


class Release(NamedTuple):
    """A tagged snapshot with the import changes its upgrade note records."""

    tag: str
    moved: dict[str, list[str]]
    removed: dict[str, str]


def read_import_table(note: Path) -> tuple[dict[str, list[str]], dict[str, str]]:
    """Read the `## Imports` table of an upgrade note.

    A row maps a module to its destination modules, or to the action to take when it has none."""
    moved: dict[str, list[str]] = {}
    removed: dict[str, str] = {}
    row_index = None
    for number, line in enumerate(note.read_text(encoding="utf-8").split("\n"), 1):
        if line.startswith("## "):
            row_index = 0 if line == "## Imports" else None
            continue
        if row_index is None or not line.startswith("|"):
            continue
        row_index += 1
        if row_index <= 2:  # header and delimiter rows
            continue
        row = IMPORT_ROW.fullmatch(line)
        if row is None or row[1] in moved or row[1] in removed:
            raise ValueError(f"{note}:{number}: expected a new row | `Module` | destinations or action |")
        if MODULE_CELL.fullmatch(row[2]):
            moved[row[1]] = re.findall(r"`([^`]+)`", row[2])
        else:
            removed[row[1]] = row[2]
    return moved, removed


def read_releases(directory: Path = UPGRADE_NOTES) -> list[Release]:
    """Return the tagged snapshots in release order, the first one with no changes.

    The note `<tag>.md` for each later snapshot is titled `# <previous tag> → <tag>`."""
    previous: dict[str, str] = {}
    for note in directory.glob("v*.md"):
        title = NOTE_TITLE.fullmatch(note.read_text(encoding="utf-8").split("\n", 1)[0])
        if title is None or title[2] != note.stem:
            raise ValueError(f"{note}: the first line must be `# <previous tag> → {note.stem}`")
        previous[note.stem] = title[1]
    following = {old: new for new, old in previous.items()}
    first = [tag for tag in following if tag not in previous]
    releases = [Release(first[0], {}, {})] if len(first) == 1 else []
    while releases and releases[-1].tag in following:
        tag = following[releases[-1].tag]
        releases.append(Release(tag, *read_import_table(directory / f"{tag}.md")))
    if len(following) != len(previous) or len(releases) != len(previous) + 1:
        raise ValueError(f"{directory}: the note titles do not chain the tags into one sequence")
    return releases


def migrate_tags(text: str, path: str, report: Report, releases: list[Release]) -> str:
    """Apply the migrations of the given releases, in release order."""
    for release in releases:
        if release.tag in CODE_MIGRATIONS:
            text = CODE_MIGRATIONS[release.tag](text, report, path)
        if not release.moved and not release.removed:
            continue
        # Ignore import examples inside comments and multi-line string literals.
        import_offsets = {m.start() for m in token_matches(text) if m[0] == "import"}
        code_lines = set()
        offset = 0
        for i, line in enumerate(text.split("\n")):
            match = IMPORT_LINE.fullmatch(line)
            if match and offset + line.index("import") in import_offsets:
                code_lines.add(i)
                old = match["module"]
                if old in release.removed:
                    report.add(path, text, offset, f"{old} was removed in {release.tag}. "
                               f"{release.removed[old]} See docs/upgrades/{release.tag}.md")
            offset += len(line) + 1
        text = rewrite_imports(text, release.moved, code_lines)
    return text


def lean_files(paths: list[str]) -> list[Path]:
    files: list[Path] = []
    for p in map(Path, paths):
        if p.is_dir():
            files.extend(sorted(q for q in p.rglob("*.lean") if ".lake" not in q.parts))
        else:
            files.append(p)
    return files


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("paths", nargs="+")
    parser.add_argument("--dry-run", action="store_true", help="print a diff instead of writing")
    parser.add_argument("--from-tag", help="toolchain tag used before the repin")
    parser.add_argument("--to-tag", help="toolchain tag selected by the repin")
    args = parser.parse_args(argv)
    releases = None
    if args.from_tag is not None or args.to_tag is not None:
        try:
            snapshots = read_releases()
        except ValueError as error:
            parser.error(str(error))
        tags = [release.tag for release in snapshots]
        if args.from_tag not in tags or args.to_tag not in tags:
            parser.error("supply both --from-tag and --to-tag from: " + ", ".join(tags))
        first, last = tags.index(args.from_tag), tags.index(args.to_tag)
        if first > last:
            parser.error("--to-tag precedes --from-tag")
        releases = snapshots[first + 1:last + 1]
    report = Report()
    changed = 0
    for path in lean_files(args.paths):
        old = path.read_text()
        new = (migrate(old, str(path), report) if releases is None else
               migrate_tags(old, str(path), report, releases))
        if new == old:
            continue
        changed += 1
        if args.dry_run:
            sys.stdout.writelines(difflib.unified_diff(
                old.splitlines(keepends=True), new.splitlines(keepends=True),
                str(path), str(path)))
        else:
            path.write_text(new)
    for path, line, message in report.items:
        print(f"{path}:{line}: {message} ({GUIDE})", file=sys.stderr)
    print(f"{changed} file(s) {'would change' if args.dry_run else 'rewritten'}; "
          f"{len(report.items)} site(s) to finish by hand", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
