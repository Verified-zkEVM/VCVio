#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Check the downstream probability codemod on fixture sources, without invoking Lake."""

from pathlib import Path
import importlib.util
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("migrate-native-probability.py")
spec = importlib.util.spec_from_file_location("migrate_native_probability", SCRIPT)
codemod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(codemod)


def migrate(text):
    report = codemod.Report()
    return codemod.migrate(text, "Fixture.lean", report), report.items


class EventTests(unittest.TestCase):
    def assertMigrates(self, source, expected):
        self.assertEqual(migrate(source)[0], expected)

    def test_singleton_events(self):
        self.assertMigrates("Pr[= a | mx]", "Pr{let x ← mx}[x = a]")
        self.assertMigrates("Pr[(· = f x) | g <$> mx]", "Pr{let y ← g <$> mx}[y = f x]")
        # Singleton events of earlier versions of the measure API.
        self.assertMigrates("Pr{mx}[= a] = Pr{g <$> my}[(· = (f b, c))]",
                            "Pr{let x ← mx}[x = a] = Pr{let x ← g <$> my}[x = (f b, c)]")

    def test_function_events(self):
        self.assertMigrates("Pr[fun x => x.1 = a | mx]", "Pr{let x ← mx}[x.1 = a]")
        self.assertMigrates("Pr[fun x ↦ p x | mx]", "Pr{let x ← mx}[p x]")
        self.assertMigrates("Pr[(fun z : ℕ => z > 3) | mx]", "Pr{let z ← mx}[z > 3]")
        self.assertMigrates("Pr[fun (z : α × β) => p z.1 | mx]", "Pr{let z ← mx}[p z.1]")
        self.assertMigrates("Pr[fun ⟨a, b⟩ => a = b | mx]", "Pr{let ⟨a, b⟩ ← mx}[a = b]")

    def test_sections_and_predicates(self):
        self.assertMigrates("Pr[(· ∈ S) | mx]", "Pr{let x ← mx}[x ∈ S]")
        self.assertMigrates("Pr[p | mx]", "Pr{let x ← mx}[p x]")
        self.assertMigrates("Pr[S.contains | mx]", "Pr{let x ← mx}[S.contains x]")
        self.assertMigrates("Pr[q ∘ f | mx]", "Pr{let x ← mx}[(q ∘ f) x]")
        # The bound name avoids the names the event and computation use.
        self.assertMigrates("Pr[p x | f x]", "Pr{let y ← f x}[(p x) y]")

    def test_failure_event(self):
        self.assertMigrates("Pr[⊥ | mx] = 0", "prFail mx = 0")
        self.assertMigrates("Pr[⊥ | f <$> mx] = 0", "prFail (f <$> mx) = 0")

    def test_multiline_computation(self):
        source = "Pr[= true | do\n    let y ← mx\n    pure y]"
        self.assertMigrates(source, "Pr{let x ← (do\n    let y ← mx\n    pure y)}[x = true]")

    def test_nested_events(self):
        self.assertMigrates("Pr[= a | mx] ≤ Pr[p | my] + ε",
                            "Pr{let x ← mx}[x = a] ≤ Pr{let x ← my}[p x] + ε")

    def test_unparsed_event_is_reported(self):
        out, items = migrate("theorem t : Pr[(· + ·) | mx] = 0 := sorry")
        self.assertIn("Pr[(· + ·) | mx]", out)
        self.assertEqual([(line, "legacy event" in msg) for _, line, msg in items], [(1, True)])

    def test_prose_in_comments_is_not_reported(self):
        out, items = migrate("/-- factors as `Pr[commit] · 1/|F|` -/\ndef d : Nat := 0")
        self.assertIn("Pr[commit]", out)
        self.assertEqual(items, [])

    def test_comments_convert_only_syntactic_events(self):
        source = "-- `Pr[= a | mx]`, `Pr[ |L| ≤ ℓ ]` and `Pr[good | run]`\n"
        self.assertMigrates(source,
                            "-- `Pr{let x ← mx}[x = a]`, `Pr[ |L| ≤ ℓ ]` and `Pr[good | run]`\n")

    def test_draw_items(self):
        self.assertMigrates("Pr{x ← mx}[p x]", "Pr{let x ← mx}[p x]")
        self.assertMigrates("Pr{x ← mx; y ← my x}[q x y]",
                            "Pr{let x ← mx; let y ← my x}[q x y]")
        self.assertMigrates("Pr{x : α ← mx}[p x]", "Pr{let x : α ← mx}[p x]")
        self.assertMigrates("Pr{_ ← mx}[True]", "Pr{let _ ← mx}[True]")
        # A multi-line right-hand side is parenthesized.
        self.assertMigrates("(h : Pr{y ←\n      $ᵗ α}[p y])", "(h : Pr{let y ← ($ᵗ α)}[p y])")
        self.assertMigrates("Pr{y ←\n      f a\n        b}[p y]",
                            "Pr{let y ← (f a\n        b)}[p y]")
        self.assertMigrates("Pr{x ← f a\n    b}[p x]", "Pr{let x ← (f a\n    b)}[p x]")
        self.assertMigrates("Pr{x ← (f a\n    b)}[p x]", "Pr{let x ← (f a\n    b)}[p x]")
        self.assertMigrates("Pr{x ← do\n    let y ← mx\n    pure y}[p x]",
                            "Pr{let x ← (do\n    let y ← mx\n    pure y)}[p x]")
        # `do` statements, patterns and singleton events are left alone.
        self.assertMigrates("Pr{let x ← mx; let y := f x}[p y]",
                            "Pr{let x ← mx; let y := f x}[p y]")
        self.assertMigrates("Pr{let (a, b) ← mx}[a = b]", "Pr{let (a, b) ← mx}[a = b]")
        self.assertMigrates("prFail mx", "prFail mx")

    def test_sequence_after_multiline_draw_is_reported(self):
        text, items = migrate("Pr{x ← f a\n    b; y ← g x}[p y]")
        self.assertEqual(text, "Pr{let x ← (f a\n    b); let y ← g x}[p y]")
        self.assertEqual([("do` block" in msg) for _, _, msg in items], [True])


class BinderTests(unittest.TestCase):
    def test_answer_binders_are_deleted(self):
        source = (
            "variable {ι : Type} {spec : OracleSpec ι}\n"
            "  [∀ t, MeasurableSpace (spec.Range t)] [∀ t, DiscreteMeasurableSpace (spec.Range t)]\n"
            "  [OracleSpec.IsMeasureSpec spec]\n"
            "\n"
            "omit [∀ t, DiscreteMeasurableSpace (spec.Range t)] in\n"
            "theorem t [∀ t : spec.Domain, MeasurableSpace (spec.Range t)] (x : Nat) : x = x := rfl\n"
            "theorem u [(t : spec.Domain) → MeasurableSpace (spec.Range t)] : True := trivial\n"
            "theorem v (t : ι) [MeasurableSpace (spec.Range t)] : True := trivial\n"
        )
        expected = (
            "variable {ι : Type} {spec : OracleSpec ι}\n"
            "  [OracleSpec.AnswerMeasure spec]\n"
            "\n"
            "theorem t (x : Nat) : x = x := rfl\n"
            "theorem u : True := trivial\n"
            "theorem v (t : ι) [MeasurableSpace (spec.Range t)] : True := trivial\n"
        )
        self.assertEqual(migrate(source)[0], expected)

    def test_variable_left_empty_is_deleted(self):
        source = ("variable\n  [∀ t, MeasurableSpace (spec.Range t)]\n\n"
                  "variable [∀ t, MeasurableSpace (spec₁.Range t)]\n"
                  "theorem t : True := trivial\n")
        self.assertEqual(migrate(source)[0], "\ntheorem t : True := trivial\n")

    def test_classes(self):
        out, items = migrate("variable [IsProbabilitySpec spec] [OracleSpec.IsUniformSpec spec']\n"
                             "instance : IsUniformSpec s := IsUniformSpec.ofFintypeInhabited s\n")
        self.assertEqual(out, "variable [OracleSpec.AnswerMeasure spec] "
                              "[OracleSpec.UniformAnswerMeasure spec']\n"
                              "instance : IsUniformSpec s := UniformAnswerMeasure.ofFiniteNonempty s\n")
        self.assertTrue(any("Fintype" in msg for _, _, msg in items))


class NameTests(unittest.TestCase):
    def test_renames(self):
        out, _ = migrate("exact (OracleComp.probEvent_mono h).trans (relTriple_of_evalSPMF_eq_left e)")
        self.assertEqual(out, "exact (OracleComp.prEvent_mono h).trans (relTriple_of_evalDistEq_left e)")

    def test_rename_respects_identifier_boundaries(self):
        self.assertEqual(migrate("probEvent_mono' h")[0], "probEvent_mono' h")
        self.assertEqual(migrate("my_probEvent_mono h")[0], "my_probEvent_mono h")

    def test_prEvent_le_one_takes_the_event_alone(self):
        out, items = migrate("exact prEvent_le_one _ _\nexact prEvent_le_one mx")
        self.assertEqual(out, "exact prEvent_le_one _\nexact prEvent_le_one mx")
        self.assertEqual([line for _, line, _ in items], [2])

    def test_failure_probability(self):
        self.assertEqual(migrate("probFailure mx ≤ 1 := probFailure_le_one mx")[0],
                         "prFail mx ≤ 1 := prFail_le_one mx")

    def test_quoted_names_are_kept(self):
        # A quoted Lean name denotes the name itself; a code span in prose is a mention.
        self.assertEqual(migrate("#[`SPMF, `probFailure]\n-- see `probFailure`\n")[0],
                         "#[`SPMF, `probFailure]\n-- see `prFail`\n")

    def test_game_equiv(self):
        out, _ = migrate("h : GameEquiv g₁ g₂\nh' : g₁ ≡ₚ g₂\nexact GameEquiv.symm h")
        self.assertEqual(out, "h : EvalDistEq g₁ g₂\nh' : g₁ =ᵈ g₂\nexact EvalDistEq.symm h")

    def test_legacy_names_are_reported_with_hints(self):
        _, items = migrate("theorem t : True := by\n  rw [probOutput_congr rfl h]\n  exact h")
        self.assertEqual(len(items), 1)
        self.assertEqual(items[0][1], 2)
        self.assertIn("EvalDistEq.prEvent_eq", items[0][2])


class ReportTests(unittest.TestCase):
    def test_answer_instances_are_reported(self):
        source = ("local instance : ∀ q,\n"
                  "    MeasurableSpace (([(pSpec l).Message]ₒ).Range q) := fun _ => ⊤\n"
                  "instance : IsUniformMeasureSpec s :=\n"
                  "  @IsUniformMeasureSpec.ofFiniteNonempty _ _ h₁ h₂ _ _\n")
        _, items = migrate(source)
        self.assertEqual(sorted(line for _, line, _ in items), [2, 4])


class ImportTests(unittest.TestCase):
    def test_moved_modules(self):
        source = ("module\n\n"
                  "public import VCVio.CryptoFoundations.ForkMeasure\n"
                  "public import VCVio.CryptoFoundations.SeededFork\n"
                  "import VCVio.OracleComp.Constructions.Fork\n"
                  "import VCVio.OracleComp.OracleComp\n")
        expected = ("module\n\n"
                    "public import VCVio.CryptoFoundations.ReplayFork\n"
                    "public import VCVio.CryptoFoundations.SeededFork\n"
                    "import VCVio.OracleComp.Constructions.Fork.Basic\n"
                    "import VCVio.OracleComp.OracleComp\n")
        self.assertEqual(migrate(source)[0], expected)

    def test_probability_forwarders_preserve_their_public_surface(self):
        source = ("public import VCVio.EvalDist.PFunctorMeasure.Core\n"
                  "public import VCVio.EvalDist.WithFailure\n"
                  "import VCVio.EvalDist.Defs.Measure.OptionT\n"
                  "import VCVio.EvalDist.Monad.Failure\n")
        expected = ("public import PolyFun.PFunctor.Free.Measure.EvalDist\n"
                    "public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure\n"
                    "public import VCVio.EvalDist.Defs.Measure.Core\n"
                    "public import PolyFun.Control.Monad.Measure.WithFailure\n"
                    "public import ToMathlib.MeasureTheory.Measure.GiryMonad\n"
                    "public import VCVio.EvalDist.ProbabilityNotation\n"
                    "import PolyFun.Control.Monad.Measure.OptionT\n"
                    "import PolyFun.Control.Monad.Measure.Failure\n")
        self.assertEqual(migrate(source)[0], expected)
        self.assertEqual(migrate(expected)[0], expected)

    def test_public_reexport_upgrades_existing_import_in_either_order(self):
        old = "public import ToMathlib.Probability.UniformOn\n"
        private = "import ToCslib.Probability.UniformOn\n"
        for source in (private + old, old + private):
            with self.subTest(source=source):
                self.assertEqual(migrate(source)[0], "public " + private)

    def test_shared_destination_uses_the_stronger_visibility(self):
        source = ("import ToMathlib.MeasureTheory.Measure.Option\n"
                  "public import ToMathlib.MeasureTheory.Measure.Except\n")
        expected = ("import ToCslib.MeasureTheory.Measure.Option\n"
                    "public import ToMathlib.MeasureTheory.Measure.GiryMonad\n"
                    "public import ToCslib.MeasureTheory.Measure.Except\n")
        self.assertEqual(migrate(source)[0], expected)

    def test_normal_meta_and_all_imports_keep_their_own_visibility(self):
        source = ("meta import ToCslib.Probability.UniformOn\n"
                  "import all ToCslib.Probability.UniformOn\n"
                  "public import ToMathlib.Probability.UniformOn\n")
        self.assertEqual(migrate(source)[0], source.replace("ToMathlib.", "ToCslib."))

    def test_removed_namespaces_leave_open_commands(self):
        self.assertEqual(migrate("open ENNReal OracleComp.EvalDist OracleComp.ProgramLogic\n")[0],
                         "open ENNReal OracleComp.ProgramLogic\n")
        self.assertEqual(migrate("open OracleComp.EvalDist in\ntheorem t : True := trivial\n")[0],
                         "theorem t : True := trivial\n")
        self.assertEqual(migrate("open scoped OracleComp.EvalDist\n")[0], "")
        self.assertEqual(migrate("open OracleComp.EvalDistEq\n")[0],
                         "open OracleComp.EvalDistEq\n")

    def test_unrelated_imports_are_untouched(self):
        source = "public import A\npublic import B\npublic import A\n"
        self.assertEqual(migrate(source)[0], source)


class FirstReleaseTests(unittest.TestCase):
    """Sources written against the measure API's first release land on the final names."""

    def assertMigrates(self, source, expected):
        self.assertEqual(migrate(source)[0], expected)

    def test_answer_measures(self):
        self.assertMigrates("[OracleSpec.IsMeasureSpec spec] [IsUniformMeasureSpec spec']",
                            "[OracleSpec.AnswerMeasure spec] [UniformAnswerMeasure spec']")
        self.assertMigrates("IsMeasureSpec.toMeasure t = IsUniformMeasureSpec.add.toMeasure t",
                            "AnswerMeasure.toMeasure t = UniformAnswerMeasure.add.toMeasure t")
        self.assertMigrates("h.toIsMeasureSpec, instIsUniformMeasureSpecChalSingleton, "
                            "spec.toPFunctor.IsMeasureSpec, fairCoinMeasureSpec",
                            "h.toAnswerMeasure, instUniformAnswerMeasureChalSingleton, "
                            "spec.toPFunctor.AnswerMeasure, fairCoinAnswerMeasure")
        self.assertMigrates("spec.probHandler, simulateQ_probHandler, ProbHandler spec",
                            "spec.uniformHandler, simulateQ_uniformHandler, ProbHandler spec")

    def test_packages_and_bundled_semantics(self):
        self.assertMigrates("MeasureDistEquiv₀ h₀ h₁ ∧ QueryImpl.Stateful.MeasureDistEquiv i j",
                            "DistEquiv₀ h₀ h₁ ∧ QueryImpl.Stateful.DistEquiv i j")
        self.assertMigrates("runtime.toMeasureSemanticsVia.evalDist mx = "
                            "(MeasureSemanticsVia.ofEvalDistSemantics m).evalDist mx",
                            "runtime.toSemanticsVia.evalDist mx = "
                            "(SemanticsVia.ofEvalDistSemantics m).evalDist mx")
        out, items = migrate("exact MeasureDistEquiv.of_step h")
        self.assertEqual(out, "exact DistEquiv.of_step h")
        self.assertEqual(len(items), 1)

    def test_expectation_interpretation_and_readings(self):
        self.assertMigrates("MeasureProgramLogic.toMAlgOrdered m, MeasureProgramLogic.Quantitative.wp",
                            "ExpectationWP.algebra m, ExpectationWP.Lower.wp")
        self.assertMigrates("OracleComp.Qualitative.wp_eq_mAlgOrdered_wp, OracleComp.Quantitative.triple, "
                            "OracleComp.Rel.Qualitative.triple",
                            "OracleComp.Necessary.wp_eq_mAlgOrdered_wp, OracleComp.Lower.triple, "
                            "OracleComp.Rel.Qualitative.triple")

    def test_modules(self):
        source = ("public import VCVio.OracleComp.EvalDist.MeasureSpec\n"
                  "import VCVio.StateSeparating.DistEquiv\n"
                  "import VCVio.StateSeparating.MeasureDistEquiv\n"
                  "import VCVio.ProgramLogic.Unary.WP.Qualitative\n")
        expected = ("public import VCVio.OracleComp.EvalDist.AnswerMeasure\n"
                    "import VCVio.StateSeparating.DistEquiv\n"
                    "import VCVio.ProgramLogic.Unary.WP.Necessary\n")
        self.assertMigrates(source, expected)

    def test_distribution_equations(self):
        # An equation of two output distributions is an equality in distribution.
        self.assertMigrates("(h : 𝒮[oa >>= f] = 𝒮[ob])", "(h : (oa >>= f) =ᵈ ob)")
        self.assertMigrates("(h : ∀ a, 𝒮[f a] = 𝒮[g a]) : 𝒮[mx] = 𝒮[my] ∧ True",
                            "(h : ∀ a, f a =ᵈ g a) : mx =ᵈ my ∧ True")
        # A pointwise mass, or a distribution passed as an argument, is left and reported.
        for source in ("𝒮[mx] x = 𝒮[my] x", "foo 𝒮[mx] = 𝒮[my]"):
            out, items = migrate(source)
            self.assertEqual(out, source)
            self.assertEqual(len(items), 1)

    def test_tables_record_chains_by_their_final_name(self):
        self.assertEqual([old for old, new in codemod.RENAMES.items() if new in codemod.RENAMES],
                         [])
        self.assertEqual([old for old, targets in codemod.MODULES.items()
                          if old in targets or any(t in codemod.MODULES for t in targets)], [])


class EventLemmaTests(unittest.TestCase):
    """The discrete event lemmas land on the measure lemmas stated on the same singleton shapes."""

    def assertMigrates(self, source, expected):
        self.assertEqual(migrate(source)[0], expected)

    def test_singleton_shapes(self):
        self.assertMigrates("rw [probOutput_bind_eq_tsum, tsum_probOutput_eq_one', "
                            "probOutput_ne_top]",
                            "rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.tsum_prEvent_eq_one, "
                            "(prEvent_ne_top _)]")
        self.assertMigrates("probOutput_eq_zero_of_not_mem_support hx, probEvent_le_one, "
                            "probOutput_pure",
                            "(prEvent_eq_zero_of_not_mem_support _) hx, (prEvent_le_one _), "
                            "prEvent_pure")

    def test_explicit_computation_renames(self):
        self.assertMigrates("exact le_antisymm probEvent_le_one h",
                            "exact le_antisymm (prEvent_le_one _) h")
        self.assertMigrates("probEvent_le_one.trans h", "(prEvent_le_one _).trans h")
        self.assertMigrates("-- see `probOutput_ne_top`", "-- see `prEvent_ne_top`")
        self.assertMigrates("rw [probOutput_bind_eq_sum_fintype]", "rw [(prEvent_bind_eq_sum_fintype _)]")
        self.assertMigrates("evalSPMF_bind, evalSPMF_map",
                            "evalDist_bind_of_discrete, evalDist_map_of_discrete")
        # A replacement whose arguments differ is reported, never rewritten: the qualified,
        # four-argument call would otherwise turn into a name that does not exist.
        out, items = migrate("OracleComp.DeferredSampling.evalSPMF_bind_congr_left _ _ _ h")
        self.assertEqual(out, "OracleComp.DeferredSampling.evalSPMF_bind_congr_left _ _ _ h")
        self.assertIn("EvalDistEq.bind_right mx hfg", items[0][2])
        self.assertMigrates("SPMFSemantics.withStateOracle, SPMFSemantics m, "
                            "evalSPMF_map_eq_of_evalSPMF_eq h f",
                            "SemanticsVia.withStateOracle, SemanticsVia m, EvalDistEq.map h f")

    def test_relational_event_bound(self):
        self.assertMigrates("probEvent_le_of_relTriple_imp h himp",
                            "prEvent_le_of_relTriple h himp")

    def test_qualified_occurrences_keep_one_namespace(self):
        self.assertMigrates("OracleComp.probOutput_bind_eq_tsum oa g p",
                            "OracleComp.prEvent_bind_eq_tsum oa g p")
        self.assertMigrates("OracleComp.tsum_probOutput_bind_mul",
                            "OracleComp.tsum_prEvent_bind_mul")

    def test_real_total_variation_is_reported(self):
        _, items = migrate("le_trans (tvDist_bind_right_le k a b) (tvDist_nonneg _ _)")
        self.assertEqual(sorted(name for _, _, name in items),
                         sorted(["`tvDist_bind_right_le`: `OracleComp.measureTVDist_bind_right_le` "
                                 "(real) or `OracleComp.measureETVDist_bind_right_le`",
                                 "`tvDist_nonneg`: `measureTVDist_nonneg` (real); `measureETVDist` "
                                 "is `ℝ≥0∞`-valued"]))

    def test_only_structures_on_every_answer_type_are_reported(self):
        _, items = migrate("theorem t {_ : MeasurableSpace (spec.Range u)} [h : ∀ t,\n"
                           "    MeasurableSpace (spec.Range t)] : True := by\n"
                           "  let _ : MeasurableSpace (spec.Range u) := ⊤\n"
                           "  · letI : MeasurableSpace (unifSpec.Range n) := ⊤\n    trivial")
        self.assertEqual([line for _, line, _ in items], [2])

    def test_mathlib_total_variation_is_not_a_legacy_name(self):
        _, items = migrate("exact MeasureTheory.tvDist_triangle _ _ _ |>.trans "
                           "(MeasureTheory.etvDist_ne_top _ _)")
        self.assertEqual(items, [])

    def test_statistical_distance_has_conditional_manual_hints(self):
        pairs = [
            ("Measure.etvDist", "MeasureTheory.Measure.statEDist"),
            ("Measure.tvDist_triangle", "MeasureTheory.Measure.statDist_triangle"),
            ("MeasureTheory.Measure.etvDist_bind_bind_le_lintegral",
             "MeasureTheory.Measure.statEDist_bind_bind_le_lintegral"),
            ("_root_.MeasureTheory.Measure.absDiff_apply_le_etvDist",
             "MeasureTheory.Measure.absDiff_apply_le_statEDist"),
            ("Measure.two_mul_tvDist_eq_tvDist_add_abs",
             "MeasureTheory.Measure.two_mul_statDist_eq_tvDist_add_abs"),
            ("MeasureTheory.etvDist_eq_two_mul_etvDist",
             "MeasureTheory.etvDist_eq_two_mul_statEDist"),
            ("Kernel.etvDist_comp_le", "ProbabilityTheory.Kernel.statEDist_comp_le"),
            ("InformationTheory.etvDist_le_one_sub_inv_maxDiv",
             "InformationTheory.statEDist_le_one_sub_inv_maxDiv"),
            ("Interaction.UC.ReactiveSecurity.advantage_eq_etvDist",
             "Interaction.UC.ReactiveSecurity.advantage_eq_statEDist"),
            ("OracleComp.ProgramLogic.Relational.approxRelTriple_eqRel_iff_etvDist_le",
             "OracleComp.ProgramLogic.Relational.approxRelTriple_eqRel_iff_statEDist_le"),
        ]
        for old, target in pairs:
            for prefix in ("#check ", "#check ``"):
                with self.subTest(old=old, prefix=prefix):
                    source = prefix + old
                    out, items = migrate(source)
                    self.assertEqual(out, source)
                    self.assertEqual(items, [("Fixture.lean", 1,
                        f"`{old}`: if this denotes VCVio's statistical distance, use `{target}`")])
                    self.assertEqual(migrate(prefix + target), (prefix + target, []))

    def test_statistical_distance_literals_and_unrelated_names_are_quiet(self):
        names = ["Measure.tvDist_triangle", "_root_.MeasureTheory.Measure.etvDist"]
        for name in names:
            sources = [
                f'#eval "{name}"',
                f'#eval r##"a " {name} " b"##',
                f'#eval "first line\n{name}\nlast line"',
                f'syntax "{name}" : term',
                f"#check «{name}»",
                f"#check `{name}",
                f"#check Foreign.{name}",
                f"#check «Foreign».{name}",
                f"#check {name}.lemma",
                f"#check {name}.«lemma»",
                f"#check {name}_custom",
                f"#check {name}!",
                f"/- /- nested -/ {name} -/ -- {name}",
            ]
            for source in sources:
                with self.subTest(source=source):
                    self.assertEqual(migrate(source), (source, []))
        for name in ('"tvDist"', "`tvDist", "MeasureTheory.etvDist", "MeasureTheory.tvDist_triangle", "μ.etvDist",
                     "etvDist_bind_bind_le_lintegral"):
            with self.subTest(name=name):
                self.assertEqual(migrate(name), (name, []))

    def test_short_spelling_inside_user_namespace_stays_manual(self):
        source = "namespace MyLibrary\n#check Measure.tvDist_triangle\nend MyLibrary"
        result, items = migrate(source)
        self.assertEqual(result, source)
        self.assertEqual(items, [("Fixture.lean", 2,
            "`Measure.tvDist_triangle`: if this denotes VCVio's statistical distance, "
            "use `MeasureTheory.Measure.statDist_triangle`")])

    def test_statistical_distance_is_not_a_legacy_name(self):
        _, items = migrate("exact Measure.statDist_triangle _ _ _ h₁ h₂ h₃ |>.trans "
                           "(MeasureTheory.Measure.statEDist_le_one _ _ h₁ h₂)")
        self.assertEqual(items, [])

    def test_no_name_is_both_renamed_and_reported(self):
        renamed = {**codemod.RENAMES, **codemod.EXPLICIT_COMPUTATION_RENAMES}
        self.assertEqual(len(renamed),
                         len(codemod.RENAMES) + len(codemod.EXPLICIT_COMPUTATION_RENAMES))
        self.assertEqual([k for k in renamed if k in codemod.LEGACY_HINTS], [])
        self.assertEqual([k for k in renamed if k in codemod.REPORT_NAMES], [])
        self.assertEqual([k for k, v in renamed.items() if v in renamed], [])


class RepositoryTests(unittest.TestCase):
    def test_repository_is_a_fixed_point(self):
        """Every tracked Lean source of the libraries is unchanged by the codemod: a retired name
        that reappears is reported here, with no build."""
        root = SCRIPT.parent.parent
        output = subprocess.check_output(["git", "ls-files", "-z", "*.lean"], cwd=root)
        listed = [name for name in output.decode("utf-8").split("\0")
                  if name and not name.startswith(("Interop/", "third_party/"))]
        self.assertTrue(listed, "No tracked Lean sources to check")
        changed = []
        for name in listed:
            text = (root / name).read_text(encoding="utf-8")
            if codemod.migrate(text, name, codemod.Report()) != text:
                changed.append(name)
        self.assertEqual(changed, [])


class ReleaseNoteTests(unittest.TestCase):
    """The tagged path reads its import moves from the upgrade notes in `docs/upgrades/`."""

    def write_notes(self, notes):
        temp = tempfile.TemporaryDirectory(prefix="vcvio-notes-")
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        for name, text in notes.items():
            (root / name).write_text(text)
        return root

    @staticmethod
    def note(old, new, *rows):
        table = "".join(f"| `{module}` | {cell} |\n" for module, cell in rows)
        return (f"# {old} → {new}\n\n## Imports\n\n| Previous module | Destination or action |\n"
                f"|---|---|\n{table}\n## Declarations in a different module\n\n"
                "| Declaration | Module |\n|---|---|\n| `Not.A` | `Row` |\n")

    def test_titles_order_the_releases(self):
        # File names sort v4.10.0 before v4.9.0; the titles put it after.
        root = self.write_notes({
            "v4.10.0.md": self.note("v4.9.0", "v4.10.0", ("B", "Remove this import.")),
            "v4.9.0.md": self.note("v4.8.0", "v4.9.0", ("A", "`B`, `C`")),
            "README.md": "# Not a release\n",
        })
        releases = codemod.read_releases(root)
        self.assertEqual([r.tag for r in releases], ["v4.8.0", "v4.9.0", "v4.10.0"])
        self.assertEqual(releases[0], codemod.Release("v4.8.0", {}, {}))
        self.assertEqual(releases[1].moved, {"A": ["B", "C"]})
        self.assertEqual(releases[2].removed, {"B": "Remove this import."})

    def test_malformed_notes_are_rejected(self):
        good = self.note("v1", "v2", ("A", "`B`"))
        for notes in [
            {"v2.md": good.replace("→ v2", "→ v3")},
            {"v2.md": good, "v4.md": self.note("v3", "v4")},
            {"v2.md": good, "v3.md": self.note("v1", "v3")},
            {"v2.md": self.note("v1", "v2", ("A", "`B`"), ("A", "`C`"))},
            {"v2.md": good.replace("| `A` |", "| A |")},
        ]:
            with self.subTest(notes=list(notes)), self.assertRaises(ValueError):
                codemod.read_releases(self.write_notes(notes))

    def test_repository_notes(self):
        releases = {r.tag: r for r in codemod.read_releases()}
        self.assertEqual(next(iter(releases)), "v4.18.0")
        self.assertEqual(releases["v4.23.0"].moved["ToMathlib.Control.MonadHom"],
                         ["ToMathlib.Control.Monad.Hom"])
        self.assertEqual(len(releases["v4.36.0"].moved[
            "ToMathlib.MeasureTheory.Measure.Coupling.Bind"]), 4)
        self.assertIn("ToMathlib.Control.Monad.Dijkstra", releases["v4.36.0"].removed)
        self.assertLessEqual(set(codemod.CODE_MIGRATIONS), set(releases))


class CommandLineTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="vcvio-migrate-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.file = self.root / "Lib" / "A.lean"
        self.file.parent.mkdir()
        self.file.write_text("theorem t : Pr[= a | mx] = 1 := sorry\n")
        (self.root / ".lake").mkdir()
        (self.root / ".lake" / "Dep.lean").write_text("Pr[= a | mx]\n")

    def run_codemod(self, *extra):
        return subprocess.run([sys.executable, str(SCRIPT), *extra, str(self.root)],
                              text=True, capture_output=True, timeout=60)

    def test_tag_boundaries(self):
        args = ("--from-tag", "v4.35.0", "--to-tag", "v4.36.0")
        original = ("/-\nimport ToMathlib.MeasureTheory.DiscreteInstances\n-/\n"
                    "public import ToMathlib.MeasureTheory.DiscreteInstances\n"
                    "#check MeasureTheory.Measure.etvDist_eq_sum_tsub\n"
                    "example := (runtime.evalDist x).etvDist y\n")
        self.file.write_text(original)
        result = self.run_codemod(*args, "--dry-run")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("ToCslib.MeasureTheory.MeasurableSpace.Instances", result.stdout)
        self.assertIn(".statEDist_eq_sum_tsub", result.stdout)
        self.assertIn("receiver is a measure", result.stderr)
        self.assertEqual(self.file.read_text(), original)
        self.assertEqual(self.run_codemod("--from-tag", "v4.34.0", "--to-tag", "v4.35.0").returncode, 0)
        self.assertEqual(self.file.read_text(), original)
        self.assertEqual(self.run_codemod(*args).returncode, 0)
        self.assertIn("/-\nimport ToMathlib.MeasureTheory.DiscreteInstances\n-/", self.file.read_text())
        self.assertEqual(self.run_codemod(*args, "--dry-run").stdout, "")

    def test_tag_intervals_compose_import_moves(self):
        self.file.write_text("import ToMathlib.Control.MonadHom\n")
        result = self.run_codemod("--from-tag", "v4.22.0", "--to-tag", "v4.29.0", "--dry-run")
        self.assertIn("+import ToMathlib.Control.Monad.Hom", result.stdout)
        self.assertNotIn("was removed", result.stderr)
        # v4.30.0 retires the module v4.23.0 moved it to.
        result = self.run_codemod("--from-tag", "v4.22.0", "--to-tag", "v4.30.0")
        self.assertEqual(self.file.read_text(), "import ToMathlib.Control.Monad.Hom\n")
        self.assertIn("ToMathlib.Control.Monad.Hom was removed in v4.30.0. Remove this import",
                      result.stderr)
        self.assertIn("docs/upgrades/v4.30.0.md", result.stderr)

    def test_invalid_tags_leave_sources_untouched(self):
        original = self.file.read_text()
        for args in [("--from-tag", "v4.35.0"), ("--from-tag", "main", "--to-tag", "v4.36.0"),
                     ("--from-tag", "v4.36.0", "--to-tag", "v4.35.0")]:
            self.assertNotEqual(self.run_codemod(*args).returncode, 0)
        self.assertEqual(self.file.read_text(), original)

    def test_dry_run_prints_a_diff(self):
        result = self.run_codemod("--dry-run")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("+theorem t : Pr{let x ← mx}[x = a] = 1 := sorry", result.stdout)
        self.assertIn("Pr[= a | mx]", self.file.read_text())

    def test_rewrite_is_idempotent_and_skips_lake(self):
        self.assertEqual(self.run_codemod().returncode, 0)
        once = self.file.read_text()
        self.assertEqual(once, "theorem t : Pr{let x ← mx}[x = a] = 1 := sorry\n")
        self.run_codemod()
        self.assertEqual(self.file.read_text(), once)
        self.assertEqual((self.root / ".lake" / "Dep.lean").read_text(), "Pr[= a | mx]\n")


if __name__ == "__main__":
    unittest.main()
