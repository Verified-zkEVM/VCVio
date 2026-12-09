/-
Copyright (c) 2026 VCVio Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: VCVio Contributors
-/

module

public import QuantumFoundations.MatrixMap.OpNorm
public import QuantumFoundations.MatrixMap.Pinching
public import VCVio.Quantum.Oracle.Permutation.Compressed

/-!
# Online-extraction commutator bound for compressed permutation oracles (Q1)

This module states the open Don–Fehr–Majenz–Schaffner / Chiesa–Di–Hu–Zheng Theorem 5.4 style
commutator bound for the Carolan–Majenz (`arXiv:2609.28469`) two-sided compressed permutation
oracle `truncatedCpPermOracle` over an arbitrary (not necessarily monotone) labelling
`π : PermDatabase S → ι`.

Carolan–Majenz (`arXiv:2609.28469`, Lemma 5.2) gives a sparsity/commutator bound only for
increasing (`UpClosed`) database properties. On-the-fly Merkle extraction over a single
permutation database is non-monotone because late oracle insertions can populate subtrees and
flip an extraction state. As identified in Aria Naraghi's post-quantum soundness analysis for
leanVM (`https://ethresear.ch/t/26382`, §6 and §8;
`https://github.com/aryaethn/leanvm-pq-soundness`, §7.5 Lemma Q1), extending the commutator
estimate to arbitrary labellings `π : PermDatabase S → ι` under two-sided forward and inverse
queries is the core prerequisite for compressed-permutation online extraction.

## Target statement and status

* `Quantum.perm_commutator_bound_target`: **open target statement (left as `sorry`)** stating
  `‖[labelControlled (π ·) W, truncatedCpPermOracle S p t ⊗ₖ 1]‖²`
  `≤ c * PermDatabase.instability π t` for a universal constant `c > 0`, arbitrary finite
  `S`, `Aux`, `ι`, both query ports `p : PermutationPort`, and arbitrary (non-monotone) `π`.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Quantum

/-- **Target (Q1, commutator bound): non-monotone DFMS / CDHZ Theorem 5.4 commutator estimate
for the two-sided compressed permutation oracle.**

For a universal constant `c > 0`, every finite additive commutative group `S`, auxiliary system
`Aux`, label type `ι`, direction `p : PermutationPort` (`.forward` or `.inverse`), arbitrary
(non-monotone) database labelling `π : PermDatabase S → ι`, cutoff `t < |S|`, and label-preserving
unitaries `W l` commuting with `truncatedCpPermOracle S p t ⊗ₖ 1_Aux`, the commutator of
`V = ∑ l, P^(l) W l` with `truncatedCpPermOracle S p t ⊗ₖ 1_Aux` has squared operator norm at
most `c * (PermDatabase.instability π t).toReal`. -/
theorem perm_commutator_bound_target :
    ∃ c : ℝ, 0 < c ∧
      ∀ (S Aux ι : Type) [Fintype S] [DecidableEq S] [AddCommGroup S]
        [Fintype Aux] [DecidableEq Aux] [DecidableEq ι]
        (p : PermutationPort) (π : PermDatabase S → ι) (t : ℕ),
        t < Fintype.card S →
        ∀ (W : ι → Matrix (((S × S) × PermDatabase S) × Aux)
            (((S × S) × PermDatabase S) × Aux) ℂ),
          (∀ l a b, W l a b ≠ 0 → π a.1.2 = π b.1.2) →
          (∀ l, W l ∈ Matrix.unitaryGroup _ ℂ) →
          (∀ l, W l * (truncatedCpPermOracle S p t ⊗ₖ (1 : Matrix Aux Aux ℂ)) =
            (truncatedCpPermOracle S p t ⊗ₖ (1 : Matrix Aux Aux ℂ)) * W l) →
          ‖Matrix.labelControlled
              (fun a : ((S × S) × PermDatabase S) × Aux ↦ π a.1.2) W *
                (truncatedCpPermOracle S p t ⊗ₖ (1 : Matrix Aux Aux ℂ)) -
              (truncatedCpPermOracle S p t ⊗ₖ (1 : Matrix Aux Aux ℂ)) *
                Matrix.labelControlled
                  (fun a : ((S × S) × PermDatabase S) × Aux ↦ π a.1.2) W‖ ^ 2 ≤
            c * (PermDatabase.instability π t).toReal := by
  sorry

end Quantum
