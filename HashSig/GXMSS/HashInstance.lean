/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import VCVio.CryptoFoundations.TweakableHash

/-!
# Common hash instance for generalized XMSS

The common hash, input embeddings and tweaks of Constructions 1 and 2 of Drake, Khovratovich,
Kudinov and Wagner, ePrint 2025/055. The paper assumes the tree tweaks injective and the chain
tweaks injective with images disjoint from those of the tree tweaks. Here both are one injective
`HashInstance.tweak` on the sum of chain and tree positions.
-/

public section

namespace GXMSS

/-- Shared deterministic hash interfaces. Epoch and chain labels are zero-based Lean indices;
positive chain steps are represented by `Fin (2^w-1)` and interpreted as their value plus one.
Input embedding images may overlap. One injective tweak map covers chain and tree positions, so
chain tweaks and tree tweaks have disjoint images. -/
structure HashInstance (PP T X H : Type) (h w v : ℕ) where
  /-- One common tweakable hash for all three input forms. -/
  thf : TweakableHash PP T X H
  /-- Embed a chain digest into the common input domain. -/
  digestInput : H ↪ X
  /-- Embed an ordered left/right pair into the common input domain. -/
  pairInput : (H × H) ↪ X
  /-- Embed an endpoint vector into the common input domain. -/
  vectorInput : (Fin v → H) ↪ X
  /-- Injective tweaks: chain positions (epoch, chain label and positive step) on the left, tree
  positions (the full level/index rectangle) on the right. -/
  tweak : (Fin (2 ^ h) × Fin v × Fin (2 ^ w - 1)) ⊕ (Fin (h + 1) × Fin (2 ^ h)) ↪ T

namespace HashInstance

variable {PP T X H : Type} {h w v : ℕ}

/-- Injective chain tweaks for epoch, chain label and positive step: `tweak` on the left. -/
@[expose] def chainTweak (P : HashInstance PP T X H h w v) :
    (Fin (2 ^ h) × Fin v × Fin (2 ^ w - 1)) ↪ T :=
  Function.Embedding.inl.trans P.tweak

/-- Injective tree tweaks on the full level/index rectangle: `tweak` on the right. -/
@[expose] def treeTweak (P : HashInstance PP T X H h w v) : (Fin (h + 1) × Fin (2 ^ h)) ↪ T :=
  Function.Embedding.inr.trans P.tweak

/-- Chain tweaks and tree tweaks have distinct images. -/
theorem chain_ne_tree (P : HashInstance PP T X H h w v) :
    ∀ c t, P.chainTweak c ≠ P.treeTweak t :=
  fun c t heq => Sum.inl_ne_inr (P.tweak.injective (a₁ := .inl c) (a₂ := .inr t) heq)

end HashInstance

end GXMSS
