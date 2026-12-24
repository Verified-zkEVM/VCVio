# GXMSS sum-typed tweak

`GXMSS.HashInstance` has one tweak field
`tweak : (Fin (2 ^ h) × Fin v × Fin (2 ^ w - 1)) ⊕ (Fin (h + 1) × Fin (2 ^ h)) ↪ T` in place of
the fields `chainTweak`, `treeTweak` and `chain_ne_tree`. `HashInstance.chainTweak` and
`HashInstance.treeTweak` are now definitions, `tweak` on the left and on the right summand, and
`HashInstance.chain_ne_tree` is a theorem with the same statement. Terms such as
`P.chainTweak c`, `P.treeTweak.injective` and `P.chain_ne_tree c t` need no change. A `simp` call
that reduced `chainTweak` or `treeTweak` of a `HashInstance` literal needs
`HashInstance.chainTweak` or `HashInstance.treeTweak` in its simp set, and a structure update
`{ P with chainTweak := … }` sets `tweak` instead.

To build a `HashInstance`, replace the three fields by `tweak`. When the tweak type is the sum
itself, replace

```lean
  chainTweak := ⟨Sum.inl, Sum.inl_injective⟩
  treeTweak := ⟨Sum.inr, Sum.inr_injective⟩
  chain_ne_tree := fun c t => Sum.inl_ne_inr (a := c) (b := t)
```

with `tweak := Function.Embedding.refl _`. When chain tweaks land in the left and tree tweaks in
the right summand of a sum type, use `Function.Embedding.sumMap` of the two embeddings into the
summands. Otherwise, give `Sum.elim` of the two maps with `Function.Injective.sumElim` of the two
injectivity proofs and the old `chain_ne_tree` proof:

```lean
  tweak := ⟨Sum.elim chainMap treeMap,
    Function.Injective.sumElim chainMap_injective treeMap_injective chain_ne_tree_proof⟩
```
