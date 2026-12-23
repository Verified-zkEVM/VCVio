# GXMSS intervals as `NonemptyInterval`

The structure `GXMSS.IntervalMerkle.Interval` is removed. An interval of active epochs is a
`NonemptyInterval (Fin (2 ^ h))`; `HashSig.GXMSS.Interval.Merkle.Basic` imports
`ToMathlib.Order.Interval.Basic`, which imports `Mathlib.Order.Interval.Basic`.

- Replace `Interval h` with `NonemptyInterval (Fin (2 ^ h))`, the constructor `⟨first, last, hle⟩`
  with `⟨(first, last), hle⟩`, and `I.first`, `I.last`, `I.ordered` with `I.fst`, `I.snd`,
  `I.fst_le_snd`.
- Replace `Interval.full h` with `⊤`, written `(⊤ : NonemptyInterval (Fin (2 ^ h)))` where no other
  argument fixes `h`.
- Replace `Epoch.IsActive I e` with `e ∈ I` and `¬ Epoch.IsActive I e` with `e ∉ I`. Where a proof
  unfolded `Epoch.IsActive`, use `NonemptyInterval.mem_def`. The instance
  `Epoch.IsActive.instDecidable` is removed; `e ∈ I` is decided by `NonemptyInterval.decidableMem`
  in `ToMathlib.Order.Interval.Basic`, for every preorder with decidable `≤`.
- Replace `I.length` and `Interval.length I` with `GXMSS.IntervalMerkle.activeEpochCount I`, and
  `Interval.length_full` with `GXMSS.IntervalMerkle.activeEpochCount_full`.

The other declarations keep their names and take the new types: for example,
`GXMSS.IntervalMerkle.Epoch.isActive_full e : e ∈ (⊤ : NonemptyInterval (Fin (2 ^ h)))`, which
`NonemptyInterval.mem_top` (`@[simp]`) states for every bounded order.

Where a proof unfolded `Interval.full` to read its endpoints, use
`(⊤ : NonemptyInterval (Fin (2 ^ h))).fst = 0`, which holds by `rfl`, and `Fin.val_top` for the
value of `(⊤ : NonemptyInterval (Fin (2 ^ h))).snd`.

At a literal height such as `Fin (2 ^ 3)`, `simp` rewrites the type of `⊤` to
`NonemptyInterval (Fin 8)` before it rewrites with the lemmas stated at `⊤`. The `@[simp]` lemmas
among them write their `⊤` as `no_index ⊤`, so that `simp` still uses them there:
`GXMSS.IntervalMerkle.activeEpochCount_full`, `GXMSS.Interval.activeChainPositionCount_full`, and
in `GXMSS.Interval.Filler`, `targetCapacity_full`, `targetList_full`, `extractFillerOpening_full`,
`openingEvent_full`, `udAdvantage_full` and `preAdvantage_full`. Their statements are otherwise
unchanged.
