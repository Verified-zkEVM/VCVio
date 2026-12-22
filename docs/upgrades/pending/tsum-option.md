# Summing over an option type

Keep the same import and theorem name. The second argument to `tsum_option f` now
proves `Summable (f ∘ some)`. For nonnegative extended reals,
`CompleteLattice.summable _` still works.

If you have the former hypothesis, restrict it to the image of `some`.
The omitted value at `none` is zero.

```lean
import ToMathlib.Topology.Algebra.InfiniteSum.Option
open Classical in
example {α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] [T2Space α]
    (f : Option β → α) (hf : Summable (Function.update f none 0)) :
    ∑' x : Option β, f x = f none + ∑' x : β, f (some x) := by
  apply tsum_option
  have hi : Function.Injective (@some β) := fun _ _ e => Option.some.inj e
  have h : Summable (Function.update f none 0 ∘ some) :=
    (hi.summable_iff (by
      rintro (_ | b) hb
      · simp
      · exact (hb ⟨b, rfl⟩).elim)).mpr hf
  simpa [Function.comp_def] using h
```
