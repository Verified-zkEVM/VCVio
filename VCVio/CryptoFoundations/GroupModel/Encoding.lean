/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.GroupModel.Oracle

/-!
# Encodings of table entries

`encImpl` answers an encoding query with the encoding of the entry a handle reads and leaves the
table unchanged. `decImpl` answers a decoding query with a fresh handle to the element a string
decodes to, appended to the table of its sort, or with `none` when the string decodes to nothing.
The adversary then holds a table entry whose logarithm nobody tracks. This is oblivious sampling
(Lipmaa, Parisella and Siim). Compatible handlers commute with transport along a model morphism
(`encImpl_map`, `decImpl_map`).

## References

* H. Lipmaa, R. Parisella, J. Siim, *Algebraic Group Model with Oblivious Sampling*,
  ePrint 2023/1504.
-/

public section

open OracleComp OracleSpec

namespace GroupModel

variable {S : Type} {V W E : S → Type}

/-- An encoding query names a sort and a handle in that sort. -/
@[expose] def encSpec (E : S → Type) : OracleSpec (S × Handle) := fun q => E q.1

/-- Encode a table entry without changing the table. -/
@[expose] def encImpl [∀ s, Zero (V s)] {m : Type → Type} [Monad m]
    (enc : (s : S) → V s → E s) : QueryImpl (encSpec E) (StateT (Tbl V) m) where
  toFun q tbl := pure (enc q.1 (lookup tbl q.1 q.2), tbl)

/-- An encoding query returns the encoding of the lookup and preserves state. -/
@[simp] theorem encImpl_apply [∀ s, Zero (V s)] {m : Type → Type} [Monad m]
    (enc : (s : S) → V s → E s) (q : S × Handle) (tbl : Tbl V) :
    (encImpl (m := m) enc q).run tbl = pure (enc q.1 (lookup tbl q.1 q.2), tbl) := rfl

/-- Compatible encodings commute with transport along a model morphism. -/
theorem encImpl_map {F : Type} [CommSemiring F] {σ : Sig S}
    [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)]
    [∀ s, AddCommMonoid (W s)] [∀ s, Module F (W s)]
    {M : Model F σ V} {N : Model F σ W} (φ : M.Hom N)
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (enc : (s : S) → V s → E s) (enc' : (s : S) → W s → E s)
    (henc : ∀ s, enc' s ∘ φ.toFun s = enc s) (q : S × Handle) (tbl : Tbl V) :
    Prod.map id (mapTbl fun s => φ.toFun s) <$> (encImpl (m := m) enc q).run tbl =
      (encImpl enc' q).run (mapTbl (fun s => φ.toFun s) tbl) := by
  change Prod.map id (mapTbl fun s => φ.toFun s) <$>
    (pure (enc q.1 (lookup tbl q.1 q.2), tbl) : m _) = _
  simp only [encImpl_apply, map_pure, Prod.map, id_eq, lookup_mapTbl, ← henc q.1,
    Function.comp_apply]

/-- A decoding query names a sort and a string of that sort's encoding. -/
@[expose] def decSpec (E : S → Type) : OracleSpec ((s : S) × E s) := fun _ => Option Handle

/-- Decode a string into a table entry. A string that decodes to `v` appends `v` to the table of
its sort and returns the fresh handle, the one `push` returns. A string that decodes to nothing
returns `none` and leaves the table unchanged. -/
@[expose] def decImpl [DecidableEq S] {m : Type → Type} [Monad m]
    (dec : (s : S) → E s → Option (V s)) : QueryImpl (decSpec E) (StateT (Tbl V) m) where
  toFun q tbl := pure ((dec q.1 q.2).elim (none, tbl) fun v => (some (tbl q.1).length,
    append tbl q.1 v))

/-- A decoding query appends the decoded element and returns its fresh handle, or returns `none`
and preserves state. -/
@[simp] theorem decImpl_apply [DecidableEq S] {m : Type → Type} [Monad m]
    (dec : (s : S) → E s → Option (V s)) (q : (s : S) × E s) (tbl : Tbl V) :
    (decImpl (m := m) dec q).run tbl = pure ((dec q.1 q.2).elim (none, tbl) fun v =>
      (some (tbl q.1).length, append tbl q.1 v)) := rfl

/-- Every reachable reply of the decoding handler extends the table. The handler may run in any
lawful monad whose support is lawful. -/
theorem decImpl_extends [DecidableEq S] {m : Type → Type} [Monad m] [LawfulMonad m]
    [MonadAttach m] [LawfulMonadAttach m] (dec : (s : S) → E s → Option (V s))
    (q : (s : S) × E s) (tbl : Tbl V) (z : Option Handle × Tbl V)
    (hz : z ∈ support ((decImpl (m := m) dec q).run tbl)) : Tbl.Extends tbl z.2 := by
  simp only [decImpl_apply] at hz
  obtain rfl := LawfulMonadAttach.eq_of_canReturn_pure hz
  cases dec q.1 q.2
  · exact Tbl.Extends.refl tbl
  · exact extends_append _ _ _

/-- Compatible decodings commute with transport along a model morphism. The lemma covers
decodings that do not depend on the table. The decoding oracle has no tracking or symbolic
instance: a decoded entry there would need a fresh basis element, which `dec` cannot supply. -/
theorem decImpl_map {F : Type} [CommSemiring F] {σ : Sig S} [DecidableEq S]
    [∀ s, AddCommMonoid (V s)] [∀ s, Module F (V s)]
    [∀ s, AddCommMonoid (W s)] [∀ s, Module F (W s)]
    {M : Model F σ V} {N : Model F σ W} (φ : M.Hom N)
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (dec : (s : S) → E s → Option (V s)) (dec' : (s : S) → E s → Option (W s))
    (hdec : ∀ s e, (dec s e).map (φ.toFun s) = dec' s e) (q : (s : S) × E s) (tbl : Tbl V) :
    Prod.map id (mapTbl fun s => φ.toFun s) <$> (decImpl (m := m) dec q).run tbl =
      (decImpl dec' q).run (mapTbl (fun s => φ.toFun s) tbl) := by
  change Prod.map id (mapTbl fun s => φ.toFun s) <$> (pure ((dec q.1 q.2).elim (none, tbl)
    fun v => (some (tbl q.1).length, append tbl q.1 v)) : m (Option Handle × Tbl V)) = _
  rw [decImpl_apply, map_pure, ← hdec q.1 q.2]
  cases dec q.1 q.2 <;> simp [mapTbl_append, mapTbl]

end GroupModel
