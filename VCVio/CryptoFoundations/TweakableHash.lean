/-
Copyright (c) 2026 Nicolas Consigny. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Consigny
-/

module
public import VCVio.OracleComp.ProbComp.Basic
public import VCVio.OracleComp.Constructions.UniformFinMeasure
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.ProbCompLift
public import ToMathlib.MeasureTheory.Measure.TotalVariation

/-!
# Tweakable Hash Families

A tweakable hash family `Th : PkSeed → Tweak → M → Y` generalizes `KeyedHashFamily` by
splitting the key into a *sampled* public seed and a *caller-supplied* abstract tweak. It is the
abstraction that the SLH-DSA / SPHINCS+ functions `F`, `H`, and `T_ℓ` instantiate (with the tweak
being the canonical encoded `ADRS` key), and against which their multi-target security notions
(`TweakableHash.SM_DT_TCR_Advantage`, `TweakableHash.SM_DT_PRE_Advantage`) are stated.

This file provides the data abstraction and the collision predicate (`TweakableHash.Collision`,
`TweakableHash.IsCollision`), which reductions use for the collisions they extract. It also states
`TweakableHash.EpsilonUniform`, the `ε`-uniformity of a hash with a randomized input (Definition 2
of DKKW25). The security games live under `HardnessAssumptions/TweakableHash/`. They take a
`TweakableHash` whole rather than a partially-applied function, because `seedGen` is what samples
the public parameter that the game must withhold from the adversary during target selection.

With `Tweak := Unit` this is definitionally a keyed hash family
(`seedGen : ProbComp PkSeed`, `eval : PkSeed → M → Y`), so nothing is lost relative to the
existing `KeyedHashFamily` surface.

## Collections

`TweakableHashCollection` is a family of tweakable hashes sharing one public seed and one tweak
space, differing only in their message types. SLH-DSA's `F`, `H` and `T_ℓ` under one `PK.seed` and
one `ADRS` space form such a collection. It carries no `seedGen` of its own: a game samples one
seed, from the attacked member's `TweakableHash.seedGen`, and hands it to every member.

Indexing is by an explicit `ι`. HK22 and BDHMS24 both key a collection member by the *length* of the
queried message, which cannot name two members of equal message length; `ι` can.

The security notions under `HardnessAssumptions/TweakableHash/` take the attacked member and the
collection as separate parameters, as BDHMS24's `Game^{SM-DT-TCR-C}_{A,THF,THF_C,t}` does. Whether
the attacked member is itself in the collection is therefore fixed at instantiation:

- `empty` gives the stand-alone notion, where the collection oracle is unqueryable. This is DKKW25
  Def. 3, whose adversary has the challenge oracle and nothing else.
- `cons th thColl` puts the attacked member in its own collection at index `none`, which is HK22's
  `Th_m ∈ Th_λ`. HK22 motivates it explicitly: a challenge query may depend on the output of
  another member of the collection, "or even the same function but with different tweaks".

## References

* [HK22] Hülsing and Kudinov, *Recovering the Tight Security Proof of SPHINCS+*,
  [ePrint 2022/346](https://eprint.iacr.org/2022/346).
* [BDHMS24] Barbosa, Dupressoir, Hülsing, Meijers and Strub, *A Tight Security Proof for SPHINCS+,
  Formally Verified*, [ePrint 2024/910](https://eprint.iacr.org/2024/910).
* [DKKW25] Drake, Khovratovich, Kudinov and Wagner, *Hash-Based Multi-Signatures for Post-Quantum
  Ethereum*, [ePrint 2025/055](https://eprint.iacr.org/2025/055).
-/

@[expose] public section

open OracleComp

/-- A tweakable hash family: a sampled public seed plus a deterministic evaluation taking a
public seed, a tweak, and a message to a digest. -/
structure TweakableHash (PkSeed Tweak M Y : Type) where
  /-- Sample the public seed `PK.seed`. -/
  seedGen : ProbComp PkSeed
  /-- Evaluate the tweakable hash at a public seed, tweak, and message. -/
  eval : PkSeed → Tweak → M → Y

namespace TweakableHash

variable {PkSeed Tweak Y : Type}

/-- The two-input node hash `(left ‖ right) ↦ digest` at a fixed seed and tweak, as used to
combine sibling nodes in a Merkle tree. -/
def nodeHash (th : TweakableHash PkSeed Tweak (Y × Y) Y) (pk : PkSeed) (t : Tweak)
    (l r : Y) : Y :=
  th.eval pk t (l, r)

/-- Two inputs hashed under one tweak: a candidate collision of a tweakable hash. -/
structure Collision (Tweak M : Type) where
  /-- The tweak of both evaluations. -/
  tweak : Tweak
  /-- The first input. -/
  first : M
  /-- The second input. -/
  second : M

/-- `c` is a collision of `th` at the public seed `pk`: its two inputs differ and have the same
hash under its tweak. -/
def IsCollision {M : Type} (th : TweakableHash PkSeed Tweak M Y) (pk : PkSeed)
    (c : Collision Tweak M) : Prop :=
  c.first ≠ c.second ∧ th.eval pk c.tweak c.first = th.eval pk c.tweak c.second

instance {M : Type} [DecidableEq M] [DecidableEq Y] (th : TweakableHash PkSeed Tweak M Y)
    (pk : PkSeed) (c : Collision Tweak M) : Decidable (th.IsCollision pk c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A collision with its two inputs swapped is a collision. -/
theorem IsCollision.symm {M : Type} {th : TweakableHash PkSeed Tweak M Y} {pk : PkSeed}
    {c : Collision Tweak M} (hc : th.IsCollision pk c) :
    th.IsCollision pk ⟨c.tweak, c.second, c.first⟩ :=
  ⟨hc.1.symm, hc.2.symm⟩

/-- Two distinct values whose images under an injective map into the input type have the same
hash give a collision. -/
theorem isCollision_of_embedding {M A : Type} (th : TweakableHash PkSeed Tweak M Y)
    (pk : PkSeed) (t : Tweak) (embed : A ↪ M) {x y : A} (hne : x ≠ y)
    (heq : th.eval pk t (embed x) = th.eval pk t (embed y)) :
    th.IsCollision pk ⟨t, embed x, embed y⟩ :=
  ⟨fun h => hne (embed.injective h), heq⟩

/-- The hash `th` is `ε`-uniform (Definition 2 of DKKW25). For every public seed `pk`, tweak `t`
and message `msg`, the output distribution of `th.eval pk t (msg, r)`, with `r` drawn from
`sample` under `runtime`, is within statistical distance `ε` (`Measure.statEDist`) of
`uniformOn Set.univ`. That measure is uniform on a finite nonempty `Y` and is zero otherwise.
`statEDist` ranges over the measurable sets of `Y`; with every set measurable, as on `Codeword`, it
is the statistical distance. -/
def EpsilonUniform {m : Type → Type*} [Monad m] {M R : Type} [MeasurableSpace Y]
    (th : TweakableHash PkSeed Tweak (M × R) Y) (runtime : ProbCompRuntime m) (sample : m R)
    (ε : ENNReal) : Prop :=
  ∀ (pk : PkSeed) (t : Tweak) (msg : M),
    (runtime.evalDist ((fun r => th.eval pk t (msg, r)) <$> sample)).statEDist
      (ProbabilityTheory.uniformOn Set.univ) ≤ ε

end TweakableHash

/-! ## Collections of tweakable hashes -/

/-- A collection of tweakable hashes indexed by `ι`, sharing one public seed, one tweak space and
one digest space, and differing only in their message types. This is the shape of SLH-DSA's `F`, `H`
and `T_ℓ` under a single `PK.seed` and a single `ADRS` space.

There is deliberately no `seedGen` field. A security game samples exactly one seed, from the
`TweakableHash.seedGen` of the member under attack, and evaluates every member at it. A collection
carrying its own sampler would let a game measure the attacked member and the simulated members at
two independent seeds. -/
structure TweakableHashCollection (ι PkSeed Tweak Y : Type) where
  /-- The message type of the member at index `i`. -/
  Msg : ι → Type
  /-- Evaluate the member at index `i` on a public seed, tweak, and message. -/
  eval : (i : ι) → PkSeed → Tweak → Msg i → Y

namespace TweakableHashCollection

/-- The empty collection, indexed by `Empty`. A game instantiated at this collection has a
collection oracle whose query type is uninhabited, hence unqueryable, which is exactly the
stand-alone form of the notion. -/
def empty (PkSeed Tweak Y : Type) : TweakableHashCollection Empty PkSeed Tweak Y where
  Msg i := i.elim
  eval i := i.elim

/-- `thColl` extended with `th` at index `none`.

This is how a game instantiation places its *attacked* member inside its own collection, which is
what HK22's `Th_m ∈ Th_λ` asks for. The point is not bookkeeping: with the seed withheld during
target selection, the challenge oracle evaluates the attacked member only at target tweaks and
under the target cap. Without `cons`, the attacked member cannot be evaluated at a tweak that is
not a target, and a reduction may need to do exactly that.

Membership is definitional rather than a hypothesis: `cons_eval_none` is `rfl`. -/
def cons {ι PkSeed Tweak M Y : Type} (th : TweakableHash PkSeed Tweak M Y)
    (thColl : TweakableHashCollection ι PkSeed Tweak Y) :
    TweakableHashCollection (Option ι) PkSeed Tweak Y where
  Msg := fun | none => M | some i => thColl.Msg i
  eval := fun | none => th.eval | some i => thColl.eval i

variable {ι PkSeed Tweak M Y : Type} {th : TweakableHash PkSeed Tweak M Y}
  {thColl : TweakableHashCollection ι PkSeed Tweak Y}

@[simp] theorem cons_eval_none : (cons th thColl).eval none = th.eval := rfl

@[simp] theorem cons_eval_some (i : ι) : (cons th thColl).eval (some i) = thColl.eval i := rfl

/-- Deliberately not `@[simp]`: `Msg` occurs inside the query type of the collection oracle's
`OracleSpec`, so rewriting it under a `simulateQ` strands the goal in a form the query lemmas can
no longer match. -/
theorem cons_Msg_none : (cons th thColl).Msg none = M := rfl

/-- Not `@[simp]`, for the reason given on `cons_Msg_none`. -/
theorem cons_Msg_some (i : ι) : (cons th thColl).Msg (some i) = thColl.Msg i := rfl

end TweakableHashCollection
