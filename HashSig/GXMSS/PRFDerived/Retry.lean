/-
Copyright (c) 2026 Matthias Meijers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthias Meijers
-/

module
public import HashSig.GXMSS.PRFDerived.Query
public import HashSig.GXMSS.Scheme

/-!
# Signing from a list of derived randomizers

`retryRandomizers` is the list of the `budget` randomizers derived for one epoch and message, in
attempt order. `signResult` runs the first-success search of the encoding over a list of
randomizers and maps a successful word to its signature; the result records the number of the
successful attempt and the randomizers consumed.
-/

public section
namespace GXMSS.PRFDerived
open IncomparableEncoding GXMSS VCVio.Algorithms
variable {Key PP T X H M R Response : Type} {h w v : ℕ}

/-- The retry queries for attempts `0, ..., budget - 1`, in order. -/
@[expose] def retryCoordinates (budget : ℕ) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    List (Query PP M h v) :=
  List.ofFn fun attempt : Fin budget => Query.retry pp epoch message attempt.val

/-- The ordered randomizers for attempts `0, ..., budget - 1`. -/
@[expose] def retryRandomizers (budget : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) : List R :=
  List.ofFn fun attempt : Fin budget =>
    interpretation.retryRandomizer (evaluate key (.retry pp epoch message attempt.val))

/-- There are `budget` derived randomizers. -/
theorem retryRandomizers_length (budget : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    (retryRandomizers budget evaluate interpretation key pp epoch message).length = budget :=
  List.length_ofFn

/-- The derived randomizers are the responses at `retryCoordinates`, in order. -/
theorem retryRandomizers_eq_map (budget : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M) :
    retryRandomizers budget evaluate interpretation key pp epoch message =
      (retryCoordinates budget pp epoch message).map
        (fun query => interpretation.retryRandomizer (evaluate key query)) := by
  simp [retryRandomizers, retryCoordinates, List.map_ofFn, Function.comp_def]

/-- The randomizer at position `attempt` is the response to the retry query of that attempt. -/
theorem retryRandomizers_get (budget : ℕ) (evaluate : Evaluator Key PP M Response h v)
    (interpretation : Interpretation PP H R Response)
    (key : Key) (pp : PP) (epoch : Fin (2 ^ h)) (message : M)
    (attempt : Fin budget) :
    (retryRandomizers budget evaluate interpretation key pp epoch message).get
        (Fin.cast
          (retryRandomizers_length budget evaluate interpretation key pp epoch message).symm
          attempt) =
      interpretation.retryRandomizer (evaluate key (.retry pp epoch message attempt.val)) := by
  simp [retryRandomizers, Fin.cast]

/-- A first-success result over randomizers whose payload is a signature. -/
abbrev SignResult (R H : Type) (h v : ℕ) :=
  FirstSuccess.Result R (Signature R H h v)

/-- First-success signing over a list of randomizers: try them in order, and return the
signature of the first one whose encoding succeeds. -/
@[expose] def signResult (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizers : List R) : SignResult R H h v :=
  let sample : Fin randomizers.length → Id R := fun attempt => randomizers.get attempt
  (enc.retryIndexed sk.seed message epoch randomizers.length sample).map
    (GXMSS.signatureOfWord hash sk epoch)

/-- With no randomizers the result is exhaustion with nothing consumed. -/
theorem signResult_nil (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M) :
    signResult hash enc sk epoch message [] = .exhausted [] := rfl

/-- `signResult` on a nonempty list: succeed at the head if it encodes, and otherwise continue
with the tail, counting one more attempt and one more consumed randomizer. -/
theorem signResult_cons (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizer : R) (remaining : List R) :
    signResult hash enc sk epoch message (randomizer :: remaining) =
      match enc.encode sk.seed message randomizer epoch with
      | some word => .success (GXMSS.signatureOfWord hash sk epoch (word, randomizer))
          1 [randomizer]
      | none =>
          match signResult hash enc sk epoch message remaining with
          | .success signature attempt consumed =>
              .success signature (attempt + 1) (randomizer :: consumed)
          | .exhausted consumed => .exhausted (randomizer :: consumed) := by
  simp only [signResult, List.length_cons, IncomparableEncoding.retryIndexed_id_succ,
    List.get_cons_zero]
  cases hv : enc.encode sk.seed message randomizer epoch with
  | some word => simp [FirstSuccess.Result.map]
  | none =>
      cases htail : enc.retryIndexed (m := Id) sk.seed message epoch remaining.length
          (fun attempt => (remaining.get attempt : Id R))
      all_goals simp only [List.get_eq_getElem] at htail
      all_goals simp [htail, FirstSuccess.Result.map, FirstSuccess.Result.prepend]

/-- The signer consumes an ordered bounded prefix. Success records its positive one-based
prefix length; returned exhaustion consumes the complete supplied sequence. -/
theorem signResult_prefix (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizers : List R) :
    let result := signResult hash enc sk epoch message randomizers
    result.consumed = randomizers.take result.consumed.length ∧
      result.consumed.length ≤ randomizers.length ∧
      match result with
      | .success _ attempt _ => attempt = result.consumed.length ∧ 0 < attempt
      | .exhausted _ => result.consumed.length = randomizers.length := by
  have hobs := FirstSuccess.indexed_id_observations
    (enc.attempt sk.seed message epoch) randomizers.length randomizers.get
  simp only [List.ofFn_get] at hobs
  cases hresult : FirstSuccess.indexed (m := Id) (enc.attempt sk.seed message epoch)
      randomizers.length randomizers.get <;>
    simpa only [signResult, IncomparableEncoding.retryIndexed, hresult,
      FirstSuccess.Result.map, FirstSuccess.Result.consumed] using hobs

end GXMSS.PRFDerived
