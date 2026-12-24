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
attempt order. `retryResult` runs the first-success search of the encoding over a list of
randomizers (`FirstSuccess.list`), and `signResult` maps the word it finds to a signature; the
result records the number of the successful attempt and the randomizers consumed.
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

/-- First-success search of the encoding over a list of randomizers: try them in order and return
the first word that encodes, with its randomizer. -/
@[expose] def retryResult (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (pp : PP) (message : M) (epoch : Fin (2 ^ h)) (randomizers : List R) :
    FirstSuccess.Result R (Codeword v (2 ^ w) × R) :=
  FirstSuccess.list (enc.attempt pp message epoch) randomizers

/-- With no randomizers the result is exhaustion with nothing consumed. -/
@[simp] theorem retryResult_nil (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (pp : PP) (message : M) (epoch : Fin (2 ^ h)) :
    retryResult enc pp message epoch [] = .exhausted [] := rfl

/-- `retryResult` on a nonempty list: succeed at the head if it encodes, and otherwise continue
with the tail, counting one more attempt and one more consumed randomizer. -/
theorem retryResult_cons (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (pp : PP) (message : M) (epoch : Fin (2 ^ h)) (randomizer : R) (remaining : List R) :
    retryResult enc pp message epoch (randomizer :: remaining) =
      match enc.encode pp message randomizer epoch with
      | some word => .success (word, randomizer) 1 [randomizer]
      | none => (retryResult enc pp message epoch remaining).prepend randomizer := by
  rw [retryResult, retryResult, FirstSuccess.list_cons, IncomparableEncoding.attempt]
  cases enc.encode pp message randomizer epoch <;> rfl

/-- A word and randomizer that `retryResult` returns encode the message. -/
theorem encode_of_retryResult_output (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (pp : PP) (message : M) (epoch : Fin (2 ^ h)) (randomizers : List R)
    (wr : Codeword v (2 ^ w) × R)
    (hout : (retryResult enc pp message epoch randomizers).output = some wr) :
    enc.encode pp message wr.2 epoch = some wr.1 := by
  induction randomizers with
  | nil => simp [FirstSuccess.Result.output] at hout
  | cons randomizer remaining ih =>
    rw [retryResult_cons] at hout
    cases hword : enc.encode pp message randomizer epoch with
    | some word =>
      rw [hword] at hout
      obtain rfl : (word, randomizer) = wr := by simpa [FirstSuccess.Result.output] using hout
      exact hword
    | none =>
      rw [hword] at hout
      exact ih (by simpa using hout)

/-- First-success signing over a list of randomizers: the signature of the first word that
encodes. -/
@[expose] def signResult (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizers : List R) : FirstSuccess.Result R (Signature R H h v) :=
  (retryResult enc sk.seed message epoch randomizers).map (GXMSS.signatureOfWord hash sk epoch)

/-- With no randomizers the result is exhaustion with nothing consumed. -/
@[simp] theorem signResult_nil (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M) :
    signResult hash enc sk epoch message [] = .exhausted [] := rfl

/-- `signResult` on a nonempty list: sign at the head if it encodes, and otherwise continue with
the tail, counting one more attempt and one more consumed randomizer. -/
theorem signResult_cons (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizer : R) (remaining : List R) :
    signResult hash enc sk epoch message (randomizer :: remaining) =
      match enc.encode sk.seed message randomizer epoch with
      | some word => .success (GXMSS.signatureOfWord hash sk epoch (word, randomizer))
          1 [randomizer]
      | none => (signResult hash enc sk epoch message remaining).prepend randomizer := by
  simp only [signResult, retryResult_cons]
  cases enc.encode sk.seed message randomizer epoch with
  | some word => rfl
  | none => exact FirstSuccess.Result.map_prepend _ _ _

/-- A signature returned by `signResult` is `GXMSS.signatureOfWord` of a word and a randomizer
that encode the message. -/
theorem exists_encode_of_signResult_output (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizers : List R) (signature : Signature R H h v)
    (hsig : (signResult hash enc sk epoch message randomizers).output = some signature) :
    ∃ wr : Codeword v (2 ^ w) × R, enc.encode sk.seed message wr.2 epoch = some wr.1 ∧
      signature = GXMSS.signatureOfWord hash sk epoch wr := by
  simp only [signResult, FirstSuccess.Result.output_map, Option.map_eq_some_iff] at hsig
  obtain ⟨wr, hout, rfl⟩ := hsig
  exact ⟨wr, encode_of_retryResult_output enc sk.seed message epoch randomizers wr hout, rfl⟩

/-- The randomizers that `signResult` consumes are a prefix of the list. -/
theorem consumed_signResult_prefix (hash : HashInstance PP T X H h w v)
    (enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w))
    (sk : GXMSS.SecretKey PP H h v) (epoch : Fin (2 ^ h)) (message : M)
    (randomizers : List R) :
    (signResult hash enc sk epoch message randomizers).consumed <+: randomizers := by
  rw [signResult, FirstSuccess.Result.consumed_map]
  exact FirstSuccess.consumed_list_prefix _ randomizers

/-- When `signResult` succeeds, its attempt number is the number of randomizers it consumed. -/
theorem attempt_eq_length_of_signResult_eq_success {hash : HashInstance PP T X H h w v}
    {enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)}
    {sk : GXMSS.SecretKey PP H h v} {epoch : Fin (2 ^ h)} {message : M}
    {randomizers : List R} {signature : Signature R H h v} {attempt : ℕ} {consumed : List R}
    (hsign : signResult hash enc sk epoch message randomizers =
      .success signature attempt consumed) :
    attempt = consumed.length := by
  rw [signResult, retryResult] at hsign
  cases hresult : FirstSuccess.list (enc.attempt sk.seed message epoch) randomizers with
  | success wr attempt' consumed' =>
    rw [hresult] at hsign
    simp only [FirstSuccess.Result.map, FirstSuccess.Result.success.injEq] at hsign
    obtain ⟨-, rfl, rfl⟩ := hsign
    exact FirstSuccess.attempt_eq_length_of_list_eq_success hresult
  | exhausted consumed' =>
    rw [hresult] at hsign
    simp [FirstSuccess.Result.map] at hsign

/-- When `signResult` succeeds, its attempt number is positive. -/
theorem attempt_pos_of_signResult_eq_success {hash : HashInstance PP T X H h w v}
    {enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)}
    {sk : GXMSS.SecretKey PP H h v} {epoch : Fin (2 ^ h)} {message : M}
    {randomizers : List R} {signature : Signature R H h v} {attempt : ℕ} {consumed : List R}
    (hsign : signResult hash enc sk epoch message randomizers =
      .success signature attempt consumed) :
    0 < attempt := by
  rw [signResult, retryResult] at hsign
  cases hresult : FirstSuccess.list (enc.attempt sk.seed message epoch) randomizers with
  | success wr attempt' consumed' =>
    rw [hresult] at hsign
    simp only [FirstSuccess.Result.map, FirstSuccess.Result.success.injEq] at hsign
    obtain ⟨-, rfl, rfl⟩ := hsign
    exact FirstSuccess.attempt_pos_of_list_eq_success hresult
  | exhausted consumed' =>
    rw [hresult] at hsign
    simp [FirstSuccess.Result.map] at hsign

/-- When `signResult` is exhaustion, it has consumed every randomizer of the list. -/
theorem consumed_eq_of_signResult_eq_exhausted {hash : HashInstance PP T X H h w v}
    {enc : IncomparableEncoding PP M R (Fin (2 ^ h)) v (2 ^ w)}
    {sk : GXMSS.SecretKey PP H h v} {epoch : Fin (2 ^ h)} {message : M}
    {randomizers : List R} {consumed : List R}
    (hsign : signResult hash enc sk epoch message randomizers = .exhausted consumed) :
    consumed = randomizers := by
  rw [signResult, retryResult] at hsign
  cases hresult : FirstSuccess.list (enc.attempt sk.seed message epoch) randomizers with
  | success wr attempt' consumed' =>
    rw [hresult] at hsign
    simp [FirstSuccess.Result.map] at hsign
  | exhausted consumed' =>
    rw [hresult] at hsign
    simp only [FirstSuccess.Result.map, FirstSuccess.Result.exhausted.injEq] at hsign
    subst hsign
    exact FirstSuccess.consumed_eq_of_list_eq_exhausted hresult

end GXMSS.PRFDerived
