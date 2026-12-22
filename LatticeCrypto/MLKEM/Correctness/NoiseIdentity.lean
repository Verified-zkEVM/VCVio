/-
Copyright (c) 2026 Skas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skas
-/

module
public import LatticeCrypto.MLKEM.KPKE

/-!
# K-PKE decryption noise identity

Decryption computes the pre-compression value `w = v' - NTT⁻¹(ŝᵀ ∘ NTT(u'))` from the decoded
ciphertext. Unfolding encryption, the message-independent part of `w` cancels by the ring identity
`Σ_j (Σ_l A_{jl} s_l) y_j = Σ_i s_i (Σ_j A_{ji} y_j)`, which leaves

`w = μ + (eᵀy + e₂ - sᵀe₁ + ε_v - sᵀε_u)`,

where `μ = Decompress_1(ByteDecode_1(m))`, `ε_u = Decompress_du(Compress_du(u)) - u` and
`ε_v = Decompress_dv(Compress_dv(v + μ)) - (v + μ)` are the rounding errors of the two compressions.
The rounding errors stay explicit: the ring structure does not determine them.

The transform layer enters only through the `NTTRingLaws` interface, and the encoding only through
the `Encoding.Laws` round-trips for the two compressed ciphertext components.
-/

public section

namespace MLKEM
namespace KPKE

open LatticeCrypto

variable {params : Params}

/-! ## Summation rearrangement -/

/-- Summing a matrix-vector product against `y` in two orders gives the same value. -/
theorem sum_matrix_mul_comm {k : ℕ} {R : Type*} [CommRing R] (A : Fin k → Fin k → R)
    (s y : Fin k → R) :
    ∑ j, (∑ l, A j l * s l) * y j = ∑ i, s i * ∑ j, A j i * y j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Transform-domain algebra -/

section Transform

variable (ring : NTTRingOps) [laws : NTTRingLaws ring]

/-- The inverse transform is additive. -/
private theorem invNTT_add (a b : Tq) :
    ring.invNTT (a + b) = ring.invNTT a + ring.invNTT b :=
  TransformOps.fromHat_addHat ring a b

/-- The inverse transform, as an additive monoid homomorphism. -/
@[expose] private noncomputable def invNTTHom : Tq →+ Rq :=
  AddMonoidHom.mk' ring.invNTT fun a b => invNTT_add ring a b

/-- The inverse transform of a finite sum is the sum of the inverse transforms. -/
private theorem invNTT_sum {ι : Type*} (s : Finset ι) (f : ι → Tq) :
    ring.invNTT (∑ j ∈ s, f j) = ∑ j ∈ s, ring.invNTT (f j) :=
  map_sum (invNTTHom ring) f s

/-- The inverse transform of the forward transform is the identity. -/
private theorem invNTT_toHat (f : Rq) : ring.invNTT (ring.toHat f) = f :=
  laws.fromHat_toHat f

/-- The inverse transform of a transform-domain product with a transformed coefficient-domain
value is the coefficient-domain product. -/
private theorem invNTT_mulHat_toHat (a : Tq) (f : Rq) :
    ring.invNTT (ring.mulHat a (ring.toHat f)) = ring.invNTT a * f := by
  conv_lhs => rw [← laws.toHat_fromHat a]
  rw [← laws.toHat_mul]
  exact laws.fromHat_toHat _

/-- The inverse transform of a transform-domain dot product, with the second vector in the
coefficient domain, is the sum of the coefficientwise products. -/
theorem invNTT_dot_left {k : ℕ} (T : TqVec k) (y : RqVec k) :
    ring.invNTT (ring.dot T (ring.nttVec y)) = ∑ j, ring.invNTT (T.get j) * y.get j := by
  rw [TransformOps.dot_eq_sum, invNTT_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [TransformOps.hatVec_get]
  exact invNTT_mulHat_toHat ring _ _

/-- The inverse transform of the dot product of two coefficient-domain vectors, transformed
forward, is the sum of the coefficientwise products. -/
theorem invNTT_dot_nttVec {k : ℕ} (s x : RqVec k) :
    ring.invNTT (ring.dot (ring.nttVec s) (ring.nttVec x)) = ∑ j, s.get j * x.get j := by
  rw [invNTT_dot_left ring]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [TransformOps.hatVec_get]
  rw [invNTT_toHat ring]

/-- Component `i` of `NTT⁻¹(Âᵀ ∘ NTT(y))` is `Σ_j Â_{j,i} y_j`. -/
theorem invNTTVec_matTransposeVecMul_get {k : ℕ} (aHat : TqMatrix k k) (y : RqVec k) (i : Fin k) :
    (ring.invNTTVec (ring.matTransposeVecMul aHat (ring.nttVec y))).get i =
      ∑ j, ring.invNTT ((aHat.get j).get i) * y.get j := by
  rw [TransformOps.unhatVec_get]
  change ring.invNTT _ = _
  simp only [TransformOps.matTransposeVecMul, Vector.get_map]
  rw [invNTT_dot_left ring]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [TransformOps.transpose]

/-- Component `j` of `NTT⁻¹(Â ∘ NTT(s) + NTT(e))` is `Σ_l Â_{j,l} s_l + e_j`. -/
theorem invNTT_matVecMul_add_get {k : ℕ} (aHat : TqMatrix k k) (s e : RqVec k) (j : Fin k) :
    ring.invNTT ((ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e).get j) =
      ∑ l, ring.invNTT ((aHat.get j).get l) * s.get l + e.get j := by
  have h1 : (ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e).get j =
      ring.dot (aHat.get j) (ring.nttVec s) + ring.toHat (e.get j) := by
    simp [Vector.get_eq_getElem, TransformOps.matVecMul, TransformOps.nttVec,
      TransformOps.hatVec]
  rw [h1, invNTT_add ring, invNTT_dot_left ring, invNTT_toHat ring]

end Transform

/-! ## Distributivity on `Rq` -/

/-- Left distributivity of multiplication over addition in `Rq`. -/
private theorem rq_mul_add (f g h : Rq) : f * (g + h) = f * g + f * h :=
  (LatticeCrypto.vectorNegacyclicRing_instCommRing Coeff ringDegree).left_distrib f g h

/-- Right distributivity of multiplication over addition in `Rq`. -/
private theorem rq_add_mul (f g h : Rq) : (f + g) * h = f * h + g * h :=
  (LatticeCrypto.vectorNegacyclicRing_instCommRing Coeff ringDegree).right_distrib f g h

/-- Multiplication by a fixed element of `Rq` commutes with finite sums. -/
private theorem rq_mul_sum {ι : Type*} (s : Finset ι) (f : ι → Rq) (a : Rq) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i :=
  Finset.mul_sum s f a

/-- Finite sums in `Rq` split over addition. -/
private theorem rq_sum_add {ι : Type*} (s : Finset ι) (f g : ι → Rq) :
    ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i :=
  Finset.sum_add_distrib

/-! ## Ciphertext components and decryption -/

/-- The unrounded `u` of encryption, `NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁`. -/
@[expose] def cipherU {k : ℕ} (ring : NTTRingOps) (aHat : TqMatrix k k) (y e1 : RqVec k) : RqVec k :=
  ring.invNTTVec (ring.matTransposeVecMul aHat (ring.nttVec y)) + e1

/-- The unrounded `v` of encryption, `NTT⁻¹(tᵀ ∘ NTT(y)) + e₂`. -/
@[expose] def cipherV {k : ℕ} (ring : NTTRingOps) (tHat : TqVec k) (y : RqVec k) (e2 : Rq) : Rq :=
  ring.invNTT (ring.dot tHat (ring.nttVec y)) + e2

/-- Rounding error of the `u` compression: `Decompress_du(Compress_du(u)) - u`. -/
@[expose] def roundingU (encoding : Encoding params) (u : RqVec params.k) : RqVec params.k :=
  encoding.decompressDU (encoding.compressDU u) - u

/-- Rounding error of the `v` compression: `Decompress_dv(Compress_dv(v)) - v`. -/
@[expose] def roundingV (encoding : Encoding params) (v : Rq) : Rq :=
  encoding.decompressDV (encoding.compressDV v) - v

/-- The pre-compression value computed by decryption, before `compress1`. -/
@[expose] def decryptPoly (ring : NTTRingOps) (encoding : Encoding params)
    (dk : SecretKey params encoding) (c : Ciphertext params encoding) : Rq :=
  let uv := encoding.decodeCiphertext c.uEncoded c.vEncoded
  uv.2 - ring.invNTT (ring.dot (encoding.byteDecode12Vec dk.sHatEncoded) (ring.nttVec uv.1))

/-- The noise of decryption: `eᵀy + e₂ - sᵀe₁ + ε_v - sᵀε_u`, where `u` and `vMu` are the
unrounded ciphertext component `u` and the value `v + μ` that is compressed. -/
@[expose] noncomputable def noisePoly (encoding : Encoding params) (s e y e1 : RqVec params.k) (e2 : Rq)
    (u : RqVec params.k) (vMu : Rq) : Rq :=
  ∑ j, e.get j * y.get j + e2 - ∑ i, s.get i * e1.get i + roundingV encoding vMu
    - ∑ i, s.get i * (roundingU encoding u).get i

/-- Decryption recovers the message as `ByteEncode_1 ∘ Compress_1` of `decryptPoly`. -/
theorem decrypt_eq_byteEncode1_compress1_decryptPoly (ring : NTTRingOps)
    (encoding : Encoding params) (dk : SecretKey params encoding)
    (c : Ciphertext params encoding) :
    decrypt ring encoding dk c =
      encoding.byteEncode1 (encoding.compress1 (decryptPoly ring encoding dk c)) :=
  rfl

/-- Decryption noise identity: with the public key `t̂ = Â ∘ NTT(s) + NTT(e)`, decrypting an honest
encryption of `msg` yields `μ + noisePoly`, where `μ = Decompress_1(ByteDecode_1(msg))`. -/
theorem decryptPoly_eq_decompress1_add_noise (ring : NTTRingOps) [laws : NTTRingLaws ring]
    (encoding : Encoding params) (henc : Encoding.Laws encoding)
    (aHat : TqMatrix params.k params.k) (s e y e1 : RqVec params.k) (e2 : Rq) (msg : Message) :
    decryptPoly ring encoding { sHatEncoded := encoding.byteEncode12Vec (ring.nttVec s) }
        (encryptCore ring encoding aHat (ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e)
          y e1 e2 msg) =
      encoding.decompress1 (encoding.byteDecode1 msg) +
        noisePoly encoding s e y e1 e2 (cipherU ring aHat y e1)
          (cipherV ring (ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e) y e2 +
            encoding.decompress1 (encoding.byteDecode1 msg)) := by
  have hc : encryptCore ring encoding aHat (ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e)
      y e1 e2 msg = ciphertextOfUV encoding (cipherU ring aHat y e1)
        (cipherV ring (ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e) y e2) msg := rfl
  rw [hc]
  unfold decryptPoly ciphertextOfUV
  simp only [Encoding.decodeCiphertext, henc.byteDecodeDUVec_byteEncodeDUVec_compressDU,
    henc.byteDecodeDV_byteEncodeDV_compressDV, encoding.byteDecode12Vec_byteEncode12Vec]
  have hx : ∀ u : RqVec params.k,
      encoding.decompressDU (encoding.compressDU u) = u + roundingU encoding u := by
    intro u
    unfold roundingU
    refine Vector.ext fun i _ => ?_
    simp only [Vector.getElem_add, Vector.getElem_sub]
    exact (add_sub_cancel _ _).symm
  have hy : ∀ v : Rq, encoding.decompressDV (encoding.compressDV v) = v + roundingV encoding v := by
    intro v
    unfold roundingV
    exact (add_sub_cancel v _).symm
  have hget : ∀ (a b : RqVec params.k) (j : Fin params.k), (a + b).get j = a.get j + b.get j := by
    intro a b j
    exact Vector.getElem_add a b j.val j.isLt
  have hU : ∀ j : Fin params.k, (cipherU ring aHat y e1).get j =
      ∑ l, ring.invNTT ((aHat.get l).get j) * y.get l + e1.get j := by
    intro j
    unfold cipherU
    rw [hget, invNTTVec_matTransposeVecMul_get ring]
  have hV : cipherV ring (ring.matVecMul aHat (ring.nttVec s) + ring.nttVec e) y e2 =
      ∑ j, (∑ l, ring.invNTT ((aHat.get j).get l) * s.get l) * y.get j +
        ∑ j, e.get j * y.get j + e2 := by
    unfold cipherV
    rw [invNTT_dot_left ring]
    simp only [invNTT_matVecMul_add_get ring, rq_add_mul, rq_sum_add]
  have hcomm : ∑ j, (∑ l, ring.invNTT ((aHat.get j).get l) * s.get l) * y.get j =
      ∑ i, s.get i * ∑ j, ring.invNTT ((aHat.get j).get i) * y.get j :=
    sum_matrix_mul_comm (fun j l => ring.invNTT ((aHat.get j).get l)) (fun l => s.get l)
      (fun j => y.get j)
  rw [hx, hy, invNTT_dot_nttVec ring, hV, hcomm]
  simp only [hget, hU, rq_mul_add, rq_mul_sum, rq_sum_add]
  unfold noisePoly
  abel

end KPKE
end MLKEM
