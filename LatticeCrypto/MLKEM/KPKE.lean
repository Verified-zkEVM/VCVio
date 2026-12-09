/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import LatticeCrypto.MLKEM.Encoding
public import LatticeCrypto.MLKEM.Primitives
public import VCVio.CryptoFoundations.AsymmEncAlg.Defs

/-!
# ML-KEM K-PKE

This file gives a spec-level implementation of the `K-PKE` component used by ML-KEM. The
arithmetic, encoding, and primitive operations are supplied abstractly, but the algorithm structure
follows FIPS 203 Section 5 closely.
-/

@[expose] public section


namespace MLKEM
namespace KPKE

/-- The semantic public key for K-PKE. -/
structure PublicKey (params : Params) (encoding : Encoding params) where
  /-- The serialized NTT-domain vector `ByteEncode_12(t̂)`, the first `384k` bytes of the
  encryption key `ek_PKE` (FIPS 203 Algorithm 13). -/
  tHatEncoded : encoding.EncodedTHat
  /-- The 32-byte seed `ρ`, the last 32 bytes of `ek_PKE`, from which `SampleNTT`
  (FIPS 203 Algorithm 7) expands the public matrix `Â`. -/
  rho : Seed32

/-- The semantic secret key for K-PKE. -/
structure SecretKey (params : Params) (encoding : Encoding params) where
  /-- The serialized NTT-domain secret vector `ByteEncode_12(ŝ)`, which is the whole decryption
  key `dk_PKE` (FIPS 203 Algorithm 13). -/
  sHatEncoded : encoding.EncodedTHat

/-- The semantic ciphertext for K-PKE. -/
structure Ciphertext (params : Params) (encoding : Encoding params) where
  /-- The first component `c₁ = ByteEncode_du(Compress_du(u))` (FIPS 203 Algorithm 14). -/
  uEncoded : encoding.EncodedU
  /-- The second component `c₂ = ByteEncode_dv(Compress_dv(v))` (FIPS 203 Algorithm 14). -/
  vEncoded : encoding.EncodedV

variable {params : Params}
variable {encoding : Encoding params}

/-- Public keys have decidable equality when their encoded polynomial payload does. -/
instance [DecidableEq encoding.EncodedTHat] : DecidableEq (PublicKey params encoding) := by
  intro x y
  cases x
  cases y
  simp only [PublicKey.mk.injEq]
  infer_instance

/-- Secret keys have decidable equality when their encoded polynomial payload does. -/
instance [DecidableEq encoding.EncodedTHat] : DecidableEq (SecretKey params encoding) := by
  intro x y
  cases x
  cases y
  simp only [SecretKey.mk.injEq]
  infer_instance

/-- Ciphertexts have decidable equality when their encoded components do. -/
instance [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] :
    DecidableEq (Ciphertext params encoding) := by
  intro x y
  cases x
  cases y
  simp only [Ciphertext.mk.injEq]
  infer_instance

/-- The key relation of K-PKE key generation (FIPS 203 Algorithm 13, lines 16-20): from the public
matrix `Â` and the secret and error vectors `s` and `e`, form `t̂ = Â ∘ NTT(s) + NTT(e)` and
serialize `t̂` (the vector part of the encryption key) and `ŝ = NTT(s)` (the decryption key).
`keygenFromSeed` applies it to the matrix and the noise it derives from a seed. -/
def keygenCore (ring : NTTRingOps) (encoding : Encoding params)
    (aHat : TqMatrix params.k params.k) (s e : RqVec params.k) :
    encoding.EncodedTHat × SecretKey params encoding :=
  let sHat := ring.nttVec s
  let eHat := ring.nttVec e
  let tHat := ring.matVecMul aHat sHat + eHat
  (encoding.byteEncode12Vec tHat, { sHatEncoded := encoding.byteEncode12Vec sHat })

/-- K-PKE key generation from an explicit 32-byte seed.

This expands the input seed into the public matrix seed `rho` and sampling seed `sigma`,
samples the secret and error vectors, and applies `keygenCore`, which moves them into the NTT
domain, forms the public key relation `tHat = Ahat * sHat + eHat` and serializes the public and
secret outputs. -/
def keygenFromSeed (ring : NTTRingOps) (encoding : Encoding params)
    (prims : Primitives params encoding) (d : Seed32) :
    PublicKey params encoding × SecretKey params encoding :=
  let (rho, sigma) := prims.gKeygen d
  let aHat := prims.publicMatrix rho
  let s := prims.sampleVecEta1 sigma 0
  let e := prims.sampleVecEta1 sigma params.k
  let keys := keygenCore ring encoding aHat s e
  ({ tHatEncoded := keys.1, rho := rho }, keys.2)

/-- The ciphertext of K-PKE encryption from the noisy values `u` and `v` before the message is
added (FIPS 203 Algorithm 14, lines 20-23): add `μ = Decompress_1(ByteDecode_1(m))` to `v`,
then compress and serialize both components. -/
def ciphertextOfUV (encoding : Encoding params) (u : RqVec params.k) (v : Rq) (msg : Message) :
    Ciphertext params encoding :=
  let mu := encoding.decompress1 (encoding.byteDecode1 msg)
  { uEncoded := encoding.byteEncodeDUVec (encoding.compressDU u)
    vEncoded := encoding.byteEncodeDV (encoding.compressDV (v + mu)) }

/-- The ciphertext computation of K-PKE encryption (FIPS 203 Algorithm 14, lines 18-23): from the
public matrix `Â`, the public vector `t̂`, the ephemeral secret `y` and the errors `e₁` and `e₂`,
form `u = NTT⁻¹(Âᵀ ∘ NTT(y)) + e₁` and `v = NTT⁻¹(t̂ᵀ ∘ NTT(y)) + e₂`, and apply
`ciphertextOfUV`. `encrypt` applies it to the decoded public key and the noise it derives from
the coins. -/
def encryptCore (ring : NTTRingOps) (encoding : Encoding params)
    (aHat : TqMatrix params.k params.k) (tHat : TqVec params.k) (y e1 : RqVec params.k) (e2 : Rq)
    (msg : Message) : Ciphertext params encoding :=
  let yHat := ring.nttVec y
  let u := ring.invNTTVec (ring.matTransposeVecMul aHat yHat) + e1
  let v := ring.invNTT (ring.dot tHat yHat) + e2
  ciphertextOfUV encoding u v msg

/-- K-PKE encryption with explicit coins.

This decodes the public key, deterministically derives the ephemeral secret and noise terms from
`coins`, and applies `encryptCore`, which computes the ML-KEM ciphertext components `(u, v)` and
then compresses and serializes them into the abstract ciphertext representation. -/
def encrypt (ring : NTTRingOps) (encoding : Encoding params)
    (prims : Primitives params encoding) (ek : PublicKey params encoding) (msg : Message)
    (coins : Coins) : Ciphertext params encoding :=
  let tHat := encoding.byteDecode12Vec ek.tHatEncoded
  let aHat := prims.publicMatrix ek.rho
  let y := prims.sampleVecEta1 coins 0
  let e1 := prims.sampleVecEta2 coins params.k
  let e2 := prims.prfEta2 coins (2 * params.k)
  encryptCore ring encoding aHat tHat y e1 e2 msg

/-- The message computation of K-PKE decryption (FIPS 203 Algorithm 15): decode the ciphertext
into its semantic `(u, v)` components, subtract the secret-key contribution from `v`, and
re-encode the resulting message representative as the recovered 32-byte plaintext. -/
def decryptCore (ring : NTTRingOps) (encoding : Encoding params)
    (dk : SecretKey params encoding) (c : Ciphertext params encoding) : Message :=
  let (u', v') := encoding.decodeCiphertext c.uEncoded c.vEncoded
  let sHat := encoding.byteDecode12Vec dk.sHatEncoded
  let w := v' - ring.invNTT (ring.dot sHat (ring.nttVec u'))
  encoding.byteEncode1 (encoding.compress1 w)

/-- K-PKE decryption: `decryptCore`, which decodes the ciphertext into its semantic `(u, v)`
components, subtracts the secret-key contribution from `v`, and re-encodes the resulting message
representative as the recovered 32-byte plaintext. -/
def decrypt (ring : NTTRingOps) (encoding : Encoding params)
    (_prims : Primitives params encoding) (dk : SecretKey params encoding)
    (c : Ciphertext params encoding) : Message :=
  decryptCore ring encoding dk c

/-- Package the spec-level K-PKE as an explicit-coins public-key encryption scheme. -/
def asExplicitCoins (params : Params) (ring : NTTRingOps) (encoding : Encoding params)
    (prims : Primitives params encoding) :
    AsymmEncAlg.ExplicitCoins ProbComp Message (PublicKey params encoding)
      (SecretKey params encoding) Coins (Ciphertext params encoding) where
  keygen := do
    let d ← $ᵗ Seed32
    return keygenFromSeed ring encoding prims d
  encrypt := encrypt ring encoding prims
  decrypt := fun sk c => some (decrypt ring encoding prims sk c)

end KPKE
end MLKEM
