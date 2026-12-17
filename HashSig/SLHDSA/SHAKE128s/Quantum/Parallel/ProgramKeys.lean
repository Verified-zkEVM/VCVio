/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SliceCanonical
public import HashSig.SLHDSA.SHAKE128s.Quantum.Canonical.Comparison.Experiment
import VCVio.EvalDist.Monad.UniformTable
import all HashSig.SLHDSA.SHAKE128s.Quantum.Fors.Deferred.Memo

/-!
# Key generation with a public-key-dependent table

FIPS key generation uses one fixed uniform table. The public key may select a smaller
domain for the rest of the experiment. Restricting the table preserves the joint
law with both keys when the smaller domain contains every canonical address.
-/

public section
open Quantum OracleComp OracleSpec MeasureTheory
open scoped ENNReal
namespace SLHDSA.SHAKE128s.CanonicalOverlay.Wire
open SLHDSA.SHAKE128s.CanonicalGraph RandomizerGate

local notation "extend" => OracleComp.extendTable (R := fun _ : Bytes => HashOutput)
local notation "Keys" => SecretKeyCore FIPS205.core × PublicKeyCore FIPS205.core
local notation "Draw" => (Digest × Digest) × (Cells × Padding)

/-- Decode the two FIPS public key fields as the digests used to select a program. -/
@[expose] def publicDigests (pk : PublicKeyCore FIPS205.core) : PublicKey :=
  ⟨Bridge.digestEquiv.symm pk.pkSeed, Bridge.digestEquiv.symm pk.pkRoot⟩

/-- The wire encoding preserves both fields of the program's public key. -/
theorem publicDigests_pkMap (pk : PublicKey) : publicDigests (Bridge.pkMap pk) = pk := by
  simp [publicDigests, Bridge.pkMap]

private theorem uniform_restrict {S T : Finset Bytes} (sub : S ⊆ T)
    (f : (S → HashOutput) → ℝ≥0∞) :
    expectMass ($ᵗ (T → HashOutput)) (fun raw =>
      f fun x => raw ⟨x.val, sub x.property⟩) = expectMass ($ᵗ (S → HashOutput)) f := by
  let : MeasurableSpace HashOutput := ⊤
  let : MeasurableSingletonClass HashOutput := ⟨fun _ => trivial⟩
  let i : S → T := fun x => ⟨x.val, sub x.property⟩
  have inj : Function.Injective i := fun _ _ eq => Subtype.ext (congrArg (fun z : T => z.val) eq)
  have law := evalDist_map_table_comp_injective ($ᵗ (S → HashOutput)) ($ᵗ (T → HashOutput))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample inj
  have eq := congrArg (fun μ : Measure (S → HashOutput) => ∫⁻ z, f z ∂μ) law
  rw [lintegral_evalDist_eq_tsum, lintegral_evalDist_eq_tsum, tsum_prEvent_map_mul] at eq
  exact eq

variable (T : Finset Bytes) (select : PublicKey → Finset Bytes)

/-- After key generation, retain the answers on the domain selected by the public key.
Other inputs receive the default output of `extendTable`. -/
@[expose] noncomputable def selectedTable (sub : ∀ pk, select pk ⊆ T) (raw : T → HashOutput)
    (pk : PublicKey) : Bytes → HashOutput :=
  extend (select pk) fun x => raw ⟨x.val, sub pk x.property⟩

private theorem selected_full (sub : ∀ pk, select pk ⊆ T)
    (covers : ∀ pk, canonicalDomain ⊆ select pk)
    (setup : Setup) (raw : T → HashOutput) :
    selectedTable T select sub (fun x => full setup (extend T raw) x.val) setup.pk =
      full setup (selectedTable T select sub raw setup.pk) := by
  unfold selectedTable
  rw [← extendTable_full (select setup.pk) setup _
    (fun node => covers setup.pk (canonicalInput_mem_canonicalDomain _ _ node))]
  congr 1
  funext x
  unfold full
  simp [OracleComp.extendTable, x.property, sub setup.pk x.property]

private theorem product_mass {α β : Type} [SampleableType α] [SampleableType β]
    (f : α × β → ℝ≥0∞) :
    expectMass ($ᵗ (α × β)) f =
      expectMass ($ᵗ α) fun a => expectMass ($ᵗ β) fun b => f (a, b) := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  unfold expectMass
  simp_rw [tsum_prEvent_bind_mul, tsum_prEvent_pure_mul]

/-- A caller may inspect both keys and the entire selected table. Key generation uses the
same uniform answers as the caller, even when the public key selects the table domain. -/
theorem keygen_selected_mass (sub : ∀ pk, select pk ⊆ T)
    (covers : ∀ pk, canonicalDomain ⊆ select pk)
    (observe : Keys → (Bytes → HashOutput) → ℝ≥0∞) :
    (expectMass ($ᵗ (T → HashOutput)) fun raw =>
      expectMass (simulateQ (wireReads (extend T raw)) FIPS205.scheme.keygen) fun keys =>
        observe keys (selectedTable T select sub raw (publicDigests keys.2))) =
    expectMass ($ᵗ Draw) fun z =>
      let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
      expectMass ($ᵗ (select setup.pk → HashOutput)) fun raw =>
        observe (canonicalKeys setup) (full setup (extend (select setup.pk) raw)) := by
  let next := fun z : (T → HashOutput) × Keys =>
    observe z.2 (selectedTable T select sub z.1 (publicDigests z.2.2))
  have law := (canonicalTable_keygen_eq_stock T
    ((covers ⟨0, 0⟩).trans (sub _))).map next
  let : MeasurableSpace ℝ≥0∞ := ⊤
  have eq := congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ y, y ∂μ) law.evalDist_eq
  simp only [lintegral_evalDist_eq_tsum] at eq
  simp_rw [tsum_prEvent_map_mul, tsum_prEvent_bind_mul, tsum_prEvent_pure_mul] at eq
  refine eq.symm.trans ?_
  rw [product_mass]
  change expectMass ($ᵗ (Digest × Digest)) _ = _
  apply congrArg (expectMass _)
  funext seeds
  change expectMass ($ᵗ ((T → HashOutput) × (Cells × Padding))) _ = _
  rw [product_mass, expectMass_swap]
  apply congrArg (expectMass _)
  funext cells
  let setup : Setup := ⟨seeds.1, seeds.2, cells⟩
  simp only [next, canonicalKeys, publicDigests_pkMap, selected_full T select sub covers]
  exact uniform_restrict (sub setup.pk) (fun raw =>
    observe (canonicalKeys setup) (full setup (extend (select setup.pk) raw)))

/-- Drawing the PRF key at initialization or immediately before sampling the raw
table gives the same canonical forgery mass. -/
theorem canonicalForgery_eq_single_draw {A : QReg} {B : ℕ} (p : PublicKey → Program B A)
    (initial : SubState A) :
    canonicalForgery p initial =
      expectMass ($ᵗ Draw) fun z =>
        let setup : Setup := ⟨z.1.1, z.1.2, z.2⟩
        let S := domain setup.pk (p setup.pk)
        expectMass ($ᵗ (S → HashOutput)) fun raw =>
          stockRun setup (extend S raw) (p setup.pk) []
            (initial.prod (SubState.basis ())).matrix := by
  unfold canonicalForgery rawStock
  rw [product_mass, product_mass (α := Digest), product_mass (α := Digest × Digest),
    product_mass (α := Digest)]
  rw [expectMass_swap ($ᵗ Digest) ($ᵗ Digest)]
  conv_rhs => rw [expectMass_swap ($ᵗ Digest) ($ᵗ Digest)]
  apply congrArg (expectMass _)
  funext seed
  rw [expectMass_swap ($ᵗ Digest) ($ᵗ (Cells × Padding))]
  conv_rhs => rw [expectMass_swap ($ᵗ Digest) ($ᵗ (Cells × Padding))]
  apply congrArg (expectMass _)
  funext cells
  exact tsum_prEvent_mul_of_const_on_support _ (fun _ _ => rfl)

end SLHDSA.SHAKE128s.CanonicalOverlay.Wire
