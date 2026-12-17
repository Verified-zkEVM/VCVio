/-
Copyright (c) 2026 Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

module

public import HashSig.SLHDSA.SHAKE128s.Quantum.Parallel.SerialAdvantage
public import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.QuantumStrongUnforgeabilityParallel

/-!
# Serial adversaries in the public parallel game

The equality must hold before imposing any caps. The parallel bound must
then apply with exactly the source budgets, including at zero direct work.
Charging a private coin or an extra verification round would break this test.
-/

public section
open Quantum SLHDSA.SHAKE128s
open CanonicalOverlay CanonicalOverlay.Wire RandomizerGate
open scoped ENNReal

variable {B : ℕ} {E : QReg} (a : QuantumGame.Adversary B E (SLHDSA.PublicKeyCore FIPS205.core))

example : QuantumGame.advantage a = publicForgery (serialProgram a) a.initial
    (closeRandomizerDomain (jointDomain (serialProgram a))) :=
  advantage_eq_publicForgery a

example {q s : ℕ} (h : ∀ pk, (a.main pk).Within q s) (cap : s ≤ 2 ^ 64)
    {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (m : ℕ) (hm : m + q ≤ 5183219916972321704) :
    QuantumGame.advantage a ≤ forgeryBound q q s (adaptivePrice κ m q q) := by
  rw [advantage_eq_publicForgery]
  have budget := serialProgram_caps a h
  have bound := slhDsa_qrom_sufCma_parallel_le (serialProgram a) a.initial
    (fun pk => (budget pk).1) (fun pk => (budget pk).2.1)
    (fun pk => (budget pk).2.2.1) (fun pk => (budget pk).2.2.2) cap hκ m hm
  simpa only [one_mul, min_self] using bound

example {s : ℕ} (h : ∀ pk, (a.main pk).Within 0 s) (pk : PublicKey) :
    (serialProgram a pk).IsQueryChargeBound (widthExcess 0) 0 :=
  (serialProgram_caps a h pk).2.2.1
