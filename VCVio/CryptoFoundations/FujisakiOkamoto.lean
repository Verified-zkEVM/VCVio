/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import VCVio.CryptoFoundations.FujisakiOkamoto.Composed
public import VCVio.CryptoFoundations.FujisakiOkamoto.Defs
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransform
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformBound
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformHop
public import VCVio.CryptoFoundations.FujisakiOkamoto.TTransformReduction
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform
public import VCVio.CryptoFoundations.FujisakiOkamoto.UTransform.Security

/-!
# Fujisaki-Okamoto Transform

Aggregator import for the Fujisaki-Okamoto transform. It covers the shared explicit-coins PKE
definitions, the derandomizing T transform and its OW-PCVA bound, and the U-transform family with
the IND-CCA bound of its implicit-rejection variant. It also covers their composition into the
full two-random-oracle FO transform.
-/

@[expose] public section
