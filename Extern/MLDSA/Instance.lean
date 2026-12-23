/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module
public import Extern.MLDSA.Sampling
public import LatticeCrypto.MLDSA.Concrete.Instance

/-!
# Native ML-DSA Instance

The concrete `Primitives` and `Encoding` bundles of `LatticeCrypto/MLDSA/Concrete/Instance.lean`
at the native SHAKE backend, for a general parameter set and for ML-DSA-44, ML-DSA-65 and
ML-DSA-87.
-/

public section


namespace MLDSA.Concrete

open MLDSA

/-- Concrete ML-DSA primitives over the native SHAKE backend. -/
@[expose]
def concretePrimitives (p : Params) : Primitives p :=
  nativeShake.primitives p

/-- Concrete ML-DSA byte encoding bundle for a parameter set, over the native primitives. -/
@[expose]
def concreteEncoding (p : Params) : Encoding p (concretePrimitives p) :=
  nativeShake.encoding p

/-- Concrete primitives specialized to ML-DSA-44. -/
@[expose]
def mldsa44Primitives : Primitives mldsa44 :=
  concretePrimitives mldsa44

/-- Concrete primitives specialized to ML-DSA-65. -/
@[expose]
def mldsa65Primitives : Primitives mldsa65 :=
  concretePrimitives mldsa65

/-- Concrete primitives specialized to ML-DSA-87. -/
@[expose]
def mldsa87Primitives : Primitives mldsa87 :=
  concretePrimitives mldsa87

/-- Concrete encoding bundle specialized to ML-DSA-44. -/
@[expose]
def mldsa44Encoding : Encoding mldsa44 mldsa44Primitives :=
  concreteEncoding mldsa44

/-- Concrete encoding bundle specialized to ML-DSA-65. -/
@[expose]
def mldsa65Encoding : Encoding mldsa65 mldsa65Primitives :=
  concreteEncoding mldsa65

/-- Concrete encoding bundle specialized to ML-DSA-87. -/
@[expose]
def mldsa87Encoding : Encoding mldsa87 mldsa87Primitives :=
  concreteEncoding mldsa87

end MLDSA.Concrete
