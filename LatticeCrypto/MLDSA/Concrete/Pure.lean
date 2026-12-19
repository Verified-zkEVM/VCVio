/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module
public import LatticeCrypto.MLDSA.Concrete.Sampling
public import VCVio.Algorithms.Keccak

/-!
# SHAKE backend defined in Lean for ML-DSA

`MLDSA.Concrete.pureShake` is the `Shake` backend of `VCVio.Algorithms.Keccak`. Every function of
the concrete ML-DSA algorithms at this backend has a Lean definition, so they can be evaluated and
reasoned about without a native binding.
-/

public section

namespace MLDSA.Concrete

/-- The SHAKE backend of `VCVio.Algorithms.Keccak`. -/
@[expose]
def pureShake : Shake where
  shake128 := VCVio.Algorithms.Keccak.shake128
  shake256 := VCVio.Algorithms.Keccak.shake256

end MLDSA.Concrete
