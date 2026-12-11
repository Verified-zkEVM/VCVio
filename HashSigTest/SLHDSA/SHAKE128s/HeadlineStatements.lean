/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.WireStrongUnforgeability

/-!
# SHAKE-128s strong unforgeability statements

These checks fix the hypotheses and conclusions of the joint-work and fixed-context wire bounds.
-/

open SignatureAlg
open scoped ENNReal

namespace SLHDSA.SHAKE128s

recall slhDsa_sufCma_le (adv : Game.Adversary FIPS205.Answer (PublicKeyCore FIPS205.core))
    (q : Nat) (life : Game.WithinSigningLimit FIPS205.scheme adv)
    (cap : (Game.securityGame FIPS205.scheme).HasQueryBound () Game.adversaryWork adv q) :
    (Game.securityGame FIPS205.scheme).advantage () adv ≤ jointWorkBound q

recall slhDsa_sufCma_127 : Game.HasSecurityBits FIPS205.scheme Game.adversaryWork 127

recall wireStrongAdvantage_le_jointWorkBound (ctx : SLHDSA.Security.PureContext)
    (adv : StrongUnforgeableAdversary (Bridge.wireAlgorithm ctx)) {qh qs : Nat}
    (hadv : adv.RomQueryBound qh qs) (hqs : qs ≤ signingLimit) :
    strongUnforgeableAdvantage (SLHDSA.Security.shakeRuntime FIPS205.params) adv ≤
      min (SLHDSA.Security.byteBound FIPS205.params qh qs +
        SLHDSA.Security.honestAdrsCount FIPS205.params / 2 ^ 256 *
          SLHDSA.Security.weakSeedFactor FIPS205.params
            (SLHDSA.Security.everySeedBound FIPS205.params qh qs))
        (jointWorkBound
          (qh + qs + GeneralScheme.verifyInternalQueryBound FIPS205.params.params))

recall wireStrongAdvantage_le_workBound (ctx : SLHDSA.Security.PureContext)
    (adv : StrongUnforgeableAdversary (Bridge.wireAlgorithm ctx)) {qh qs : Nat}
    (hadv : adv.RomQueryBound qh qs) (hqs : qs ≤ signingLimit) :
    strongUnforgeableAdvantage (SLHDSA.Security.shakeRuntime FIPS205.params) adv ≤
      ((qh + qs + 3929 : Nat) : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞)

end SLHDSA.SHAKE128s
