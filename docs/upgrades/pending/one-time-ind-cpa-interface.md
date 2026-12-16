# One-time IND-CPA adversary interface

The reified one-time IND-CPA adversary interface moved from `Examples.ElGamal.ReductionCost` to
`VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTimeInterface`, from namespace `elGamalAsymmEnc`
to `AsymmEncAlg`. These declarations keep their short names:

- `OneTimeINDCPAOp`
- `oneTimeINDCPASpec`
- `OneTimeINDCPACapability`, `OneTimeINDCPACapability.profileCost` and
  `instDecidableEqOneTimeINDCPACapability`
- `oneTimeINDCPAImpl` and `oneTimeINDCPAImpl_apply`

For example, use `AsymmEncAlg.oneTimeINDCPASpec` for `elGamalAsymmEnc.oneTimeINDCPASpec`.

`AsymmEncAlg.oneTimeINDCPAImpl` takes a one-time adversary for any scheme
`encAlg : AsymmEncAlg m M PK SK C` and answers queries in the same monad `m`.
Drop the `gen` argument by replacing `elGamalAsymmEnc.oneTimeINDCPAImpl (gen := gen) adv`
with `AsymmEncAlg.oneTimeINDCPAImpl adv`.
To keep the short names, add
`open AsymmEncAlg (OneTimeINDCPACapability oneTimeINDCPASpec oneTimeINDCPAImpl)`.

`AsymmEncAlg.OneTimeINDCPACapability.profileCost` accepts an intrinsic cost type `ω : Type*`
with just `[Zero ω]`.

The ElGamal reduction profiles stay in `Examples.ElGamal.ReductionCost` under their old names,
such as `elGamalAsymmEnc.OneTimeINDCPACapability.reductionTransform`.
