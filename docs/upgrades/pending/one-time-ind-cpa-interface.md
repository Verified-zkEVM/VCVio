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

`AsymmEncAlg.oneTimeINDCPAImpl` takes a one-time adversary of any
`encAlg : AsymmEncAlg ProbComp M PK SK C` and has no `gen` argument. Replace
`elGamalAsymmEnc.oneTimeINDCPAImpl (gen := gen) adv` with `AsymmEncAlg.oneTimeINDCPAImpl adv`.
In a file that uses the short names, add
`open AsymmEncAlg (OneTimeINDCPACapability oneTimeINDCPASpec oneTimeINDCPAImpl)` to keep the
short names.

The ElGamal reduction profiles stay in `Examples.ElGamal.ReductionCost` under their old names,
such as `elGamalAsymmEnc.OneTimeINDCPACapability.reductionTransform`.
