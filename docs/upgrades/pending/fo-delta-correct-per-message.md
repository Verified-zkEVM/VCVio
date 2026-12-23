# Fujisaki-Okamoto correctness notions

`AsymmEncAlg.ExplicitCoins.deltaCorrect` is now the `δ`-correctness of HHK17, §2.1: the expectation
over the key pair of the largest failure probability over plaintexts. The previous statement, a
bound on the failure probability of each fixed plaintext, is
`AsymmEncAlg.ExplicitCoins.deltaCorrectPerMessage`, and `deltaCorrect.perMessage` derives it
from `deltaCorrect`.

These theorems now take `hδ : pke.deltaCorrectPerMessage δ`:

- `OW_CPA_Advantage_le_PcoAdvantage_add`, `OW_CPA_PcoAdvantage_le_Advantage_add` and
  `absDiff_OW_CPA_Advantage_le`
- `OW_PCVA_DecryptionError_toAsymmEncAlg_le`,
  `OW_PCVA_Advantage_toAsymmEncAlg_le_PcoAdvantage_add`,
  `OW_PCVA_PcoAdvantage_toAsymmEncAlg_le_Advantage_add` and
  `absDiff_OW_PCVA_Advantage_toAsymmEncAlg_le`

A proof of the per-plaintext bound now proves `deltaCorrectPerMessage`; rename the hypothesis
type. From a proof `h : pke.deltaCorrect δ`, pass `h.perMessage`:

```lean
-- before
pke.absDiff_OW_CPA_Advantage_le h adversary
-- after
pke.absDiff_OW_CPA_Advantage_le h.perMessage adversary
```

`AsymmEncAlg.ExplicitCoins.gammaSpread` now ranges over the key pairs in the support of key
generation instead of every public key, as in HHK17, §2.1. A proof `h` for every public key gives
`fun ks _ => h ks.1`.
