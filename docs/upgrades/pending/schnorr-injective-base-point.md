# Schnorr security bounds for an injective base-point action

The Schnorr security statements take `hg : Function.Injective (· • g : F → G)` where they took
`Function.Bijective`. The group `G` may be larger than the subgroup that `g` generates.

- `Schnorr.signature_euf_cma` and `Schnorr.signature_euf_cma_sqrt`
- `Schnorr.sigma_simCommitPredictability`
- `Schnorr.unforgeableAdvantage_le_simulatedCma` and `Schnorr.unforgeableAdvantage_le_of_algebraic`

A caller that has a bijection passes its injective half:

```lean
-- before
Schnorr.signature_euf_cma F G g hg M adv qS qH hQ
-- after
Schnorr.signature_euf_cma F G g hg.injective M adv qS qH hQ
```
