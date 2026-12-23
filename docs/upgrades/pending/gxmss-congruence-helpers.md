# GXMSS congruence and correctness helpers

The following declarations in the namespaces `GXMSS.HashInstance` and `GXMSS` are removed. To
prove the same statement in a caller:

- `HashInstance.chain_congr` and `HashInstance.ChainHashAgreement`: unfold `HashInstance.chain`
  and use `VCVio.Algorithms.IndexedChain.chain_congr` at `P.chainStep pp e i` and
  `Q.chainStep pp e i`. Split on whether the step is below `2 ^ w - 1`: below it, rewrite both
  steps with `HashInstance.chainStep_of_lt`; from `2 ^ w - 1` on, both steps are the identity
  (`simp [HashInstance.chainStep, h]` with the negated bound `h`).
- `HashInstance.merkleRoot_congr`: unfold `HashInstance.merkleRoot` and use
  `PerfectMerkleTree.root_extension_independent _ _ _ _ h h 0 le_rfl (by simp)`.
- `HashInstance.authPath_congr`: apply `List.ofFn_injective`, rewrite with
  `HashInstance.ofFn_authPath` and use `PerfectMerkleTree.authPath_extension_independent`.
- `HashInstance.recoverRoot_congr`: rewrite with `HashInstance.recoverRoot_eq_climb` and use
  `PerfectMerkleTree.climb_extension_independent`.
- `HashInstance.leafExtension_congr` and `HashInstance.nodeExtension_congr`: the leaf and node
  hypotheses of those lemmas. For leaves below `2 ^ h`, use `simp [HashInstance.leafExtension, ht]`.
  For nodes, `PerfectMerkleTree.subtree_legal` gives the finite address and
  `HashInstance.nodeExtension_fin` the pair hash.
- `HashInstance.merkleRoot_zero` and `HashInstance.recoverRoot_zero`: at height zero, use
  `simp [HashInstance.merkleRoot, HashInstance.leafExtension]`. `P.recoverRoot pp e xs auth` is
  `P.leafHash pp e xs` by `rfl` once `auth` is `Fin.elim0`.
- `GXMSS.sign_failure_probability`: use `IncomparableEncoding.Retry.exhaustionMass_eq_pow` with
  `IncomparableEncoding.Retry.exhaustionMass_eq_probability`, then
  `simp [GXMSS.sign, ProbCompRuntime.probComp_evalDist, Functor.map_map]`.
- `GXMSS.verify_of_mem_support_sign`: `GXMSS.sign` maps `IncomparableEncoding.retry` through
  `GXMSS.signatureOfWord`; for a returned word, use `GXMSS.verify_signatureOfWord` with
  `IncomparableEncoding.Retry.encode_eq_some_of_mem_retry`.
