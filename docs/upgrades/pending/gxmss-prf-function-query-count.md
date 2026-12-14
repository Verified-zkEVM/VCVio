# GXMSS PRF function-query count

`GXMSS.Interval.PRFDerived.Unforgeability.functionQueryCount I v qs K` is
`keyMaterialQueryCount I v + min qs I.length * K` instead of `keyMaterialQueryCount I v + qs * K`,
and `functionQueryCount_full` states `1 + 2 ^ h * v + min qs (2 ^ h) * K`.
`GXMSS.PRFDerived.Unforgeability.functionQueryCount h v qs budget` is
`1 + 2 ^ h * v + min qs (2 ^ h) * budget` instead of `1 + 2 ^ h * v + qs * budget`.
`prfReduction_functionQuery_bound` and `randgenPRFReduction_functionQuery_bound` keep their names
and hypotheses and conclude the smaller count.

To keep the former count, weaken the bound with `min_le_left`. Replace
`prfReduction_functionQuery_bound hash enc projection qs budget I adv hbound` at the count
`keyMaterialQueryCount I v + qs * budget` with

```lean
(prfReduction_functionQuery_bound hash enc projection qs budget I adv hbound).mono
  (Nat.add_le_add_left (Nat.mul_le_mul_right budget (min_le_left qs I.length)) _)
```
