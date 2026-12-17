# Curvature for the SHAKE-128s serial game

[Serial/Completion.lean](../../HashSig/SLHDSA/SHAKE128s/Quantum/Serial/Completion.lean)
proves `advantage_le_mean_curve_complete` for every adversary within the
direct and signing budgets. It allows trace-decreasing operations and a
subnormalized initial state. Evaluate the formula on `a.complete`.
For a program whose wire-level local operations are lossless at every public
key, [Serial/Survival.lean](../../HashSig/SLHDSA/SHAKE128s/Quantum/Serial/Survival.lean)
also gives `advantage_le_mean_curve` directly on the original program.

## Completing the local operations

[FinCompletion.lean](../../VCVio/Quantum/Foundations/FinCompletion.lean)
numbers the missing outcome zero and sends every old outcome $i$ to $i+1$.
The unnormalized post-state on each old outcome is identical, including
any correlations with the private workspace. Empty registers and operations
with zero outcomes are included.

The extra outcome immediately submits an empty candidate. This takes no
further direct query or signing request. Verification still runs in the
ordinary game. The proof uses only nonnegativity of this branch's contribution.
`Program.eval_le_complete` gives domination for every nonnegative observation
from any cache, signing log and counter state. `Program.Within.complete`
transfers both caps. `wireProgram_complete_lossless` checks the actual
compiled program, including its classical blocks and coherent reads.

## Reading the inequality

At fixed public seed and padding, average over the random tape and the weighted
eligible cell and key assignments. Keep these weights unnormalized. Write
$M$ for eligible initial mass, $p$ for projected acceptance under the stock
terminal effect, and $B$ for `rowBudget`. Stopped leaves count as accepting.
Set $c=qB$ and $L=1-M+B+p$. Define

$$
h=\min\{c, L+1-(1-\min\{1,\max\{0,c-L\}/2\})^2\}.
$$

The serial advantage is at most the uniform seed and padding average of
$(\sqrt p+\sqrt h)^2$ plus $2^{-128}+2^{-165}$ for bad setups.
For $L\le c\le L+2$, the charge $h$ equals $c-(c-L)^2/4$.
For $c\le L$ it equals $c$. This is an adversary-dependent inequality.

## Why the charges can be combined

* The joint potential pays for the maximum of discarded mass and summed
  squared rank charges on the same execution. The release weight is paid once.
  Averaging this maximum controls each quantity separately. Only the squared
  comparison cost incurs the factor of $q$ from Cauchy–Schwarz.
* Trace accounting gives average survival at least $M-B$. A stop returns
  a leaf. The survival argument uses losslessness of the local instruments.
* [HistoryMeasurement](../../VCVio/Quantum/Comp/HistoryMeasurement.lean)
  compares the two terminal outcomes with one shared squared-distance budget.
  The residual branch of a contractive effect records rejection.
  The resulting `tape_stockEffectChord` needs no local losslessness assumption.
* The stock bridge transfers the bound to the full wire experiment. The
  two bad-setup charges remain outside the square.

## Affine two-outcome certificate

[Serial/Certificate.lean](../../HashSig/SLHDSA/SHAKE128s/Quantum/Serial/Certificate.lean)
proves a second consequence of the joint comparison for any direct query
budget $q$ and signing budget $s \le 2^{64}$. The statement
`slhDsa_qrom_sufCma_serial_min_le` takes the smaller of this bound and
the serial charge estimate. This matters at small $q$, where a fixed
supporting line tuned for half success has a positive intercept.

At fixed seed and padding write $u,p$ for projected rejection and acceptance,
and $v,r$ for stock rejection and acceptance. Both runs start from the same
weighted eligible mass. Thus $v+r\le M\le u+p+B$ even for subnormalized
initial states. The terminal comparison gives

$$
(\sqrt u-\sqrt v)^2+(\sqrt p-\sqrt r)^2\le qB.
$$

[AffineChord.lean](../../VCVio/Quantum/Foundations/AffineChord.lean)
proves the supporting line
$(\sqrt x-\sqrt y)^2\ge (1-1/t)x+(1-t)y$ for $t>0$.
Apply it to $(u,v)$ with $t\ge 1$ and to $(r,p)$ with $w>0$.
Using $v+r\le1$ and eliminating $M$ yields

$$
(t-1/w)r\le (q+1-1/t)B+(w-1/t)p+(t+1/t-2).
$$

Choose $t=99/70$ near $\sqrt 2$ and $w=1342/25$. At $\kappa=2^{-10}$,
the message row coefficient $(w-1/t)6(1+\kappa)\gamma$ lies below
$(6+2^{-60})/2^{128}$. This bounds both types of rows at a common
price. Their masses sum to at most $q$ on each seed and padding.
With $A$ equal to `additiveTerm` at these budgets, the resulting
upper bound `affineRate` before setup charges is

$$
\frac{(q+1)(6+2^{-60}+1/64)q/2^{128}+
(w-1/t)A+(t+1/t-2)}{t-1/w}.
$$

## Finite budgets at the full signing lifetime

[FiniteBudget.lean](../../HashSig/SLHDSA/SHAKE128s/Quantum/Serial/FiniteBudget.lean)
bounds the two terms of the serial charge estimate by rational expressions
for every $q,s\le 2^{64}$ at $\kappa=2^{-10}$. Two details matter.

* With $u=3824/2^{128}$ and final potential $\Psi$, the verifier term is
  at most $u+\Psi+2(63/2^{64})\sqrt\Psi$ because $3824<63^2$.
  The rational evaluation uses $2c\sqrt\Psi\le c^2+\Psi$ and
  $\Psi\le 4q/2^{128}$. This keeps the verifier contribution small even
  when the search probability is low.
* The ideal FORS ledger variance is at most $T_{28}(2)/2^{399}$.
  Since $T_{28}(2)<2^{85}$, its standard deviation is at most $2^{-157}$.
  This reduces the additive term in the affine comparison near half success.

Write $A$ and $C$ for `additiveBudget` and `chargeBudget`. For a threshold $p$,
`slhDsa_qrom_sufCma_serial_lt_of_budget` checks that
$r=p-2^{-128}-2^{-165}-A-C$ is positive and $4AC<r^2$.
These two tests suffice for $(\sqrt A+\sqrt C)^2+2^{-128}+2^{-165}<p$.
The affine certificate instead substitutes $A$ into the two-outcome estimate.
All rows include both setup charges and allow $2^{64}$ signing attempts.

| Direct calls at most | Strict probability bound | Public theorem |
|---:|---:|---|
| $2^{32}$ | $6.02\cdot 10^{-18}$ | `slhDsa_qrom_sufCma_serial_lt_32` |
| $2^{40}$ | $2.846\cdot 10^{-14}$ | `slhDsa_qrom_sufCma_serial_lt_40` |
| $2^{48}$ | $1.453\cdot 10^{-9}$ | `slhDsa_qrom_sufCma_serial_lt_48` |
| 639,366,002,172,023 | $2^{-27}$ | `slhDsa_qrom_sufCma_serial_lt_two_pow_neg_27` |
| 5,708,000,000,000,000,000 | 0.499735 | `slhDsa_qrom_sufCma_serial_affine_lt_at_cap` |
| 5,709,800,000,000,000,000 | 0.499995 | `slhDsa_qrom_sufCma_serial_affine_lt` |
| 5,710,422,276,499,121,504 | $1/2$ | `slhDsa_qrom_sufCma_serial_touchard_lt_half` |

The final row also follows from a total gate budget of at most
`7114992002160504425098829` if each direct call costs at least `1245966` gates.
The next direct call takes the rational affine estimate above one half.
This crossing describes the certificate. The actual optimal probability
remains unknown. The proof covers single-key serial QROM security with a
finite window for direct hash inputs.

## Verification

```sh
lake --wfail build HashSig.SLHDSA.SHAKE128s.Quantum.Serial.Certificate \
  VCVioTest.Quantum.HistoryMeasurement HashSigTest.ModuleAPI.QuantumStrongUnforgeabilitySerial
```

See [parallel structural target search](slh-dsa-parallel-targets.md) for the work-depth bound on the verifier target event.
