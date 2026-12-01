# Engine coverage and the half-level packet audit

This is an audit of available inputs, not a proof of the half-level prime-energy target. Source references below use upstream commit `706179a4b1801f2d54a3fb915eeae3d0cdd041ea`. Write `T0 = lean/Conjectures/Cuts/Task0b1b6b5438d48e6ec02b6121.lean`, `TS = lean/Conjectures/Cuts/Taskd324cc3273afb62d2e8801a3.lean`, and `FA = lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean`.

**1. Coverage: distinguish lag ranges, denominator ranges, and signs.**

| Input | Actual scope | Source |
|---|---|---|
| `LongLag0b.engine` | Absolute value of a signed lag-error window; requires `n / 2 ≤ H1`, `H2 ≤ n` | `T0:8466` |
| `ShortLagC.variance` | Squared correlation errors against a specified truncated Ramanujan model, summed over `1 ≤ h ≤ HH n`, where `HH n = n.sqrt.sqrt` | `TS:3435`, definitions `TS:257`, `TS:264` |
| `SqrtBandGRH.per_denominator_energy_l2` | Nonnegative L² error summed over **all** numerators `a : ZMod q`; requires `q ≤ n` and radius conditions `0 < r ≤ 1/24`, `(n+1)r ≥ 1`, with `r=H/(qn)` | `FA:2411` |
| Sqrt-modulus arc-band conclusion | One-sided bound for the real part of a Goldbach-type complex integral, not an arbitrary masked positive L² bound | `FA:3994`, final declaration `FA:4021` |

The last two rows are different results. In particular, the `sqrt(n)/log^4(n)` cutoff and one-sided conclusion must not be attributed to `per_denominator_energy_l2`. These inputs do not, by themselves, supply the full half-level energy estimate. This audit does **not** establish that a particular intermediate lag interval is empty of all possible engines.

**2. What the `gl_key` calculation does and does not exclude.**

`gl_key` (`T0:1046`) absorbs `(7/5)^L` into `(R+1)(99/100)^L`. With the fixed certificate `tl_par=0.9`, `tl_rate=1.374` (`T0:364`, `T0:370`), let `B(theta)=1.374 exp(-0.9 theta)`. Reusing the fixed `0.99` gain requires

`2 B(theta) ≤ 0.99 sqrt(2)`, i.e. `theta ≥ 0.7492779110...`.

If an arbitrary gain strictly below 1 is allowed, the limiting cutoff is instead `theta > 0.7381108712...`. Thus **the 1/2 threshold is outside this mechanism**, but it would be incorrect to claim that every threshold below 3/4 is excluded. These are limitations of this proof architecture, not impossibility theorems for all half-level targets.

**3. The local energy gap, and a useful numerator-grouping improvement.**

`cb_hit` (`T0:7318`) gives at most `exp(7) (16/9)^L` hit cells at the slightly larger level `L/2−1`. Since `2^L` is comparable to `sqrt(n)`, this is `O(n^0.4150375...)`. Paying the current `interval_l2` (`T0:1285`) bound `R^3 log^4(n)` independently on each cell produces `O(n^1.1650375... log^4(n))`. A **single-cell** bound `R^2 log^A(n)` instead gives `O(n^0.9150375... log^A(n))=o(n)`.

The cell length is `2^(−L) ≍ R^(−2)`. This is not the same question as bounding a full arc of radius `1/(qR)`.

There is also a weaker average target worth retaining: `il_core` (`T0:1182`) discards all but one numerator using `Finset.single_le_sum`. Before discarding, sum all the disjoint selected pieces assigned to each `(q,a)`, then sum the numerators for a fixed q. Using `H=4(R+1)^3` as in `interval_l2`, and only then summing `q≤R`, gives `O(R(R+1)^3 log^4(n))=O(n log^4(n))`. This improves the naive full-rational-cover bill `O(n^(5/4) log^4(n))`, but does not yet give `o(n)`. Counting selected numerators does not justify multiplying their energy by their proportion without a new argument.

**4. Two checked auxiliary results.**

The companion module is prepared as `Conjectures.Goldbach.PacketHalfLevelAudit`:

- `audit_half_area` (`lean/Conjectures/Goldbach/PacketHalfLevelAudit.lean:24`): the area of the full half-level mask B is at most `exp(−L/8)`; this reuses the existing area theorem.
- `audit_model_large` (same proposed file, line 141): for arbitrary admissible `centres` assignments, models with `q>Q^2` have total energy at most `epsilon*n` on the cells hit at `L/2`, eventually. It uses `cb_hit`, `res_count` (`T0:7894`), and a `1/64` near-cell distance so that the centre threshold loses less than 13, matching `cnt2`.

The original auxiliary file was independently recompiled by the collaborator on Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See the contribution validation record for the namespaced file. The small-denominator part is already handled by `model_le_G` (`T0:1576`) and `G_mass` (`T0:2784`), with the necessary `q≤Q^2` restriction. The model term is therefore not the remaining obstruction in this selected-cell approach.

**5. Routes to avoid.**

- **Pure exponential moments reaching base 0.7:** an analytic change-of-measure argument with independent biased binary digits, `P(bit=0)=17/20`, gives mean cosine `c>0.5268` and entropy `h=0.4227090878...`. Consequently every valid fixed-parameter exponential rate obeys `rho(lambda) exp(−lambda/2) ≥ exp(h−log(2)+lambda(c−1/2)) > 0.763 > 1/sqrt(2)` for `lambda≥0`. Increasing lambda while keeping the old rate is invalid. This concerns pure moments of P, not joint prime-weighted estimates. The relevant literature framework is Aistleitner et al., *Large Deviation Principles for Lacunary Sums*, Theorem B / Proposition 3.4: https://arxiv.org/html/2012.05281v1 .
- **Uniform full-arc `R^2` error:** already for `q=1`, disjoint `1/n`-scale neighborhoods of `1/d`, with prime `d∈[R,2R]`, contribute at least `c R^3/log(R)`. The local approximation error is `O(d log^4(n))` by `le_shell_energy` (`T0:4071`, use radius `1/n`), while each model peak contributes `≫n/d^2`. This analytic obstruction does not refute a bound on a single `R^(−2)` cell, or the original masked target.
- **Changing only the counting threshold in `main`:** the existing count-times-`R^3` budget fails at 1/2. Changing fixed constants cannot fix its positive excess power.

The analytic obstructions are written arguments; they are not claimed as Lean-formalized theorems. The half-level prime-energy target remains unresolved.


## Navigation

See [the auxiliary module](../../../../lean/Conjectures/Goldbach/PacketHalfLevelAudit.lean). Line references above use the pinned audit baseline, not future main revisions.

## Analytic argument behind the exponential-moment obstruction

These calculations are independent of the Lean module. Let the binary digits of X be independent with probabilities p=17/20 for 0 and r=3/20 for 1. Its law is invariant under doubling. If c=E cos(2πX), then conditioning on the first digit gives c=(7/10)E cos(πX).

The moments satisfy M_0=1 and

`M_k = r/(2^k−1) * sum_{j<k} binom(k,j) M_j`.

In particular, M_2=13/200, M_4=2131/100000 and M_6=24692459/2604000000. The alternating cosine series, together with 3.14<π<22/7, implies

`c ≥ (7/10)(1 − (22/7)^2 M_2/2 + (3.14)^4 M_4/24 − (22/7)^6 M_6/720) > 0.5268`.

For a finite absolutely continuous change of measure, bias only the first m binary digits and leave the rest fair. Its relative entropy with respect to Lebesgue measure is m(log 2−h(p)); coupling its tail to the invariant biased law gives E P_m≥mc−4π. Jensen therefore implies

`log integral exp(lambda P_m) ≥ m(lambda c + h(p) − log 2) − 4π lambda`.

Every fixed-parameter exponential upper-bound rate must consequently satisfy the inequality in item 5. The strict comparison exp(h(p)−log 2)>763/1000 can be certified with the positive series `log x = 2 sum_{j≥0} z^(2j+1)/(2j+1)`, z=(x−1)/(x+1), with its geometric remainder bound. This argument is not a claim that the biased binary law has a Lebesgue density: only its finite-digit approximations are used in Jensen.

## Provenance and validation

The auxiliary proof adapts the model-mass argument in `LongLag0b.model_large` (T0:2592), reusing the existing kernel and centre lemmas. Its area bound reuses `GoldbachPacket.maskedArea` from `PacketEnergyFromRationalRegions`. The added part is the half-level assembly using existing `cb_hit` and `res_count`, with the tighter near-cell radius.

The exact namespaced source, with dependency queries appended only to a temporary check file, compiled successfully under Lean 4.36.0 and locked Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both `audit_half_area` and `audit_model_large` depend only on `propext`, `Classical.choice`, and `Quot.sound`. This is local compilation evidence, not a task-desk formal verdict. It proves no frozen open target.
