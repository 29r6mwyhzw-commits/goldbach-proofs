# Engine coverage, and why the `K > 1/2` band resists

This note records what the verified engines actually cover, and the five routes that have been
ruled out for the half-level (`1/2 < K <= 3/4`) packet band. It is an audit, not a proof: the
frozen targets it touches remain open.

Line references are to upstream commit `706179a4b1801f2d54a3fb915eeae3d0cdd041ea`. Write

- `T0 = lean/Conjectures/Cuts/Task0b1b6b5438d48e6ec02b6121.lean` (namespace `LongLag0b`)
- `TS = lean/Conjectures/Cuts/Taskd324cc3273afb62d2e8801a3.lean` (namespace `ShortLagC`)
- `FA = lean/Conjectures/Goldbach/FrontierSqrtModulusArcBand.lean`

and, for the three quantities used below,

```
Q n    = (Nat.log 2 (n+2))^2                                   T0:23
L n    = max 1 (Nat.log 2 n / 2)                               T0:34
K n t  = (sum_{j < L n} cos (2*pi*2^(j+1)*t)) / (L n)          T0:40
B n    = {t | t not in arcs n and 1/2 < K n t}                 T0:42
F n t  = ‖spec n (high n) t‖^2                                 T0:48
R n    = Nat.sqrt (Nat.sqrt n)  ~  n^(1/4)                     T0:51
```

## 1. Coverage: three engines, three disjoint ranges

| Input | What it actually bounds | Range | Source |
|---|---|---|---|
| `LongLag0b.engine` | signed lag-error window, in absolute value | `n/2 <= H1 <= H2 <= n` | `T0:8466` |
| `ShortLagC.variance` | squared correlation errors against a truncated Ramanujan model | `1 <= h <= n.sqrt.sqrt = n^(1/4)` | `TS:3435` |
| `SqrtBandGRH.per_denominator_energy_l2` | nonnegative L² error summed over **all** numerators `a : ZMod q` | denominator side, `q <= n`, radius `H/(q n)` | `FA:2411` |

The middle range `(n^(1/4), n/2)` is covered by none of them. That is a statement about these
three engines, not a claim that no engine can exist.

Two further cautions, both learned the hard way:

- `FA:3994` and the frozen theorem `FA:4021` are a **one-sided** bound on the real part of a
  Goldbach-type complex integral. They are not a masked positive L² bound, and the
  `sqrt(n)/log^4(n)` cutoff belongs to the denominator side, not to a lag range.
- `TS:3435` is an **L²** statement. Converting it to L¹ by Cauchy–Schwarz costs a square root of
  the number of lags and does not close anything here.

## 2. The `gl_key` ceiling: why threshold transplant fails

`main` (`T0:2794`) proves `∫_{mask34 n} F <= n/1152`, where `mask34 n = B n ∩ {3/4 < K n t}`
(`T0:45`). The half-level target replaces `mask34` by `B` at twice the budget, so the natural
attempt is to rerun `main` with `1/2` in place of `3/4`. That fails arithmetically.

`main` closes its GRH-error term by multiplying a cell count by a per-cell bound:

- `hit34_card` (`T0:861`): `card (hit m (3/4 * m)) <= C * (7/5)^m`
- `interval_l2` (`T0:1285`): per cell `∫ ‖spec n w - mdl n q a‖^2 <= C * (R n + 1)^3 * log^4 n`

The product `(7/5)^(L n) * (R n)^3` would exceed `n`. It is saved by `gl_key` (`T0:1046`):

```lean
theorem gl_key (n : ℕ) (hn : 4 ≤ n) :
    (7/5 : ℝ) ^ (L n) <= ((R n : ℝ) + 1) * (99/100 : ℝ) ^ (L n)
```

because `7/5 = (140/99) * (99/100)` and `(140/99)^4 = 3.999184 <= 4`, which gives
`(140/99)^(L n) < R n + 1` and turns `(R n)^3` into `(R n + 1)^4 <= 16 n`, while
`(99/100)^(L n)` absorbs `log^4 n`.

So the whole construction requires `(2B)^4 <= 4`, that is `2B <= sqrt 2`, where `B` is the tail
base of the exponential-moment certificate (`tl_moment` `T0:608`, tilt `T0:364`,
rate `T0:370`). With `B(theta) = rate * exp (-tilt * theta)`:

| theta | B | 2B | vs sqrt 2 | exponent of the error term |
|---|---|---|---|---|
| 3/4 (current) | 0.69958 | 1.39916 | under by 0.35% | 0.9923 |
| 1/2 (half level) | 0.87610 | 1.75220 | **over by 23.9%** | 1.1546 |

Reusing the fixed `0.99` gain needs `theta >= 0.7492779...`; allowing any gain below 1 the cutoff
is `theta > 0.7381108...`. **The half-level threshold is outside this mechanism** — but that is a
limitation of this proof architecture, not an impossibility theorem for every half-level target.

## 3. Four more routes, ruled out

**3a. Per-cell `R^2` via small denominators.** Taking the covering radius down to the cell width
`2^(-L) ~ R^(-2)` would make each cell cost `q_k * R^2 * log^4 n`, and the account would close if
`sum_{k in hit} q_k = o (R^2)`. This is false: for `n = 2^(4m)`, `R = 2^m`, `L = 2m`, at least
`R/4` cells in `k in [4R, 5R)` are hit (the identity `P_{2m}(u/R) = P_m(u/R) + P_m(u)` plus the
lacunary CLT), and each of their centres must satisfy `q_k >= R/10`. Hence
`sum q_k >= R^2/40 = sqrt n / 40`, which is `Omega (sqrt n)`.

**3b. Pure exponential moments.** For the actual dyadic packet, every fixed-parameter exponential
rate obeys `rho(lambda) * exp (-lambda/2) > 0.763 > 1/sqrt 2 > 0.7` for `lambda >= 0`, so the
`0.7` base cannot be reached by strengthening the moment certificate alone. The relevant
framework is Aistleitner et al., *Large Deviation Principles for Lacunary Sums*,
Theorem B / Proposition 3.4, arXiv:2012.05281.

**3c. Uniform full-arc `R^2`.** For `q = 1` alone, the `1/n`-scale neighbourhoods of `1/d` with
prime `d in [R, 2R]` already contribute at least `c R^3 / log R`. This refutes a bound on a wide
arc, not a bound on a single cell of length `R^(-2)`.

**3d. Absolute values in the lag domain.** With the actual mask `D n = B n \ mask34 n` and the
actual prime correlation `C n h = sum k high_n k * high_n (k+h)`,
`sum_{n^(1/4) < h < n/2} |V_{D n} h| * C n h >= c n`. The set `D n` has `O (n^(2/5))` jump
points, so `|V_D h| << n^(2/5)/|h|`; a Fejer/Bernstein argument at `x_0 = 1/255` gives an
unconditional lower bound on the L¹ mass. So the lag-domain route cannot be closed by taking
absolute values everywhere; any proof must use cancellation in the signed sum.

## 4. The one factor that separates the current bound from the target

`cb_hit` (`T0:7318`) gives at most `exp 7 * (16/9)^L` hit cells at the half level, and `2^L` is
comparable to `sqrt n`, so that count is `O (n^0.415)`. Paying the current per-cell
`R^3 log^4 n` gives `O (n^1.165 log^4 n)`. A **single-cell** bound of `R^2 log^A n` instead gives
`O (n^0.915 log^A n) = o (n)`.

So the gap between what is available and what the frozen budget needs is exactly **one factor of
`R = n^(1/4)`**, in the per-cell GRH energy bound on a cell of length `2^(-L) = R^(-2)`.
This is not the same question as bounding a full arc of radius `1/(qR)` (see 3c).

## 5. The decomposition that should be used instead

Mixing full-circle and minor-arc integrals is a mistake worth recording. The correct bookkeeping
is: let `M_n` be the major-arc integral `∫_{arcs n} 2 K F`, and split the minor arcs at the two
thresholds,

```
H = arcs^c ∩ {K > 3/4},   D = arcs^c ∩ {1/2 < K <= 3/4},   N = arcs^c ∩ {K <= 1/2}
T_n = ∫_0^1 2 K F = M_n + R_n + W_n + J_n        (exact)
```

with `R_n, W_n, J_n` the integrals over `H, D, N`. Then `main` gives `0 <= R_n <= 2 b_n` with
`b_n = n/1152`; on `D` one has `1 < 2K <= 3/2`, hence `U_n <= W_n <= (3/2) U_n` for
`U_n = ∫_D F`; and with `Delta_n = T_n - M_n - J_n = R_n + W_n >= 0`,

```
max (0, (2/3)(Delta_n - 2 b_n)) <= U_n <= Delta_n
```

The sufficient condition `Delta_n <= b_n` closes the band half-budget `U_n <= b_n`.
For the original frozen budget `integral_B F <= 2 b_n`, `Delta_n <= 2 b_n` is sufficient;
`Delta_n > (7/2) b_n` for arbitrarily large even `n` refutes that original budget as well.
Indeed, writing `E_H = integral_H F <= b_n` and `E_B = integral_B F`, one has
`E_B <= Delta_n <= (3/2) E_B + (1/2) E_H`. The major-arc side is quantified:
`M_n = 4 C_2 n + o(n)` with `4 C_2 = 2.640647263...`, `C_2 = prod_{p>2}(1 - 1/(p-1)^2)`.
What is still missing is joint control of the growing dyadic family
`T_n - 4 C_2 n` together with `J_n`.

## 6. Reachability outside this band

The whole project reduces to `FullGoldbachFromMinor` (verified, 71 lines): a finite check, a major
arc lower bound, and a minor arc lower bound. `FrontierType2MatrixBridge` is a verified
implication from ten Type-II cells; the column `B*B4` (cells (1,4), (2,4), (3,4), (4,4)) is
proved, six cells remain. Every proved cell has one factor above `Q n = n^(1/3)`, which is what
lets a large sieve enter; the three cells whose two factors both stay below `n^(1/3)` — (1,1),
(1,2), (2,2) — are exactly the ones with no or partial supply.

## 7. Provenance

The line references above were checked against the upstream tree listed at the top. The
counterexample in 3a, the obstruction in 3b, the example in 3c and the lower bound in 3d were
derived during a separate audit; they are written arguments, not Lean-formalised theorems. The
kernel identity `∫_0^1 ‖spec n f t‖^2 * cos (2*pi*h*t) dt = A n h f` for `h >= 1` does follow
formally from `lag_identity` (`T0:3339`) by taking `z = 1/(4h)`, and compiled under Lean 4.36.0
with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
