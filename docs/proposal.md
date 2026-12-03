# SAV: Proof-Carrying Pricing Curves for Uniswap v4

## Abstract

Automated market makers (AMMs) typically expose a fixed invariant, while a
custom Uniswap v4 hook can implement a different pricing rule with no generic
mechanism for checking that rule's mathematical properties. SAV studies a
proof-carrying alternative: a curve provider supplies a bounded-domain,
piecewise polynomial in Bernstein form, and the hook checks a compact
certificate before enabling swaps. The certificate is intended to establish
strictly decreasing marginal reserves, optional convexity, and explicit bounds
on the magnitude of the derivative.

The central result is a Margin Theorem connecting an ideal real curve to the
fixed-point curve actually evaluated by the hook. If the ideal curve has slope
magnitude in `[m, M]`, and the directed-rounded evaluator overestimates the
ideal curve by an amount in `[0, E]`, then accepted inverse quotes have
quantifiable input and output residuals. Independently, the integer evaluator
is monotone whenever its controls are ordered. That monotonicity supports a
reserve-slack invariant: under the four checked swap rules and retained input
fees, reserve slack does not decrease over any accepted finite swap sequence.

The repository contains Lean proofs of the exact evaluator and abstract
transition properties, Solidity and Foundry implementations, differential
tests, and constant-product and StableSwap-like examples. The current formal
result proves the mathematical implications of a per-piece checker
specification; it does not yet verify the Solidity implementation, the EVM
arithmetic/assembly, or the end-to-end hook-to-transition refinement. Those
boundaries are made explicit below rather than treated as completed proofs.

## Research question and goals

**Question.** Can a bounded, developer-supplied two-asset pricing curve be
represented by an on-chain-checkable certificate that is expressive enough to
approximate useful AMMs, while supporting quantitative quote guarantees and a
machine-checked reserve-safety argument for the integer implementation?

The project has four goals:

1. Define a finite certificate for polynomial and piecewise-polynomial curves
   whose acceptance checks are exact integer comparisons.
2. Relate those comparisons to real derivative and curvature properties using
   the Bernstein basis.
3. Bound the fixed-point evaluator's error and prove monotonicity of the
   computed curve, then use that property to prove reserve slack is
   nondecreasing for accepted swaps.
4. Evaluate approximation quality, checker/evaluator gas, and swap behavior
   on representative curve families and multi-piece domains.

## Model and certificate

Let a piece have integer domain `[a,b]`, width `W=b-a`, degree `n`, and integer
Bernstein controls `c_0,...,c_n`. Its normalized real polynomial is

`g(x) = sum_i c_i * C(n,i) * t^i * (1-t)^(n-i)`,

where `t=(x-a)/W`. For a decreasing reserve curve, all adjacent drops
`d_i=c_i-c_(i+1)` are strictly positive. Its derivative controls are
`-n*d_i/W`; therefore exact cross-products can check lower and upper slope
magnitudes without floating-point division. Optional convexity is checked by
requiring successive positive drops to be nonincreasing. Piece boundaries
must be contiguous and adjacent endpoint controls must agree.

The on-chain certificate also fixes parameter precision `p` and guard
precision `k`. Widths are powers of two and `p` is at least the width's
logarithm, so the grid parameter is represented exactly. The evaluator uses
integer de Casteljau recurrence with upward-rounded blends and a final
upward-rounded guard-bit division.

### Margin Theorem

Write `g_hat` for the deployed integer evaluator and `e(x)=g_hat(x)-g(x)`.
For certified grid points, the evaluator bound is `0 <= e(x) <= E_k`, where

`E_k = n(1 - 2^-p)2^-k + 1 - 2^-k`

when the parameter is exact. If parameter quantization is present, the bound
also includes the corresponding `M * epsilon_t` term. Let `m>0` and `M` be
lower and upper bounds on the magnitude of the ideal derivative.

The principal consequences are:

- **Monotonicity and scale:** `g_hat` is nonincreasing. For grid points
  `x<x'`, the ideal slope and evaluator error give
  `m(x'-x)-E_k <= g_hat(x)-g_hat(x') <= M(x'-x)+E_k`.
  Strict decrease is guaranteed once `x'-x > E_k/m`.
- **Quote fidelity:** an unclamped exact-in quote differs from the ideal
  curve quote by at most `E_k`.
- **Reserve safety:** for slack `sigma=y-g_hat(x)`, every accepted transition
  in the four-mode model preserves or increases `sigma`. Thus nonnegative
  initial slack remains nonnegative, and an accepted cycle returning to its
  initial `x` cannot reduce `y`.
- **Inverse quote fidelity:** for maximal/minimal feasible integer inverse
  quotes, the input error is bounded on the scale `E_k/m`, with a one-unit
  asymmetry from integer maximality/minimality; the output residual is bounded
  using `E_k+M`. The exact statements and fee-adjusted forms are recorded in
  the theorem section of the root README.

For retained proportional input fees, let `net(q)` be gross input less the
floor-rounded fee. Since `net(q) <= q`, the same slack proof applies when the
curve quote uses net input and reserves receive gross input. Fee-adjusted
quote bounds shift by the actual integer fee amount, not an idealized
percentage.

## Architecture and assurance

The off-chain generator fits or accepts polynomial pieces, converts the
representation to integer controls, and reports exact shape and join checks
alongside approximation measurements. At construction, the hook validates the
certificate, evaluator precision, fee rate, hook permissions, and positive
terminal controls. Reserves are seeded only after tokens are transferred and
the initial slack check succeeds. Native v4 liquidity modifications are
disabled; swap settlement is handled through the repository's router.

The assurance case is layered:

1. **Real polynomial mathematics:** Lean proves the recursive real
   de Casteljau polynomial equals its explicit Bernstein-basis sum, proves
   first- and second-derivative identities, and derives antitonicity and
   convexity from control conditions.
2. **Integer evaluator:** Lean proves the repeated-layer monotonicity and
   scaled rounding-error bound. The exact ordered-control blend is connected
   to Solidity's signed truncation recurrence at the mathematical integer
   level.
3. **Checker specification:** `lean/SAV/CertificateSoundness.lean` models
   the accepted per-piece shape and slope cross-products and proves that these
   imply ordered evaluator controls, a nonincreasing sampled curve, rational
   derivative-control bounds. `lean/SAV/FeeSoundness.lean` separately models
   the integer fee formulas and proves retained-fee decomposition, `net ≤
   gross`, and exact, least gross-for-net behavior. Fee-aware Lean wrappers
   pass those specified fee results into all four transition theorems.
4. **Swap transitions:** Lean proves slack monotonicity for each of the four
   swap modes and all finite walks, assuming the quote/feasibility checks and
   the mathematical fee specification.
5. **Implementation evidence:** Foundry fuzzing and Python differential
   vectors exercise the Solidity code. These are tests, not proofs of the
   source-to-spec refinement.

The remaining formal gap is the refinement from Solidity's `validPiece`,
`validCurve`, `evaluate`, fee arithmetic, quote searches, reserve writes, and
PoolManager deltas to the corresponding Lean predicates and transition. The
Lean fee model proves properties of the intended quotient formulas; it does
not verify `SAVFee._mulDiv`'s 512-bit assembly or its overflow/revert behavior.
Likewise, `_productGe`, EVM checked arithmetic, piece selection and endpoint
evaluation at joins, and callback settlement have not yet been verified in a
source-level symbolic or machine-checked proof. The Lean models assume these
operations return normally and satisfy their stated integer specifications.

## Evaluation plan and current evidence

Evaluation reports should separate mathematical approximation error from
fixed-point evaluator error and transaction cost.

- **Curve families:** bounded-domain constant-product and two-coin
  StableSwap-like fits; compare single-piece and piecewise certificates.
- **Certificate metrics:** degree, piece count, `m`, `M`, `E_k`,
  `Delta*=E_k/m`, ideal-curve approximation error, and exact acceptance
  conditions.
- **Gas:** checker by piece count; evaluator by degree and guard bits; complete
  hook swaps by direction, exact-in/out mode, and inverse-search strategy.
- **Safety tests:** randomized four-mode sequences, longer walks across joins,
  certificate rejection cases, evaluator differential vectors, and retained
  fee reference checks.

Current repository baselines include degree-12 constant-product and
StableSwap-like certificates, 1,260 evaluator differential vectors, randomized
single- and multi-piece checks, and gas measurements for five hook modes and
benchmark curves. The current test suite also fuzzes 32-step three-piece walks
across a join and 48-step quadratic-curve walks. These are finite test results,
not universal guarantees.

## Scope and limitations

The target is a two-asset reserve curve on a bounded integer grid. Multi-asset
and general nonseparable invariants are out of scope. Bernstein conditions are
sufficient rather than necessary; subdivision can make an otherwise useful
curve certifiable but increases storage, validation, and lookup cost. The
current hook disables native liquidity changes, requires a correctly mined
hook address, and expects settlement through `SAVSwapRouter` or an equivalent
router. The work does not claim that every deployed AMM can be certified or
that a certificate removes the need to audit token behavior and settlement.

## References and related work

The focused literature review in [literature-review.md](./literature-review.md)
positions SAV alongside mathematical analyses of AMMs, fee-aware arbitrage
analysis, Bernstein polynomial results, and formal verification of Solidity
and Uniswap accounting. The review is a scoped search, not a systematic
survey, and does not establish a priority or novelty claim.
