# Focused Literature Review

**Scope.** This is a focused, citation-checked review for the SAV proposal, not
a systematic literature review. Bibliographic metadata were checked against
Crossref records on 2026-12-02; the linked publisher, repository, or project
pages are provided for direct follow-up. The sources support the distinctions
below, but they do not justify a claim that SAV is the first work of its kind.

## AMM mathematics and curve design

Angeris, Kao, Chiang, Noyes, and Chitra analyze Uniswap markets as
constant-function market makers and give a convex-optimization framework for
reasoning about their prices and trades [1]. This is relevant background for
SAV's reserve-curve formulation and for comparison to invariant-based AMMs.
SAV differs in its intended interface: the curve is supplied as a polynomial
certificate rather than being fixed to one invariant. This is a difference in
design target, not a claim that the underlying AMM mathematics is new.

Milionis, Moallemi, and Roughgarden study arbitrage profits for AMMs when
trading fees are present [2]. Their focus is economic behavior under fees,
whereas SAV's fee treatment is an implementation-level floor-rounded input
fee retained in reserves, incorporated into quote and slack inequalities.
Their work is a useful reference for making fee assumptions explicit; it does
not replace SAV's integer-rounding argument.

## Bernstein basis and certified curves

Cargo and Shisha study the Bernstein form of a polynomial [3]. The key
certificate intuition used by SAV is the control-polygon structure: adjacent
control differences encode derivative controls, and second differences encode
curvature controls. For a polynomial on a normalized interval, nonnegative
Bernstein coefficients give a sufficient positivity condition; applying that
fact to derivative and second-derivative control polygons yields sufficient
shape checks. These criteria can be conservative, so subdivision is a
natural refinement at the cost of more pieces and validation work.

SAV's contribution is not the Bernstein representation itself. The project
combines finite integer checks on Bernstein controls with an explicit
fixed-point evaluator error analysis, an integer monotonicity result, and a
reserve-transition argument. The real-polynomial identities and the
recursive-to-explicit bridge are machine-checked in the repository's Lean
development.

## Formal verification and implementation assurance

Garfatta, Klai, Gaaloul, and Graiet survey formal-verification approaches for
Solidity smart contracts [4]. This broad methods survey supplies context for
the choice to make the proof boundary explicit: theorem-prover results about
a mathematical model, symbolic execution/property checks on source code, and
differential tests provide different kinds of evidence.

Brulhardt and Wiese's 2024 SSRN preprint formalizes and verifies the tick-based
pro-rata accounting system in Uniswap v3 [5]. It is a protocol-specific
accounting result, not a proof of arbitrary custom pricing curves. It is
therefore relevant prior work for smart-contract assurance in an AMM setting,
while SAV's target is the mathematical shape and reserve-safety behavior of
developer-supplied curves.

Uniswap's v4 Hooks documentation describes callbacks, permission bits encoded
in hook addresses, and CREATE2-based address mining [6]. This is the protocol
integration context for SAV's hook and router. The documentation explains the
hook mechanism; it is not itself a security or correctness proof.

## Positioning and research gap

The sources reviewed cover (a) economic and optimization analyses of AMMs,
(b) fee-aware arbitrage behavior, (c) polynomial basis facts, and (d) formal
verification methods or specific AMM accounting components. Within this
reviewed set, the project-specific question left open is whether an
on-chain-checkable, developer-supplied Bernstein certificate can connect
real-curve shape and fidelity bounds to the monotonicity and slack guarantees
of a rounded, fee-aware custom hook. This is a motivation for SAV, not a
verified claim that no prior publication addresses a similar construction.

The next literature pass should search for proof-carrying code or certificates
for AMM curves, formal verification of custom AMM pricing logic, and
approximation-theoretic certificates used in smart contracts. Search results
should be checked for full text and overlap before making any novelty claim.

## References

1. Guillermo Angeris, Hsien-Tang Kao, Rei Chiang, Charlie Noyes, and Tarun
   Chitra. “An Analysis of Uniswap markets.” *Cryptoeconomic Systems* (2020).
   [DOI: 10.21428/58320208.c9738e64](https://doi.org/10.21428/58320208.c9738e64).
   [Publisher/repository record](https://cryptoeconomicsystems.pubpub.org/pub/angeris-uniswap-analysis).
2. Jason Milionis, Ciamac C. Moallemi, and Tim Roughgarden. “Automated Market
   Making and Arbitrage Profits in the Presence of Fees.” *Financial
   Cryptography and Data Security*, Lecture Notes in Computer Science (2025),
   pp. 159–171.
   [DOI: 10.1007/978-3-031-78676-1_9](https://doi.org/10.1007/978-3-031-78676-1_9).
3. G. T. Cargo and O. Shisha. “Bernstein form of a polynomial.” *Journal of
   Research of the National Bureau of Standards, Section B: Mathematics and
   Mathematical Physics* 70B(1) (1966), p. 79 ff.
   [DOI: 10.6028/jres.070b.005](https://doi.org/10.6028/jres.070b.005).
   [NIST full-text PDF](https://nvlpubs.nist.gov/nistpubs/jres/70B/jresv70Bn1p79_A1b.pdf).
4. Ikram Garfatta, Kais Klai, Walid Gaaloul, and Mohamed Graiet. “A Survey on
   Formal Verification for Solidity Smart Contracts.” (2021), pp. 1–10.
   [DOI: 10.1145/3437378.3437879](https://doi.org/10.1145/3437378.3437879).
5. Matthew Brulhardt and Magnus Wiese. “Verification of the Uniswap v3
   Pro-Rata Accounting System.” SSRN preprint (posted 2024).
   [DOI: 10.2139/ssrn.4665156](https://doi.org/10.2139/ssrn.4665156).
6. Uniswap Labs. “Hooks.” *Uniswap v4 Documentation*.
   [Documentation](https://docs.uniswap.org/contracts/v4/concepts/hooks).
   Accessed 2026-12-02.
