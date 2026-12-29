# Level-1/2 Mobius Distribution, Mirsky Divergence, Pre-Sieved Composite Kernels, and Short-Interval Obstructions for Binary Goldbach (Lean 4 Formalization)

`Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) formalization, self-contained anonymous `amsart` LaTeX preprint, and deterministic numerical table reproduction script for:

> **Linear Fubini Closure of Moving-Cut Discrepancies, Level-1/2 Polylogarithmic Reduction, and Selberg Pre-Sieved Finite-Mass Elimination in the Shifted Mobius Approach to Binary Goldbach**

## Repository Layout

- `paper/mobius_eh_levelhalf_presieved_goldbach.tex`: Self-contained `amsart` LaTeX manuscript covering **Theorems 1.1--1.5** and multi-scale power-of-two verification tables (`Tables 1--3`).
- `src/VerifyPaper7Axioms.lean`: Top-level kernel `#print axioms` verification entrypoint auditing `134` theorems across the `486`-file Lean 4 dependency closure (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero custom `axiom`, zero `opaque`, zero `native_decide`).
- Key top-level Lean 4 modules under `src/`:
  - **Theorems 1.1 & 1.2 (Static/Moving Level-1/2 Criteria, Signed Fubini Flip, Radical Collapse & Coprime One-Sided Reduction)**: `Paper7PartI.lean`, `Paper7PartICop.lean`, `RootMaxCorr.lean`, `RootLcmMoment.lean`, `RootCauchy.lean`, `RootCriterion.lean`, `RootExpand.lean`, `RootTail.lean`, `TriUniform.lean`.
  - **Unconditional ZFC Siegel--Walfisz, Bombieri--Vinogradov & Davenport Mobius Cancellation**: `OddProgressions.lean`, `Paper7FullSiegelWalfisz.lean`, `Paper7FullDavenport.lean`.
  - **Theorem 1.3(i)--(iii) (Zero-Goldbach Blindness of `e >= 2`, Mirsky--Artin Divergence Law & Vaughan Type-I Self-Annihilation)**: `Paper7VaughanMu.lean`, `Paper7MirskyLaw.lean`.
  - **Theorem 1.4(i)--(vii) (Selberg Pre-Sieved Finite-Mass Kernel, Continuum Zero-Cone Laws, Squareful Elimination, Heisenberg Uncertainty, Projective Cross-Ratio Gram Diagonal Bound & Unconditional Bilateral Pure-Composite Representation)**: `Paper7PresievedKernel.lean`, `Paper7BilateralComposite.lean`, `Paper7KernelContinuum.lean`, `Paper7BilateralProgression.lean`, `Paper7BilateralPeel.lean`, `Paper7BilateralUnconditional.lean`.
  - **Theorem 1.5(i)--(iii) (Fejer--Gallagher Short-Interval Transfer, Polylog-Shortened Variance, 1-Dependent Bernoulli Block-Coin Prime-Deletion Barrier, Young `l^{4/3} * l^{4/3} -> l^2` Character Bound, Full-Circle Odd Pre-Sieved Exponential-Sum Cancellation & Shifted Mobius Constellation Dichotomy)**: `Paper7ShortInterval.lean`, `Paper7ShortIntervalTails.lean`, `Paper7ShortExpSum.lean`.
- `scripts/reproduce_tables.ps1`: Standalone Windows PowerShell/C# numerical verification script reproducing `Tables 1--3` and all regression checks from scratch.

## Foundational & Formalization Scope

This repository maintains a transparent distinction between theorems proved unconditionally from scratch in the Lean 4.15.0 kernel and reductions taking classical literature estimates or conditional hypotheses as explicit theorem premises (`Prop` parameters):

1. **Proved Unconditionally from Scratch in Lean 4.15.0**:
   - Full Siegel--Walfisz, Bombieri--Vinogradov, and Davenport uniform Mobius exponential-sum cancellation (`Paper7FullSiegelWalfisz.lean`, `Paper7FullDavenport.lean`).
   - Exact Fubini moving-cut flip, pointwise radical collapse `-\sum_{r | rad(s)} \mu(r d_1)\log(r d_1) = \mu(d_1)\Lambda(rad(s))`, squareful tail elimination, zero-Goldbach blindness on `e >= 2`, Mirsky--Artin squarefree divergence asymptotic, and Vaughan Type-I self-annihilation (`Paper7PartI.lean`, `Paper7PartICop.lean`, `Paper7MirskyLaw.lean`, `Paper7VaughanMu.lean`).
   - Higher-order zero self-annihilation `-L_r'(1) = 0` (`r > 1`), asymmetric Vaughan Type-I healing across `\delta \in (0, 1/4)`, composite-only kernel `K_{U,V}` identities (prime vanishing, semiprime and `6`-divisor triprime closed forms, roughness-free skew dichotomy, polynomial super-zero-cone, `k`-prime SOS rank barrier, continuous Heisenberg uncertainty `\mathcal{E}(P)\mathcal{I}_{skew}(P) > 1/4`, bilateral degree-equalization convexity, projective Gram diagonal `O(X^{7/8}(\log X)^5)` bound, CRT dual phase split, prime-fiber divisibility jump across `Y_\delta`, and unconditional bilateral pure-composite representation `theorem14vii_bilateral_pure_composite_RX_unconditional`).
   - Bandlimited Fejer--Gallagher transfer (`unconditional_subdyadic_fejer_supremum`), unconditional polylog-shortened interval variance `X_0 / (\log X_0)^B <= H <= X_0` (`unconditional_subdyadic_S21_short_variance`), Pell enclosure `97/504 < \theta_* < 7/36` (`pell_theta_star_enclosure`), `z`-rough Parseval energy saving, full-circle odd pre-sieved composite exponential-sum cancellation (`unconditional_odd_presieved_strict_composite_exp_sum_bound`), `1`-dependent Bernoulli block-coin prime-deletion existence (`block_coin_prime_deletion_existence`), minor-arc tube quadratic floor, four-character orthogonality and finite-group Young `l^{4/3} * l^{4/3} -> l^2` inequality, and `(2, 2)`-split Dubner Laplace square reduction to Laplace-smoothed two-point twin Chowla (`dyadic_dubner_implies_laplace_twin_chowla`).
2. **Explicit Premise Reductions & Manuscript-Level Analytic Components**:
   - **Power short intervals `\theta \in (7/36, 1)` (Theorem 1.5(i))**: Lean formalizes the unconditional polylog-shortened regime `H >= X_0 / (\log X_0)^B`, the Fejer--Gallagher transfer `short_interval_S21_variance_from_fejer` from a windowed tube supremum premise, and the `\theta_*` zero-density crossover algebra; the power-interval minor-arc inputs of Zhan (1991) for `\theta \in (5/8, 1)` and Perelli--Pintz (1993) for `\theta \in (7/36, 5/8]` are established analytically in Section 5 of the LaTeX manuscript.
   - **One-dimensional Selberg `2/\delta` upper-sieve constant & modified-Bessel Euler--Lagrange minimizer (Theorem 1.4(iii),(vii))**: `theorem14iii_finite_mass` takes the classical `1`D Selberg sieve upper-bound envelope as an explicit premise; the modified-Bessel variational minimizer `P_\lambda^*(t)` and the 2D simplex variable change reducing `M_3^+(0^+, 0^+)` to `\sum_{n>=1} 1/(2n^2) = \pi^2/12` are derived in the manuscript (with the infinite-series evaluation `\sum 1/(2(n+1)^2) = \pi^2/12` machine-checked in `Paper7KernelContinuum.continuum_zero_limit_M2_and_collision_product`).
   - **Averaged two-point Chowla input (Theorem 1.5(iii))**: `r1_shifted_mobius_short_interval_decoherence` proves the Toeplitz `l^2`-duality reduction taking the Matomaki--Radziwill--Tao (2015) averaged two-point Chowla estimate as an explicit premise `hmrt`.
   - **Conditional GRH / RH statements (Theorem 1.5(ii))**: Proved in Section 5 of the manuscript under explicit GRH / RH hypotheses.
   - **Companion Repository Architecture (`428`-Module Shared Analytic-Sieve Core)**: To ensure completely self-contained builds directly from `Mathlib4 v4.15.0` without external non-Mathlib package dependencies, `src/` bundles `428` shared analytic-sieve foundation modules (`BV*` Bombieri--Vinogradov, `Vaughan*`, `Zeta*`, and `GoldbachZfcReduction/*` rational simplex certificates, all `486 / 486` modules transitively reachable from `src/VerifyPaper7Axioms.lean`, where all `Prop` interfaces in `AnalyticAxioms.lean` and `MainReduction.lean` are explicit theorem hypotheses rather than Lean `axiom` declarations) in common with the companion asymmetric-collar formalization (`asymmetric-type2-collar-goldbach`), together with `58` modules (`Paper7*`, `Tri*`, `Root*`, Mirsky--Artin law, bilateral pre-sieved kernels, and short-interval transfers) exclusive to this repository.

## Building and Verifying Locally

Requires `elan` (`leanprover/lean4:v4.15.0` is selected automatically via `lean-toolchain`):

```bash
lake exe cache get
lake build
lake env lean -DautoImplicit=false src/VerifyPaper7Axioms.lean
```

Every `#print axioms` check outputs exclusively standard Lean propositional/classical/quotient axioms (`[propext, Classical.choice, Quot.sound]`).

To reproduce all numerical tables on Windows PowerShell:

```powershell
powershell -ExecutionPolicy Bypass -File .\scripts\reproduce_tables.ps1
```
