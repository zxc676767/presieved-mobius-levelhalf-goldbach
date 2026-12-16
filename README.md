# Level-1/2 Mobius Distribution, Mirsky Divergence, Pre-Sieved Composite Kernels, and Short-Interval Obstructions for Binary Goldbach (Lean 4 Formalization)

Complete `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`) machine-checked formal verification, self-contained `amsart` LaTeX manuscript, and numerical table reproduction script for:

> **Level-1/2 Shifted Mobius Distribution, Mirsky Squarefree Divergence, Pre-Sieved Finite-Mass Composite Kernels, and Short-Interval Obstructions for Binary Goldbach**

## Repository Layout

- `paper/mobius_eh_levelhalf_presieved_goldbach.tex`: Self-contained `amsart` LaTeX manuscript covering **Theorems 1.1--1.5** and multi-scale power-of-two verification tables (`Tables 1--4`).
- `src/VerifyPaper7Axioms.lean`: Top-level kernel `#print axioms` verification entrypoint auditing `134` theorems across the full `486`-file Lean 4 dependency closure (`[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero custom `axiom`, zero `opaque`, zero `native_decide`).
- Key top-level Lean 4 modules under `src/`:
  - **Theorems 1.1 & 1.2 (Static/Moving Level-1/2 Criteria, Coprime One-Sided Reduction & Liouville Reduction)**: `Paper7PartI.lean`, `Paper7PartICop.lean`, `RootMaxCorr.lean`, `RootLcmMoment.lean`, `RootCauchy.lean`, `RootCriterion.lean`, `RootExpand.lean`, `RootTail.lean`, `TriUniform.lean`.
  - **Unconditional ZFC Siegel--Walfisz, Bombieri--Vinogradov & Davenport Mobius Cancellation**: `OddProgressions.lean`, `Paper7FullSiegelWalfisz.lean`, `Paper7FullDavenport.lean`.
  - **Theorem 1.3(i)--(iii) (Unsigned Coprime Floor, Mirsky--Artin Divergence Law & Vaughan Type-I Self-Annihilation)**: `Paper7VaughanMu.lean`, `Paper7MirskyLaw.lean`.
  - **Theorem 1.4(i)--(vii) (Selberg Pre-Sieved Finite-Mass Kernel, Continuum Zero-Cone Laws, Squareful Healing, Heisenberg Uncertainty & Unconditional Bilateral Composite Reduction)**: `Paper7PresievedKernel.lean`, `Paper7BilateralComposite.lean`, `Paper7KernelContinuum.lean`, `Paper7BilateralProgression.lean`, `Paper7BilateralPeel.lean`, `Paper7BilateralUnconditional.lean`.
  - **Theorem 1.5(i)--(iii) (Sub-Dyadic Fejer--Gallagher Short-Interval Variance, 1-Dependent Bernoulli Block-Coin Prime Deletion Barrier, Young `l^{4/3} * l^{4/3} -> l^2` Character Bound, Full-Circle Odd Pre-Sieved Exponential-Sum Cancellation & Shifted Mobius Decoherence)**: `Paper7ShortInterval.lean`, `Paper7ShortIntervalTails.lean`, `Paper7ShortExpSum.lean`.
- `scripts/reproduce_tables.ps1`: Standalone Windows PowerShell/C# numerical verification script reproducing `Tables 1--4` from scratch.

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
