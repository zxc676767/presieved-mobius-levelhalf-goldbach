/-
Module 4: Minimal ZFC Analytic Literature Interface (De-Axiomatized Concrete `Finset` Counts)
All counting functions (`goldbachPrimeCount`, `siftedRoughGoldbachCount`, `omega23GoldbachCount`,
`omega45GoldbachCount`) are defined as concrete `Finset` cardinalities over `Mathlib`'s
`Nat.Prime`, `Nat.minFac`, `ArithmeticFunction.cardFactors` (`Ω`), and `ceilSixthRoot` (`⌈(2N)^{1/6}⌉`).
Encapsulates solely the two atomic already-proved classical ZFC sieve bounds (zero GRH, zero EH):
  1. Classical Bombieri-Vinogradov + Iwaniec Linear Lower Sieve at `s = 3` (Chen 1973 / Iwaniec 1980)
  2. Motohashi Bilinear Bombieri-Vinogradov + Selberg `Lambda^2` `4x` Upper Sieve on `Omega in {4, 5}` (1976)
and proves `ZfcSieveInterfaceAtOneSixth` as a kernel theorem via the disjoint `Finset` partition
and `Omega <= 5` empty-tail theorem of `RoughFinsetPartitionAndMinZdCert`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import GoldbachZfcReduction.CompositeKernel
import GoldbachZfcReduction.SimplexCertificate
import GoldbachZfcReduction.RoughFinsetPartitionAndMinZdCert

open scoped BigOperators

namespace GoldbachZfcReduction

/-- Concrete twin-prime constant `C_2 = ∏_{p > 2} (1 - 1 / (p - 1)^2)` defined analytically via
    the convergent logarithm series `exp (∑'_{p > 2 prime} log (1 - 1 / (p - 1)^2))`. -/
noncomputable def twinPrimeConstC2 : Real :=
  Real.exp (∑' p : {p : Nat // Nat.Prime p ∧ 2 < p},
    Real.log (1 - (1 : Real) / (((p.1 : Real) - 1) ^ 2)))

/-- Concrete finite odd-prime divisor product `∏_{p | twoN, p > 2} (p - 1) / (p - 2)`. -/
noncomputable def oddPrimeFactorRatioProd (twoN : Nat) : Real :=
  ∏ p ∈ twoN.divisors.filter (fun p => Nat.Prime p ∧ 2 < p),
    (((p : Real) - 1) / ((p : Real) - 2))

/-- Concrete Hardy-Littlewood binary Goldbach singular series
    `S(2N) = 2 * C_2 * ∏_{p | 2N, p > 2} (p - 1) / (p - 2)`. -/
noncomputable def goldbachSingularSeries (twoN : Nat) : Real :=
  2 * twinPrimeConstC2 * oddPrimeFactorRatioProd twoN

/-- Concrete Hardy-Littlewood normalized unit `HL(2N) = S(2N) * (2N) / (log 2N)^2` for prime counts
    (de-opaqued from the former `opaque` declaration). -/
noncomputable def hlPrimeScale (twoN : Nat) : Real :=
  goldbachSingularSeries twoN * (twoN : Real) / (Real.log (twoN : Real)) ^ 2

/-- Concrete count of prime Goldbach representations `p1 + p2 = twoN` (`1 < p1 < twoN`,
    `Nat.Prime p1 ∧ Nat.Prime (twoN - p1)`). -/
def goldbachPrimeCount (twoN : Nat) : Real :=
  ((fullGoldbachPrimeSet twoN).card : Real)

/-- Concrete count of `⌈twoN^{1/6}⌉`-rough sifted Goldbach candidates `n + p2 = twoN`
    (`ceilSixthRoot twoN ≤ n.minFac` and `Nat.Prime (twoN - n)`). -/
def siftedRoughGoldbachCount (twoN : Nat) : Real :=
  ((siftedRoughSet twoN (ceilSixthRoot twoN)).card : Real)

/-- Concrete count of `(2-prime + 3-prime)` representations `n + p2 = twoN`
    with `ceilSixthRoot twoN ≤ n.minFac` and `Ω(n) ∈ {2, 3}`. -/
def omega23GoldbachCount (twoN : Nat) : Real :=
  ((omega23RoughSet twoN (ceilSixthRoot twoN)).card : Real)

/-- Concrete count of `(4-prime + 5-prime)` representations `n + p2 = twoN`
    with `ceilSixthRoot twoN ≤ n.minFac` and `Ω(n) ∈ {4, 5}`. -/
def omega45GoldbachCount (twoN : Nat) : Real :=
  ((omega45RoughSet twoN (ceilSixthRoot twoN)).card : Real)

/-- Atomic classical ZFC sieve interface at `eta = 1/6`:
    separates Iwaniec's `s = 3` linear lower sieve (`4 * log 2`) on `siftedRoughGoldbachCount`
    from Motohashi's `4x` bilinear upper sieve on `omega45GoldbachCount`. -/
structure ZfcAtomicSieveBoundsAtOneSixth : Prop where
  hl_pos : ∀ N0 : Nat, ∃ N1 ≥ N0, ∀ N ≥ N1, 0 < hlPrimeScale (2 * N)
  iwaniec_linear_sieve_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      siftedRoughGoldbachCount (2 * N) ≥ (4 * (log2RatLo : Real) - eps) * hlPrimeScale (2 * N)
  motohashi_omega45_sieve_ub :
    ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
      omega45GoldbachCount (2 * N) ≤
        (4 * ((c4RatUpper 8 + c5RatUpper : Rat) : Real) + eps) * hlPrimeScale (2 * N)

/-- Combined ZFC asymptotic envelope at `eta = 1/6` (`Paper 4` Theorem 1.2(3)(b)). -/
structure ZfcSieveInterfaceAtOneSixth : Prop where
  hl_pos : ∀ N0 : Nat, ∃ N1 ≥ N0, ∀ N ≥ N1, 0 < hlPrimeScale (2 * N)
  sieve_partition_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      goldbachPrimeCount (2 * N) ≥
        (4 * (log2RatLo : Real) - 4 * ((c4RatUpper 8 + c5RatUpper : Rat) : Real) - eps)
          * hlPrimeScale (2 * N) - omega23GoldbachCount (2 * N)

/-- Kernel derivation of `ZfcSieveInterfaceAtOneSixth` from the two atomic ZFC sieve bounds
    together with the concrete `Finset` `Ω ∈ {1} ⊔ {2, 3} ⊔ {4, 5}` partition and
    `Ω ≥ 6` empty-tail theorem. -/
theorem zfcSieveInterface_of_atomic
    (hatom : ZfcAtomicSieveBoundsAtOneSixth) : ZfcSieveInterfaceAtOneSixth where
  hl_pos := hatom.hl_pos
  sieve_partition_lb := by
    intro eps heps
    have heps2 : 0 < eps / 2 := half_pos heps
    obtain ⟨N1, hlb⟩ := hatom.iwaniec_linear_sieve_lb (eps / 2) heps2
    obtain ⟨N2, hub45⟩ := hatom.motohashi_omega45_sieve_ub (eps / 2) heps2
    refine ⟨max 1 (max N1 N2), ?_⟩
    intro N hN
    have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hN12 : max N1 N2 ≤ N := le_trans (le_max_right _ _) hN
    have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN12
    have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN12
    have hpart :
        goldbachPrimeCount (2 * N) ≥
          siftedRoughGoldbachCount (2 * N) - omega23GoldbachCount (2 * N) -
            omega45GoldbachCount (2 * N) := by
      unfold goldbachPrimeCount siftedRoughGoldbachCount omega23GoldbachCount omega45GoldbachCount
      exact fullGoldbachPrimeSet_real_lb_at_ceilSixthRoot (by omega : 2 ≤ 2 * N)
    have h1 := hlb N hN1
    have h2 := hub45 N hN2
    have halg :
        (4 * (log2RatLo : Real) - eps / 2) * hlPrimeScale (2 * N) -
            (4 * ((c4RatUpper 8 + c5RatUpper : Rat) : Real) + eps / 2) * hlPrimeScale (2 * N) =
          (4 * (log2RatLo : Real) - 4 * ((c4RatUpper 8 + c5RatUpper : Rat) : Real) - eps) *
            hlPrimeScale (2 * N) := by
      ring
    linarith

/-- Grid-parametric atomic classical ZFC sieve interface at `eta = 1/6` for any `c_4` resolution `M`:
    separates Iwaniec's `s = 3` linear lower sieve (`4 * log 2`) on `siftedRoughGoldbachCount`
    from Motohashi's `4x` bilinear upper sieve on `omega45GoldbachCount` at resolution `M`. -/
structure ZfcAtomicSieveBoundsAtGrid (M : Nat) : Prop where
  hl_pos : ∀ N0 : Nat, ∃ N1 ≥ N0, ∀ N ≥ N1, 0 < hlPrimeScale (2 * N)
  iwaniec_linear_sieve_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      siftedRoughGoldbachCount (2 * N) ≥ (4 * (log2RatLo : Real) - eps) * hlPrimeScale (2 * N)
  motohashi_omega45_sieve_ub :
    ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
      omega45GoldbachCount (2 * N) ≤
        (4 * ((c4RatUpper M + c5RatUpper : Rat) : Real) + eps) * hlPrimeScale (2 * N)

/-- Grid-parametric combined ZFC asymptotic envelope at `eta = 1/6` for resolution `M`. -/
structure ZfcSieveInterfaceAtGrid (M : Nat) : Prop where
  hl_pos : ∀ N0 : Nat, ∃ N1 ≥ N0, ∀ N ≥ N1, 0 < hlPrimeScale (2 * N)
  sieve_partition_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      goldbachPrimeCount (2 * N) ≥
        (4 * (log2RatLo : Real) - 4 * ((c4RatUpper M + c5RatUpper : Rat) : Real) - eps)
          * hlPrimeScale (2 * N) - omega23GoldbachCount (2 * N)

/-- Kernel derivation of `ZfcSieveInterfaceAtGrid M` from `ZfcAtomicSieveBoundsAtGrid M`
    via the concrete `Finset` `Ω ∈ {1} ⊔ {2, 3} ⊔ {4, 5}` partition. -/
theorem zfcSieveInterfaceAtGrid_of_atomic {M : Nat}
    (hatom : ZfcAtomicSieveBoundsAtGrid M) : ZfcSieveInterfaceAtGrid M where
  hl_pos := hatom.hl_pos
  sieve_partition_lb := by
    intro eps heps
    have heps2 : 0 < eps / 2 := half_pos heps
    obtain ⟨N1, hlb⟩ := hatom.iwaniec_linear_sieve_lb (eps / 2) heps2
    obtain ⟨N2, hub45⟩ := hatom.motohashi_omega45_sieve_ub (eps / 2) heps2
    refine ⟨max 1 (max N1 N2), ?_⟩
    intro N hN
    have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hN12 : max N1 N2 ≤ N := le_trans (le_max_right _ _) hN
    have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN12
    have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN12
    have hpart :
        goldbachPrimeCount (2 * N) ≥
          siftedRoughGoldbachCount (2 * N) - omega23GoldbachCount (2 * N) -
            omega45GoldbachCount (2 * N) := by
      unfold goldbachPrimeCount siftedRoughGoldbachCount omega23GoldbachCount omega45GoldbachCount
      exact fullGoldbachPrimeSet_real_lb_at_ceilSixthRoot (by omega : 2 ≤ 2 * N)
    have h1 := hlb N hN1
    have h2 := hub45 N hN2
    have halg :
        (4 * (log2RatLo : Real) - eps / 2) * hlPrimeScale (2 * N) -
            (4 * ((c4RatUpper M + c5RatUpper : Rat) : Real) + eps / 2) * hlPrimeScale (2 * N) =
          (4 * (log2RatLo : Real) - 4 * ((c4RatUpper M + c5RatUpper : Rat) : Real) - eps) *
            hlPrimeScale (2 * N) := by
      ring
    linarith

end GoldbachZfcReduction
