/-
Conditional ZFC Reduction Theorems for Binary Goldbach under Explicit Sieve and Open One-Sided
`(Omega = 2, 3)` Hypotheses.
Deduces both `0 < goldbachPrimeCount (2 * N)` and the `Mathlib` prime-sum conclusion
`∃ N_star : Nat, ∀ N ≥ N_star, ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N`
conditionally from the explicit classical sieve interface (`ZfcAtomicSieveBoundsAtOneSixth`)
together with the open one-sided `(Omega = 2, 3)` upper-bound hypothesis
(`OneSidedOmega23UpperBound K23`) for `K23 ≤ 10394 / 10000` (or `K23 ≤ 1`),
with zero `native_decide` and zero even-depth Type-II lower-bound assumption.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import GoldbachZfcReduction.SimplexCertificate
import GoldbachZfcReduction.RoughFinsetPartitionAndMinZdCert
import GoldbachZfcReduction.NumericalCertAndHybridGramPhase
import GoldbachZfcReduction.PresieveRankBarrierAnd16x128Cert
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.AnalyticAxioms

namespace GoldbachZfcReduction

/-- Hypothesis: One-sided upper bound with multiplier `K23` on `2-primes` and `3-primes`
    (`q1 * q2 + p2 = 2N` and `q1 * q2 * q3 + p2 = 2N` with `q_i >= ceil((2N)^{1/6})`). -/
def OneSidedOmega23UpperBound (K23 : Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
    omega23GoldbachCount (2 * N) ≤
      (K23 * ((c2RatUpper + c3RatUpper 64 : Rat) : Real) + eps) * hlPrimeScale (2 * N)

/-- Main ZFC Reduction Theorem (`Paper 4` Theorem 1.2(3)(b), count form):
    If `K23 < k23RatCert 8 64` (certified `> 10394 / 10000 > 1`), then unconditionally in ZFC
    every sufficiently large even integer `2 * N` has `goldbachPrimeCount (2 * N) > 0`. -/
theorem zfc_goldbach_large_even_of_one_sided_omega23
    (hzfc : ZfcSieveInterfaceAtOneSixth)
    {K23 : Real}
    (hK : K23 < ((k23RatCert 8 64 : Rat) : Real))
    (hden_pos : (0 : Real) < ((c2RatUpper + c3RatUpper 64 : Rat) : Real))
    (hub : OneSidedOmega23UpperBound K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star, 0 < goldbachPrimeCount (2 * N) := by
  let D : Real := ((c2RatUpper + c3RatUpper 64 : Rat) : Real)
  let Num : Real := 4 * (log2RatLo : Real) - 4 * ((c4RatUpper 8 + c5RatUpper : Rat) : Real)
  have hCertEq : ((k23RatCert 8 64 : Rat) : Real) = Num / D := by
    dsimp [k23RatCert, Num, D]
    push_cast
    ring
  rw [hCertEq] at hK
  have hMargin : 0 < Num - K23 * D := by
    have h1 : K23 * D < (Num / D) * D := mul_lt_mul_of_pos_right hK hden_pos
    rw [div_mul_cancel₀ Num (ne_of_gt hden_pos)] at h1
    linarith
  let eps : Real := (Num - K23 * D) / 4
  have heps : 0 < eps := div_pos hMargin (by norm_num)
  obtain ⟨N0, _, hhl⟩ := hzfc.hl_pos 1
  obtain ⟨N1, hlb⟩ := hzfc.sieve_partition_lb eps heps
  obtain ⟨N2, hubN⟩ := hub eps heps
  refine ⟨max N0 (max N1 N2), ?_⟩
  intro N hN
  have hN0 : N ≥ N0 := le_trans (le_max_left _ _) hN
  have hN12 : N ≥ max N1 N2 := le_trans (le_max_right _ _) hN
  have hN1 : N ≥ N1 := le_trans (le_max_left _ _) hN12
  have hN2 : N ≥ N2 := le_trans (le_max_right _ _) hN12
  have hposHL : 0 < hlPrimeScale (2 * N) := hhl N hN0
  have h1 : goldbachPrimeCount (2 * N) ≥ (Num - eps) * hlPrimeScale (2 * N) - omega23GoldbachCount (2 * N) :=
    hlb N hN1
  have h2 : omega23GoldbachCount (2 * N) ≤ (K23 * D + eps) * hlPrimeScale (2 * N) :=
    hubN N hN2
  have hdiff : 0 < (Num - K23 * D - 2 * eps) * hlPrimeScale (2 * N) := by
    have hcoef : Num - K23 * D - 2 * eps = (Num - K23 * D) / 2 := by
      dsimp [eps]
      ring
    rw [hcoef]
    exact mul_pos (div_pos hMargin (by norm_num)) hposHL
  have hcomb : ((Num - eps) * hlPrimeScale (2 * N) - omega23GoldbachCount (2 * N)) ≥
      (Num - K23 * D - 2 * eps) * hlPrimeScale (2 * N) := by
    have hsub : (Num - eps) * hlPrimeScale (2 * N) - (K23 * D + eps) * hlPrimeScale (2 * N) =
        (Num - K23 * D - 2 * eps) * hlPrimeScale (2 * N) := by ring
    linarith
  linarith

/-- Conditional ZFC Reduction to `Mathlib` Prime-Pair Existence (`Nat.Prime`):
    Assuming the classical sieve interface (`ZfcAtomicSieveBoundsAtOneSixth`) and the open
    one-sided `(Omega = 2, 3)` upper-bound hypothesis (`OneSidedOmega23UpperBound K23`) with
    `K23 < k23RatCert 8 64`, every sufficiently large even integer `2 * N` is the sum of two
    `Mathlib` primes `p1 + p2 = 2 * N`. -/
theorem zfc_binary_goldbach_large_even_of_atomic_sieves_and_omega23
    (hatom : ZfcAtomicSieveBoundsAtOneSixth)
    {K23 : Real}
    (hK : K23 < ((k23RatCert 8 64 : Rat) : Real))
    (hub : OneSidedOmega23UpperBound K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  obtain ⟨N_star, hcount⟩ :=
    zfc_goldbach_large_even_of_one_sided_omega23
      (zfcSieveInterface_of_atomic hatom) hK (c23RatUpper_real_pos 64) hub
  refine ⟨N_star, ?_⟩
  intro N hN
  exact exists_goldbach_prime_pair_of_card_pos (hcount N hN)

/-- Conditional `K23 ≤ 10394 / 10000` Binary Goldbach Reduction Theorem:
    Assuming `ZfcAtomicSieveBoundsAtOneSixth` and `OneSidedOmega23UpperBound K23` with
    `K23 ≤ 10394 / 10000`, every sufficiently large even `2 * N` is a sum of two primes. -/
theorem zfc_binary_goldbach_large_even_of_K23_le_10394_div_10000
    (hatom : ZfcAtomicSieveBoundsAtOneSixth)
    {K23 : Real}
    (hK : K23 ≤ (10394 / 10000 : Real))
    (hub : OneSidedOmega23UpperBound K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hcert : ((10394 / 10000 : Rat) : Real) < ((k23RatCert 8 64 : Rat) : Real) := by
    exact_mod_cast ten_thousand_394_lt_k23RatCert
  have hK' : K23 < ((k23RatCert 8 64 : Rat) : Real) := by
    push_cast at hcert
    linarith
  exact zfc_binary_goldbach_large_even_of_atomic_sieves_and_omega23 hatom hK' hub

/-- Conditional Asymptotic-Multiplier (`K23 = 1`) Binary Goldbach Reduction Corollary:
    Assuming `ZfcAtomicSieveBoundsAtOneSixth` and `OneSidedOmega23UpperBound 1`,
    binary Goldbach holds for all sufficiently large even integers `2 * N`. -/
theorem zfc_binary_goldbach_large_even_of_asymptotic_omega23_ub
    (hatom : ZfcAtomicSieveBoundsAtOneSixth)
    (hub : OneSidedOmega23UpperBound 1) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N :=
  zfc_binary_goldbach_large_even_of_K23_le_10394_div_10000 hatom (by norm_num) hub

/-- Grid-parametric hypothesis: One-sided upper bound with multiplier `K23` on `2-primes` and
    `3-primes` normalized against `c2RatUpper + c3RatUpper M3`. -/
def OneSidedOmega23UpperBoundAt (M3 : Nat) (K23 : Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
    omega23GoldbachCount (2 * N) ≤
      (K23 * ((c2RatUpper + c3RatUpper M3 : Rat) : Real) + eps) * hlPrimeScale (2 * N)

/-- Grid-Parametric Conditional ZFC Reduction to `Mathlib` Prime-Pair Existence:
    Works at any resolution `(M, M3)` under `ZfcAtomicSieveBoundsAtGrid M` and
    `OneSidedOmega23UpperBoundAt M3 K23` whenever `K23 < k23RatCert M M3`. -/
theorem zfc_binary_goldbach_large_even_of_grid_atomic_sieves_and_omega23
    {M M3 : Nat}
    (hatom : ZfcAtomicSieveBoundsAtGrid M)
    {K23 : Real}
    (hK : K23 < ((k23RatCert M M3 : Rat) : Real))
    (hub : OneSidedOmega23UpperBoundAt M3 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hzfc := zfcSieveInterfaceAtGrid_of_atomic hatom
  have hden_pos : (0 : Real) < ((c2RatUpper + c3RatUpper M3 : Rat) : Real) :=
    c23RatUpper_real_pos M3
  let D : Real := ((c2RatUpper + c3RatUpper M3 : Rat) : Real)
  let Num : Real := 4 * (log2RatLo : Real) - 4 * ((c4RatUpper M + c5RatUpper : Rat) : Real)
  have hCertEq : ((k23RatCert M M3 : Rat) : Real) = Num / D := by
    dsimp [k23RatCert, Num, D]; push_cast; ring
  rw [hCertEq] at hK
  have hMargin : 0 < Num - K23 * D := by
    have h1 : K23 * D < (Num / D) * D := mul_lt_mul_of_pos_right hK hden_pos
    rw [div_mul_cancel₀ Num (ne_of_gt hden_pos)] at h1
    linarith
  let eps : Real := (Num - K23 * D) / 4
  have heps : 0 < eps := div_pos hMargin (by norm_num)
  obtain ⟨N0, _, hhl⟩ := hzfc.hl_pos 1
  obtain ⟨N1, hlb⟩ := hzfc.sieve_partition_lb eps heps
  obtain ⟨N2, hubN⟩ := hub eps heps
  refine ⟨max N0 (max N1 N2), ?_⟩
  intro N hN
  have hN0 : N ≥ N0 := le_trans (le_max_left _ _) hN
  have hN12 : N ≥ max N1 N2 := le_trans (le_max_right _ _) hN
  have hN1 : N ≥ N1 := le_trans (le_max_left _ _) hN12
  have hN2 : N ≥ N2 := le_trans (le_max_right _ _) hN12
  have hposHL : 0 < hlPrimeScale (2 * N) := hhl N hN0
  have h1 : goldbachPrimeCount (2 * N) ≥ (Num - eps) * hlPrimeScale (2 * N) - omega23GoldbachCount (2 * N) :=
    hlb N hN1
  have h2 : omega23GoldbachCount (2 * N) ≤ (K23 * D + eps) * hlPrimeScale (2 * N) :=
    hubN N hN2
  have hdiff : 0 < (Num - K23 * D - 2 * eps) * hlPrimeScale (2 * N) := by
    have hcoef : Num - K23 * D - 2 * eps = (Num - K23 * D) / 2 := by dsimp [eps]; ring
    rw [hcoef]; exact mul_pos (div_pos hMargin (by norm_num)) hposHL
  have hcomb : ((Num - eps) * hlPrimeScale (2 * N) - omega23GoldbachCount (2 * N)) ≥
      (Num - K23 * D - 2 * eps) * hlPrimeScale (2 * N) := by
    have hsub : (Num - eps) * hlPrimeScale (2 * N) - (K23 * D + eps) * hlPrimeScale (2 * N) =
        (Num - K23 * D - 2 * eps) * hlPrimeScale (2 * N) := by ring
    linarith
  have hpos : 0 < goldbachPrimeCount (2 * N) := by linarith
  exact exists_goldbach_prime_pair_of_card_pos hpos

/-- High-Resolution (`(16, 128)`) Conditional `K23 ≤ 10581 / 10000` Binary Goldbach Reduction:
    Certified in the Lean 4 kernel with zero `native_decide` under `ZfcAtomicSieveBoundsAtGrid 16`
    and the open hypothesis `OneSidedOmega23UpperBoundAt 128 K23`. -/
theorem zfc_binary_goldbach_large_even_of_K23_le_10581_div_10000
    (hatom : ZfcAtomicSieveBoundsAtGrid 16)
    {K23 : Real}
    (hK : K23 ≤ (10581 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundAt 128 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hcert : ((10581 / 10000 : Rat) : Real) < ((k23RatCert 16 128 : Rat) : Real) := by
    exact_mod_cast ten_thousand_581_lt_k23RatCert_16_128
  have hK' : K23 < ((k23RatCert 16 128 : Rat) : Real) := by
    push_cast at hcert
    linarith
  exact zfc_binary_goldbach_large_even_of_grid_atomic_sieves_and_omega23 hatom hK' hub

/-- High-Resolution (`(16, 128)`) Conditional `K23 ≤ 10410 / 10000` Binary Goldbach Reduction Corollary. -/
theorem zfc_binary_goldbach_large_even_of_K23_le_10410_div_10000
    (hatom : ZfcAtomicSieveBoundsAtGrid 16)
    {K23 : Real}
    (hK : K23 ≤ (10410 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundAt 128 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N :=
  zfc_binary_goldbach_large_even_of_K23_le_10581_div_10000 hatom (by linarith) hub

/- ### `η = 3 / 20` (`Ω ≤ 6`, `> 1.0807`) Conditional Binary Goldbach Reductions -/

/-- Concrete `⌈(2N)^{3/20}⌉`-rough sifted Goldbach counts at `η = 3 / 20`. -/
def siftedRoughGoldbachCountEta320 (twoN : Nat) : Real :=
  ((siftedRoughSet twoN (ceilThreeTwentiethsPow twoN)).card : Real)

def omega23GoldbachCountEta320 (twoN : Nat) : Real :=
  ((omega23RoughSet twoN (ceilThreeTwentiethsPow twoN)).card : Real)

def omega456GoldbachCountEta320 (twoN : Nat) : Real :=
  ((omega456RoughSet twoN (ceilThreeTwentiethsPow twoN)).card : Real)

/-- Atomic classical ZFC sieve bounds at `η = 3 / 20` (`s_0 = 10 / 3`, `4 * log(7/3)` lower sieve
    on `siftedRoughGoldbachCountEta320` and Motohashi `4x` upper sieve on `Ω ∈ {4, 5, 6}`). -/
structure ZfcAtomicSieveBoundsAtEta320 (M5 M4 : Nat) : Prop where
  hl_pos : ∀ N0 : Nat, ∃ N1 ≥ N0, ∀ N ≥ N1, 0 < hlPrimeScale (2 * N)
  iwaniec_linear_sieve_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      siftedRoughGoldbachCountEta320 (2 * N) ≥
        (4 * (log73RatLo : Real) - eps) * hlPrimeScale (2 * N)
  motohashi_omega456_sieve_ub :
    ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
      omega456GoldbachCountEta320 (2 * N) ≤
        (4 * ((c4Eta320RatUpper M4 + c5Eta320RatUpper M5 + c6Eta320RatUpper : Rat) : Real) + eps)
          * hlPrimeScale (2 * N)

/-- One-sided `(Ω = 2, 3)` upper bound at `η = 3 / 20` with multiplier `K23`. -/
def OneSidedOmega23UpperBoundEta320 (M3 : Nat) (K23 : Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
    omega23GoldbachCountEta320 (2 * N) ≤
      (K23 * ((c2Eta320RatUpper + c3Eta320RatUpper M3 : Rat) : Real) + eps) * hlPrimeScale (2 * N)

/-- Conditional ZFC Reduction at `η = 3 / 20` (`Ω ≤ 6`) to `Mathlib` Prime-Pair Existence
    under `ZfcAtomicSieveBoundsAtEta320 M5 M4` and `OneSidedOmega23UpperBoundEta320 M3 K23`
    for any `(M5, M4, M3)` with `K23 < k23Eta320RatCert M5 M4 M3`. -/
theorem zfc_binary_goldbach_large_even_of_eta320_atomic_sieves_and_omega23
    {M5 M4 M3 : Nat}
    (hatom : ZfcAtomicSieveBoundsAtEta320 M5 M4)
    {K23 : Real}
    (hK : K23 < ((k23Eta320RatCert M5 M4 M3 : Rat) : Real))
    (hub : OneSidedOmega23UpperBoundEta320 M3 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hden_pos : (0 : Real) < ((c2Eta320RatUpper + c3Eta320RatUpper M3 : Rat) : Real) :=
    c23Eta320RatUpper_real_pos M3
  let D : Real := ((c2Eta320RatUpper + c3Eta320RatUpper M3 : Rat) : Real)
  let Num : Real :=
    4 * (log73RatLo : Real) -
      4 * ((c4Eta320RatUpper M4 + c5Eta320RatUpper M5 + c6Eta320RatUpper : Rat) : Real)
  have hCertEq : ((k23Eta320RatCert M5 M4 M3 : Rat) : Real) = Num / D := by
    dsimp [k23Eta320RatCert, Num, D]; push_cast; ring
  rw [hCertEq] at hK
  have hMargin : 0 < Num - K23 * D := by
    have h1 : K23 * D < (Num / D) * D := mul_lt_mul_of_pos_right hK hden_pos
    rw [div_mul_cancel₀ Num (ne_of_gt hden_pos)] at h1
    linarith
  let eps : Real := (Num - K23 * D) / 6
  have heps : 0 < eps := div_pos hMargin (by norm_num)
  obtain ⟨N0, hN0_ge1, hhl⟩ := hatom.hl_pos 1
  obtain ⟨N1, hlb⟩ := hatom.iwaniec_linear_sieve_lb eps heps
  obtain ⟨N2, hub456⟩ := hatom.motohashi_omega456_sieve_ub eps heps
  obtain ⟨N3, hub23⟩ := hub eps heps
  refine ⟨max N0 (max N1 (max N2 N3)), ?_⟩
  intro N hN
  have hN0 : N ≥ N0 := le_trans (le_max_left _ _) hN
  have hN123 : N ≥ max N1 (max N2 N3) := le_trans (le_max_right _ _) hN
  have hN1 : N ≥ N1 := le_trans (le_max_left _ _) hN123
  have hN23 : N ≥ max N2 N3 := le_trans (le_max_right _ _) hN123
  have hN2 : N ≥ N2 := le_trans (le_max_left _ _) hN23
  have hN3 : N ≥ N3 := le_trans (le_max_right _ _) hN23
  have h2N : 2 ≤ 2 * N := by omega
  have hpart :
      goldbachPrimeCount (2 * N) ≥
        siftedRoughGoldbachCountEta320 (2 * N) -
          omega23GoldbachCountEta320 (2 * N) -
          omega456GoldbachCountEta320 (2 * N) := by
    unfold goldbachPrimeCount siftedRoughGoldbachCountEta320
      omega23GoldbachCountEta320 omega456GoldbachCountEta320
    exact fullGoldbachPrimeSet_real_lb_at_eta320 h2N
  have hposHL : 0 < hlPrimeScale (2 * N) := hhl N hN0
  have h1 := hlb N hN1
  have h456 := hub456 N hN2
  have h23 : omega23GoldbachCountEta320 (2 * N) ≤ (K23 * D + eps) * hlPrimeScale (2 * N) :=
    hub23 N hN3
  have halg :
      (4 * (log73RatLo : Real) - eps) * hlPrimeScale (2 * N) -
        (K23 * D + eps) * hlPrimeScale (2 * N) -
        (4 * ((c4Eta320RatUpper M4 + c5Eta320RatUpper M5 + c6Eta320RatUpper : Rat) : Real) + eps) *
          hlPrimeScale (2 * N) =
      ((Num - K23 * D) / 2) * hlPrimeScale (2 * N) := by
    dsimp [Num, eps]
    ring
  have hpos_half : 0 < ((Num - K23 * D) / 2) * hlPrimeScale (2 * N) :=
    mul_pos (div_pos hMargin (by norm_num)) hposHL
  have hcard_pos : 0 < goldbachPrimeCount (2 * N) := by linarith
  exact exists_goldbach_prime_pair_of_card_pos hcard_pos

/-- Conditional `K23 ≤ 10807 / 10000` Binary Goldbach Reduction at `η = 3 / 20`
    under `ZfcAtomicSieveBoundsAtEta320 8 20` and `OneSidedOmega23UpperBoundEta320 64 K23`. -/
theorem zfc_binary_goldbach_large_even_of_eta320_K23_le_10807_div_10000
    (hatom : ZfcAtomicSieveBoundsAtEta320 8 20)
    {K23 : Real}
    (hK : K23 ≤ (10807 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundEta320 64 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hcert : ((10807 / 10000 : Rat) : Real) < ((k23Eta320RatCert 8 20 64 : Rat) : Real) := by
    exact_mod_cast ten_thousand_807_lt_k23Eta320RatCert
  have hK' : K23 < ((k23Eta320RatCert 8 20 64 : Rat) : Real) := by
    push_cast at hcert
    linarith
  exact zfc_binary_goldbach_large_even_of_eta320_atomic_sieves_and_omega23 hatom hK' hub

/-- Conditional `K23 ≤ 10800 / 10000` Binary Goldbach Reduction Corollary at `η = 3 / 20`. -/
theorem zfc_binary_goldbach_large_even_of_eta320_K23_le_10800_div_10000
    (hatom : ZfcAtomicSieveBoundsAtEta320 8 20)
    {K23 : Real}
    (hK : K23 ≤ (10800 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundEta320 64 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N :=
  zfc_binary_goldbach_large_even_of_eta320_K23_le_10807_div_10000 hatom (by linarith) hub

/-- Higher-Resolution (`(10, 28, 80)`, `19,217` boxes) Conditional `K23 ≤ 10823 / 10000`
    Binary Goldbach Reduction at `η = 3 / 20` (zero `native_decide`). -/
theorem zfc_binary_goldbach_large_even_of_eta320_K23_le_10823_div_10000
    (hatom : ZfcAtomicSieveBoundsAtEta320 10 28)
    {K23 : Real}
    (hK : K23 ≤ (10823 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundEta320 80 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hcert : ((10823 / 10000 : Rat) : Real) < ((k23Eta320RatCert 10 28 80 : Rat) : Real) := by
    exact_mod_cast ten_thousand_823_lt_k23Eta320RatCert_10_28_80
  have hK' : K23 < ((k23Eta320RatCert 10 28 80 : Rat) : Real) := by
    push_cast at hcert
    linarith
  exact zfc_binary_goldbach_large_even_of_eta320_atomic_sieves_and_omega23 hatom hK' hub

end GoldbachZfcReduction
