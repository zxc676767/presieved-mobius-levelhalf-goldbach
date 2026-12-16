/-
Module 26: Continuum Lebesgue `intervalIntegral` & `Real.log` Bridge (`Paper 4` Theorem 1.2(3)(b)),
Universal Subset-Sum Simplex Coverage & Zero-ODE `η = 1 / 7` Collar-Avoiding Rational Certificates
(`Paper 4` Theorem 1.2(3)(b)), and Selberg-Weighted Subblock Sparsity Elimination & Schatten-4
Zero-Edge Exclusion (`Paper 6` Theorem 1.2(1))

Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders, zero `opaque`, and zero `native_decide`:
  1. Exact Continuum `Real.log` & `intervalIntegral` Bridges (`Paper 4` Theorem 1.2(3)(b)):
       `intervalIntegral_sub_right_pow_eq` (`∫ u in a..b, (b - u)^n = (b - a)^(n+1) / (n + 1)`),
       `artanh_sum_le_real_log`, `real_log_le_artanh_sum_add_tail`,
       `log11_5RatLo_le_real_log` (`(log11_5RatLo : Real) ≤ Real.log (11 / 5)`),
       `real_log_two_le_log2RatHi` (`Real.log 2 ≤ (log2RatHi : Real)`),
       `c2ContEta532_eq_real_log` (`∫ u in (5/32)..(1/2), 1/(u*(1-u)) = Real.log (27 / 5)`),
       `c2ContEta532_le_c2Eta532RatUpper` (`c2ContEta532 ≤ (c2Eta532RatUpper : Real)`),
       `iterated_2d_inv_prod_sum_le_four_vertex` (2D 4-corner convex trapezoid `intervalIntegral`),
       `iterated_3d_inv_prod_sum_le_eight_vertex` (3D 8-corner convex trapezoid `intervalIntegral`),
       `intervalIntegral_4d_diagonal_pentatope_le` (4D diagonal simplex `intervalIntegral`),
       `c6ContEta532_majorant_eq_c6Eta532RatUpper` (5-fold nested Lebesgue simplex integral `= 1/1406250`),
       and `zfc_binary_goldbach_large_even_of_eta532_continuum_integrals`.
  2. Universal Subset-Sum Simplex Coverage Across `η ∈ [1 / 8, 1 / 4]` (`Paper 4` Theorem 1.2(3)(b)):
       `delta4_subset_sum_in_bfi_window` (`Δ_4(η)` hits `[1/7, 3/7]`),
       `delta5_subset_sum_in_bfi_window` (`Δ_5(η)` hits `[1/7, 3/7]`),
       `delta6_subset_sum_in_bfi_window` (`Δ_6(η)` hits `[1/7, 3/7]`),
       `delta7_subset_sum_in_harman_and_bfi_window` (`Δ_7(η)` has `u1+u2+u3 ∈ [3/8, 3/7] ⊂ [1/3, 0.451] ∩ [1/7, 3/7]`),
       `delta3_eta_eighth_subset_sum_in_7_32_to_7_16` (`Δ_3(1/8)` hits `[7/32, 7/16]`),
       and `delta4567_subset_sum_in_middle_third` (`Δ_k(η)` for `k ∈ {4,5,6,7}` hits `[1/3, 1/2]`).
  3. Pure-Kernel `decide` Zero-ODE Certificates at `η = 1 / 7` (`z_0 = ⌊(2N)^{1/7}⌋ + 1`, `Ω ≤ 6`):
       `aboveSeventhRoot`, `cardFactors_le_six_of_lt_pow7`,
       `twelve_thousand_622_lt_k23Eta17PeeledRatCert` (`12622 / 10000 < k23Eta17PeeledRatCert`),
       `twelve_thousand_453_lt_kAllEta17RatCert` (`12453 / 10000 < kAllEta17RatCert`),
       `ten_thousand_437_lt_kSubEta17CollarFreeRatCert` (`10437 / 10000 < kSubEta17CollarFreeRatCert`
       strictly avoiding `(9/20, 1/2]`), and `zfc_binary_goldbach_large_even_of_eta17_collar_free_10437`.
  4. Selberg-Weighted Subblock Sparsity Elimination & Schatten-4 Zero-Edge Exclusion (`Paper 6` Thm 1.2(1)):
       `selbergSqWeight`, `selbergSqWeight_prime_gt_eq_one`, `weighted_prime_subblock_sum_eq`,
       `matrix_bilinear_pow4_le_fourth_trace` (`(uᵀ B v)^4 ≤ ‖u‖₂^4 ‖v‖₂^4 Tr((Bᵀ B)²)`), and
       `weighted_subblock_pos_of_perp_fourth_trace_lt`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachZfcReduction.SimplexCertificate
import GoldbachZfcReduction.AnalyticAxioms
import GoldbachZfcReduction.MainReduction
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.TopShellFareyGapDichotomyAndBoundaryCalculus
import GoldbachZfcReduction.PeerReviewRepairsAndBarnesIdentity
import GoldbachZfcReduction.BarnesGaussJacobi3DSimplexAndEta532Cert

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: Exact Continuum `Real.log` & `intervalIntegral` Bridges (`Paper 4` Thm 1.2(3)(b)) -/

/-- General power simplex quadrature: `∫ u in a..b, (b - u)^n = (b - a)^(n+1) / (n + 1)` for all `n : Nat`. -/
theorem intervalIntegral_sub_right_pow_eq (a b : Real) (n : Nat) :
    (∫ u in a..b, (b - u) ^ n) = (b - a) ^ (n + 1) / ((n : Real) + 1) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun x : Real => x ^ n) (a := a) (b := b) b
  have hbb : b - b = 0 := by ring
  rw [hbb] at hcomp
  rw [hcomp, integral_pow]
  have h0 : (0 : Real) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
  rw [h0, sub_zero]

/-- Exact Lebesgue evaluation `∫ x in 0..t, 2 / (1 - x^2) = Real.log ((1 + t) / (1 - t))` for `0 ≤ t < 1`. -/
theorem intervalIntegral_artanh_kernel_eq_log {t : Real} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ x in (0 : Real)..t, (2 : Real) / (1 - x ^ 2)) = Real.log ((1 + t) / (1 - t)) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have h1add_pos : 0 < 1 + t := by linarith
  have hpf : ∀ x ∈ Set.uIcc (0 : Real) t,
      (2 : Real) / (1 - x ^ 2) = (x + 1)⁻¹ + (1 - x)⁻¹ := by
    intro x hx
    rw [Set.uIcc_of_le ht0] at hx
    have hp1 : x + 1 ≠ 0 := by linarith [hx.1]
    have hm1 : 1 - x ≠ 0 := by linarith [hx.2, ht1]
    have hsq : 1 - x ^ 2 = (x + 1) * (1 - x) := by ring
    rw [hsq]
    field_simp [hp1, hm1]
    ring
  rw [intervalIntegral.integral_congr hpf]
  have hint1 : IntervalIntegrable (fun x : Real => (x + 1)⁻¹) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
    intro x hx; dsimp only [_root_.id]; linarith [hx.1]
  have hint2 : IntervalIntegrable (fun x : Real => (1 - x)⁻¹) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro x hx; dsimp only [_root_.id]; linarith [hx.2, ht1]
  rw [intervalIntegral.integral_add hint1 hint2]
  have hev1 : (∫ x in (0 : Real)..t, (x + 1)⁻¹) = Real.log (1 + t) := by
    have hc := intervalIntegral.integral_comp_add_right (f := fun y : Real => y⁻¹)
      (a := (0 : Real)) (b := t) (1 : Real)
    rw [hc, integral_inv_of_pos (by norm_num) (by linarith)]
    congr 1; ring
  have hev2 : (∫ x in (0 : Real)..t, (1 - x)⁻¹) = Real.log (1 / (1 - t)) := by
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : Real => y⁻¹)
      (a := (0 : Real)) (b := t) (1 : Real)
    rw [hc, integral_inv_of_pos h1t_pos (by norm_num)]
    congr 1; ring
  rw [hev1, hev2, ← Real.log_mul (ne_of_gt h1add_pos) (ne_of_gt (div_pos zero_lt_one h1t_pos))]
  congr 1
  field_simp [ne_of_gt h1t_pos]

/-- Finite even geometric telescoping identity `(1 - x^2) * ∑_{k < m} x^(2k) = 1 - x^(2m)`. -/
lemma geom_even_telescope (x : Real) (m : Nat) :
    (1 - x ^ 2) * (∑ k ∈ Finset.range m, x ^ (2 * k)) = 1 - x ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : x ^ (2 * (n + 1)) = x ^ 2 * x ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    ring

/-- Universal finite-degree `atanh` polynomial lower bound on `Real.log ((1 + t) / (1 - t))`. -/
theorem artanh_sum_le_real_log {t : Real} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : Nat) :
    (∑ k ∈ Finset.range m, (2 : Real) * t ^ (2 * k + 1) / (2 * (k : Real) + 1)) ≤
      Real.log ((1 + t) / (1 - t)) := by
  rw [← intervalIntegral_artanh_kernel_eq_log ht0 ht1]
  have hpoly_int : IntervalIntegrable
      (fun x : Real => ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k))
      MeasureTheory.volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (continuous_id.pow (2 * k))
  have hkern_int : IntervalIntegrable
      (fun x : Real => (2 : Real) / (1 - x ^ 2)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
    intro x hx
    dsimp only [_root_.id]
    have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, ht1]
    linarith
  have hmono :
      (∫ x in (0 : Real)..t, ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) ≤
        (∫ x in (0 : Real)..t, (2 : Real) / (1 - x ^ 2)) := by
    apply intervalIntegral.integral_mono_on ht0 hpoly_int hkern_int
    intro x hx
    have hden_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht1]
    have htel := geom_even_telescope x m
    have hxm_nn : 0 ≤ x ^ (2 * m) := pow_nonneg hx.1 (2 * m)
    rw [le_div_iff₀' hden_pos]
    calc (1 - x ^ 2) * (∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k))
        = 2 * ((1 - x ^ 2) * (∑ k ∈ Finset.range m, x ^ (2 * k))) := by
            rw [← Finset.mul_sum]; ring
      _ = 2 * (1 - x ^ (2 * m)) := by rw [htel]
      _ ≤ 2 := by linarith
  have heval :
      (∫ x in (0 : Real)..t, ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) =
        ∑ k ∈ Finset.range m, (2 : Real) * t ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have h0 : (0 : Real) ^ (2 * k + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      rw [h0, sub_zero]
      push_cast
      ring
    · intro k _
      exact (continuous_const.mul (continuous_id.pow (2 * k))).intervalIntegrable 0 t
  linarith

/-- Universal finite-degree `atanh` polynomial + geometric-tail upper bound on `Real.log ((1 + t) / (1 - t))`. -/
theorem real_log_le_artanh_sum_add_tail {t : Real} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : Nat) :
    Real.log ((1 + t) / (1 - t)) ≤
      (∑ k ∈ Finset.range m, (2 : Real) * t ^ (2 * k + 1) / (2 * (k : Real) + 1)) +
        ((2 : Real) / (1 - t ^ 2)) * (t ^ (2 * m + 1) / (2 * (m : Real) + 1)) := by
  rw [← intervalIntegral_artanh_kernel_eq_log ht0 ht1]
  have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht0, ht1]
  have hkern_int : IntervalIntegrable
      (fun x : Real => (2 : Real) / (1 - x ^ 2)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
    intro x hx
    dsimp only [_root_.id]
    have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, ht1]
    linarith
  have hpoly_int : IntervalIntegrable
      (fun x : Real => ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k))
      MeasureTheory.volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro k _
    exact continuous_const.mul (continuous_id.pow (2 * k))
  have htail_int : IntervalIntegrable
      (fun x : Real => ((2 : Real) / (1 - t ^ 2)) * x ^ (2 * m))
      MeasureTheory.volume 0 t :=
    (continuous_const.mul (continuous_id.pow (2 * m))).intervalIntegrable 0 t
  have hmono :
      (∫ x in (0 : Real)..t, (2 : Real) / (1 - x ^ 2)) ≤
        (∫ x in (0 : Real)..t,
          (∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) +
            ((2 : Real) / (1 - t ^ 2)) * x ^ (2 * m)) := by
    apply intervalIntegral.integral_mono_on ht0 hkern_int (hpoly_int.add htail_int)
    intro x hx
    have hx_den_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht1]
    have hx_le_t2 : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have htel := geom_even_telescope x m
    have hsplit :
        (2 : Real) / (1 - x ^ 2) =
          (∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) +
            (2 * x ^ (2 * m)) / (1 - x ^ 2) := by
      rw [eq_comm, add_div' _ _ _ (ne_of_gt hx_den_pos)]
      apply div_eq_div_iff (ne_of_gt hx_den_pos) (ne_of_gt hx_den_pos) |>.mpr
      have hmul : (∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) * (1 - x ^ 2) =
          2 * ((1 - x ^ 2) * (∑ k ∈ Finset.range m, x ^ (2 * k))) := by
        rw [← Finset.mul_sum]; ring
      rw [hmul, htel]; ring
    rw [hsplit]
    have hxm_nn : 0 ≤ x ^ (2 * m) := pow_nonneg hx.1 (2 * m)
    have hrem : (2 * x ^ (2 * m)) / (1 - x ^ 2) ≤ ((2 : Real) / (1 - t ^ 2)) * x ^ (2 * m) := by
      have h1 : (2 : Real) / (1 - x ^ 2) ≤ (2 : Real) / (1 - t ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) ht2_pos hx_le_t2
      calc (2 * x ^ (2 * m)) / (1 - x ^ 2)
          = ((2 : Real) / (1 - x ^ 2)) * x ^ (2 * m) := by ring
        _ ≤ ((2 : Real) / (1 - t ^ 2)) * x ^ (2 * m) := mul_le_mul_of_nonneg_right h1 hxm_nn
    linarith
  rw [intervalIntegral.integral_add hpoly_int htail_int] at hmono
  have heval1 :
      (∫ x in (0 : Real)..t, ∑ k ∈ Finset.range m, (2 : Real) * x ^ (2 * k)) =
        ∑ k ∈ Finset.range m, (2 : Real) * t ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have h0 : (0 : Real) ^ (2 * k + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      rw [h0, sub_zero]; push_cast; ring
    · intro k _
      exact (continuous_const.mul (continuous_id.pow (2 * k))).intervalIntegrable 0 t
  have heval2 :
      (∫ x in (0 : Real)..t, ((2 : Real) / (1 - t ^ 2)) * x ^ (2 * m)) =
        ((2 : Real) / (1 - t ^ 2)) * (t ^ (2 * m + 1) / (2 * (m : Real) + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : Real) ^ (2 * m + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
    rw [h0, sub_zero]; push_cast; ring
  linarith

/-- Cast equivalence between `(List.range m).foldl` on `Rat` and `Finset.range m` sum on `Real`. -/
lemma rat_foldl_range_cast_real (f : Nat → Rat) (m : Nat) :
    (((List.range m).foldl (fun acc k => acc + f k) (0 : Rat) : Rat) : Real) =
      ∑ k ∈ Finset.range m, ((f k : Rat) : Real) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, Rat.cast_add, ih]

/-- Kernel-verified lower bound `((log11_5RatLo : Rat) : Real) ≤ Real.log (11 / 5)`. -/
theorem log11_5RatLo_le_real_log :
    ((log11_5RatLo : Rat) : Real) ≤ Real.log ((11 : Real) / 5) := by
  unfold log11_5RatLo
  rw [rat_foldl_range_cast_real]
  have hart := artanh_sum_le_real_log (t := (3 : Real) / 8) (by norm_num) (by norm_num) 12
  have harg : ((1 : Real) + 3 / 8) / (1 - 3 / 8) = (11 : Real) / 5 := by norm_num
  rw [harg] at hart
  have hsum_eq :
      (∑ k ∈ Finset.range 12,
        ((((2 * (3 ^ (2 * k + 1)) : Nat) : Rat) /
          ((((2 * k + 1) * (8 ^ (2 * k + 1)) : Nat) : Rat)) : Rat) : Real)) =
      ∑ k ∈ Finset.range 12, (2 : Real) * ((3 : Real) / 8) ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    rw [div_pow]
    have hd1 : (2 * (k : Real) + 1) ≠ 0 := by positivity
    have hd2 : ((8 : Real) ^ (2 * k + 1)) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  rw [hsum_eq]
  exact hart

/-- Kernel-verified upper bound `Real.log 2 ≤ ((log2RatHi : Rat) : Real)`. -/
theorem real_log_two_le_log2RatHi :
    Real.log 2 ≤ ((log2RatHi : Rat) : Real) := by
  unfold log2RatHi log2RatLo
  rw [Rat.cast_add, rat_foldl_range_cast_real]
  have hart := real_log_le_artanh_sum_add_tail (t := (1 : Real) / 3) (by norm_num) (by norm_num) 10
  have harg : ((1 : Real) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [harg] at hart
  have hsum_eq :
      (∑ k ∈ Finset.range 10,
        (((2 : Rat) / (((2 * k + 1 : Nat) : Rat) * ((3 ^ (2 * k + 1) : Nat) : Rat)) : Rat) : Real)) =
      ∑ k ∈ Finset.range 10, (2 : Real) * ((1 : Real) / 3) ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    rw [div_pow, one_pow]
    have hd1 : (2 * (k : Real) + 1) ≠ 0 := by positivity
    have hd2 : ((3 : Real) ^ (2 * k + 1)) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  have htail_eq :
      (((18 : Rat) / ((168 * (3 ^ 21) : Nat) : Rat) : Rat) : Real) =
        ((2 : Real) / (1 - ((1 : Real) / 3) ^ 2)) *
          (((1 : Real) / 3) ^ (2 * 10 + 1) / (2 * ((10 : Nat) : Real) + 1)) := by
    push_cast
    norm_num
  rw [hsum_eq, htail_eq]
  exact hart

/-- Genuine Mathlib Lebesgue integral for the `Ω = 2` semiprime constant `c_2(5 / 32)`. -/
noncomputable def c2ContEta532 : Real :=
  ∫ u in (5 / 32 : Real)..(1 / 2 : Real), (1 : Real) / (u * (1 - u))

/-- Exact evaluation `c2ContEta532 = Real.log (27 / 5)`. -/
theorem c2ContEta532_eq_real_log :
    c2ContEta532 = Real.log ((27 : Real) / 5) := by
  unfold c2ContEta532
  have hle : (5 / 32 : Real) ≤ 1 / 2 := by norm_num
  have hpf : ∀ u ∈ Set.uIcc (5 / 32 : Real) (1 / 2 : Real),
      (1 : Real) / (u * (1 - u)) = u⁻¹ + (1 - u)⁻¹ := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    field_simp [hu0, hu1]
  rw [intervalIntegral.integral_congr hpf]
  have hint1 : IntervalIntegrable (fun u : Real => u⁻¹) MeasureTheory.volume (5 / 32) (1 / 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hle
    apply ContinuousOn.inv₀ continuousOn_id
    intro u hu; dsimp only [_root_.id]; linarith [hu.1]
  have hint2 : IntervalIntegrable (fun u : Real => (1 - u)⁻¹) MeasureTheory.volume (5 / 32) (1 / 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hle
    apply ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
    intro u hu; dsimp only [_root_.id]; linarith [hu.2]
  rw [intervalIntegral.integral_add hint1 hint2]
  have hev1 : (∫ u in (5 / 32 : Real)..(1 / 2 : Real), u⁻¹) = Real.log ((16 : Real) / 5) := by
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hev2 : (∫ u in (5 / 32 : Real)..(1 / 2 : Real), (1 - u)⁻¹) = Real.log ((27 : Real) / 16) := by
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : Real => y⁻¹)
      (a := (5 / 32 : Real)) (b := (1 / 2 : Real)) (1 : Real)
    rw [hc, integral_inv_of_pos (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hev1, hev2, ← Real.log_mul (by norm_num) (by norm_num)]
  congr 1; norm_num

/-- Kernel-verified upper bound `c2ContEta532 ≤ ((c2Eta532RatUpper : Rat) : Real)`. -/
theorem c2ContEta532_le_c2Eta532RatUpper :
    c2ContEta532 ≤ ((c2Eta532RatUpper : Rat) : Real) := by
  rw [c2ContEta532_eq_real_log]
  have hsplit : ((27 : Real) / 5) = (2 * 2) * ((27 : Real) / 20) := by norm_num
  have hlog_split : Real.log ((27 : Real) / 5) =
      2 * Real.log 2 + Real.log ((27 : Real) / 20) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog_split]
  have hl2 := real_log_two_le_log2RatHi
  have hart := real_log_le_artanh_sum_add_tail (t := (7 : Real) / 47) (by norm_num) (by norm_num) 5
  have harg : ((1 : Real) + 7 / 47) / (1 - 7 / 47) = (27 : Real) / 20 := by norm_num
  rw [harg] at hart
  unfold c2Eta532RatUpper
  dsimp only []
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, rat_foldl_range_cast_real]
  have hsum_eq :
      (∑ k ∈ Finset.range 5,
        ((((2 * (7 ^ (2 * k + 1)) : Nat) : Rat) /
          ((((2 * k + 1) * (47 ^ (2 * k + 1)) : Nat) : Rat)) : Rat) : Real)) =
      ∑ k ∈ Finset.range 5, (2 : Real) * ((7 : Real) / 47) ^ (2 * k + 1) / (2 * (k : Real) + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    rw [div_pow]
    have hd1 : (2 * (k : Real) + 1) ≠ 0 := by positivity
    have hd2 : ((47 : Real) ^ (2 * k + 1)) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  have htail_eq :
      ((((2209 * (7 ^ 11) : Nat) : Rat) / ((11880 * (47 ^ 11) : Nat) : Rat) : Rat) : Real) =
        ((2 : Real) / (1 - ((7 : Real) / 47) ^ 2)) *
          (((7 : Real) / 47) ^ (2 * 5 + 1) / (2 * ((5 : Nat) : Real) + 1)) := by
    push_cast
    norm_num
  rw [hsum_eq, htail_eq]
  linarith

/-! ### Part 2: Full 2D/3D Iterated Convex Trapezoid Theorems, 4D Pentatope, & 5D Simplex `c_6(5/32)` -/

/-- Full 2D Iterated `intervalIntegral` 4-Vertex Convex Trapezoid Theorem (`Paper 4` Thm 1.2(3)(b)):
    On any interior rectangle `[a1, b1] × [a2, b2]` (`0 < a1 ≤ b1`, `0 < a2 ≤ b2`, `b1 + b2 < 1`),
    the 2-fold Lebesgue integral of `1 / (u1 * u2 * (1 - u1 - u2))` is bounded above by `((b1-a1)(b2-a2)/4)`
    times the sum over the 4 rectangle corners. -/
theorem iterated_2d_inv_prod_sum_le_four_vertex
    {a1 b1 a2 b2 : Real}
    (ha1 : 0 < a1) (hab1 : a1 ≤ b1) (ha2 : 0 < a2) (hab2 : a2 ≤ b2)
    (hsum : b1 + b2 < 1)
    (hIntOuter : IntervalIntegrable
      (fun u1 => ∫ u2 in a2..b2, (1 : Real) / (u1 * u2 * (1 - u1 - u2)))
      MeasureTheory.volume a1 b1) :
    (∫ u1 in a1..b1, (∫ u2 in a2..b2, (1 : Real) / (u1 * u2 * (1 - u1 - u2)))) ≤
      (((b1 - a1) * (b2 - a2)) / 4) *
        ((1 : Real) / (a1 * a2 * (1 - a1 - a2)) +
         (1 : Real) / (b1 * a2 * (1 - b1 - a2)) +
         (1 : Real) / (a1 * b2 * (1 - a1 - b2)) +
         (1 : Real) / (b1 * b2 * (1 - b1 - b2))) := by
  have hb1_a2 : b1 < 1 - a2 := by linarith
  have hb1_b2 : b1 < 1 - b2 := by linarith
  have hg1_int : IntervalIntegrable
      (fun u1 : Real => ((1 : Real) / a2) * ((1 : Real) / (u1 * ((1 - a2) - u1))))
      MeasureTheory.volume a1 b1 :=
    (intervalIntegrable_inv_prod_sum ha1 hab1 hb1_a2).const_mul _
  have hg2_int : IntervalIntegrable
      (fun u1 : Real => ((1 : Real) / b2) * ((1 : Real) / (u1 * ((1 - b2) - u1))))
      MeasureTheory.volume a1 b1 :=
    (intervalIntegrable_inv_prod_sum ha1 hab1 hb1_b2).const_mul _
  have hrhs_int : IntervalIntegrable
      (fun u1 : Real =>
        ((b2 - a2) / 2) *
          (((1 : Real) / a2) * ((1 : Real) / (u1 * ((1 - a2) - u1))) +
           ((1 : Real) / b2) * ((1 : Real) / (u1 * ((1 - b2) - u1)))))
      MeasureTheory.volume a1 b1 :=
    (hg1_int.add hg2_int).const_mul _
  have hmono := intervalIntegral.integral_mono_on hab1 hIntOuter hrhs_int (fun u1 hu1 => by
    have hin := inner_integral_2d_inv_prod_sum_le ha1 ha2 hab2 hsum hu1
    have hrew1 : (1 : Real) / (u1 * a2 * (1 - u1 - a2)) =
        ((1 : Real) / a2) * ((1 : Real) / (u1 * ((1 - a2) - u1))) := by
      rw [one_div_mul_one_div]; congr 1; ring
    have hrew2 : (1 : Real) / (u1 * b2 * (1 - u1 - b2)) =
        ((1 : Real) / b2) * ((1 : Real) / (u1 * ((1 - b2) - u1))) := by
      rw [one_div_mul_one_div]; congr 1; ring
    rw [hrew1, hrew2] at hin
    exact hin)
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hg1_int hg2_int,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
  have ht1 := intervalIntegral_inv_prod_sum_le_trapezoid ha1 hab1 hb1_a2
  have ht2 := intervalIntegral_inv_prod_sum_le_trapezoid ha1 hab1 hb1_b2
  have hb2 : 0 < b2 := lt_of_lt_of_le ha2 hab2
  have h1_le := mul_le_mul_of_nonneg_left ht1 (div_nonneg zero_le_one (le_of_lt ha2))
  have h2_le := mul_le_mul_of_nonneg_left ht2 (div_nonneg zero_le_one (le_of_lt hb2))
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le)
    (div_nonneg (sub_nonneg.mpr hab2) (by norm_num : (0 : Real) ≤ 2))
  have halg :
      ((b2 - a2) / 2) *
        (((1 : Real) / a2) * (((b1 - a1) / 2) *
            ((1 : Real) / (a1 * ((1 - a2) - a1)) + (1 : Real) / (b1 * ((1 - a2) - b1)))) +
         ((1 : Real) / b2) * (((b1 - a1) / 2) *
            ((1 : Real) / (a1 * ((1 - b2) - a1)) + (1 : Real) / (b1 * ((1 - b2) - b1))))) =
      (((b1 - a1) * (b2 - a2)) / 4) *
        ((1 : Real) / (a1 * a2 * (1 - a1 - a2)) +
         (1 : Real) / (b1 * a2 * (1 - b1 - a2)) +
         (1 : Real) / (a1 * b2 * (1 - a1 - b2)) +
         (1 : Real) / (b1 * b2 * (1 - b1 - b2))) := by
    have e1 : ((1 : Real) / a2) * ((1 : Real) / (a1 * ((1 - a2) - a1))) =
        (1 : Real) / (a1 * a2 * (1 - a1 - a2)) := by rw [one_div_mul_one_div]; congr 1; ring
    have e2 : ((1 : Real) / a2) * ((1 : Real) / (b1 * ((1 - a2) - b1))) =
        (1 : Real) / (b1 * a2 * (1 - b1 - a2)) := by rw [one_div_mul_one_div]; congr 1; ring
    have e3 : ((1 : Real) / b2) * ((1 : Real) / (a1 * ((1 - b2) - a1))) =
        (1 : Real) / (a1 * b2 * (1 - a1 - b2)) := by rw [one_div_mul_one_div]; congr 1; ring
    have e4 : ((1 : Real) / b2) * ((1 : Real) / (b1 * ((1 - b2) - b1))) =
        (1 : Real) / (b1 * b2 * (1 - b1 - b2)) := by rw [one_div_mul_one_div]; congr 1; ring
    calc ((b2 - a2) / 2) *
          (((1 : Real) / a2) * (((b1 - a1) / 2) *
              ((1 : Real) / (a1 * ((1 - a2) - a1)) + (1 : Real) / (b1 * ((1 - a2) - b1)))) +
           ((1 : Real) / b2) * (((b1 - a1) / 2) *
              ((1 : Real) / (a1 * ((1 - b2) - a1)) + (1 : Real) / (b1 * ((1 - b2) - b1)))))
        = (((b1 - a1) * (b2 - a2)) / 4) *
            (((1 : Real) / a2) * ((1 : Real) / (a1 * ((1 - a2) - a1))) +
             ((1 : Real) / a2) * ((1 : Real) / (b1 * ((1 - a2) - b1))) +
             ((1 : Real) / b2) * ((1 : Real) / (a1 * ((1 - b2) - a1))) +
             ((1 : Real) / b2) * ((1 : Real) / (b1 * ((1 - b2) - b1)))) := by ring
      _ = _ := by rw [e1, e2, e3, e4]
  linarith

/-- Rescaled 2D 4-vertex helper for fixed third coordinate `c` (`0 < c`, `b1 + b2 + c < 1`). -/
lemma iterated_2d_shifted_inv_prod_le_four_vertex
    {a1 b1 a2 b2 c : Real}
    (ha1 : 0 < a1) (hab1 : a1 ≤ b1) (ha2 : 0 < a2) (hab2 : a2 ≤ b2) (hc : 0 < c)
    (hsum : b1 + b2 + c < 1) :
    (∫ u1 in a1..b1,
      ((b2 - a2) / 2) *
        ((1 : Real) / (u1 * a2 * c * (1 - u1 - a2 - c)) +
         (1 : Real) / (u1 * b2 * c * (1 - u1 - b2 - c)))) ≤
      (((b1 - a1) * (b2 - a2)) / 4) *
        ((1 : Real) / (a1 * a2 * c * (1 - a1 - a2 - c)) +
         (1 : Real) / (b1 * a2 * c * (1 - b1 - a2 - c)) +
         (1 : Real) / (a1 * b2 * c * (1 - a1 - b2 - c)) +
         (1 : Real) / (b1 * b2 * c * (1 - b1 - b2 - c))) := by
  have hb1_a : b1 < (1 - a2 - c) := by linarith
  have hb1_b : b1 < (1 - b2 - c) := by linarith
  have hi1 : IntervalIntegrable
      (fun u1 : Real => ((1 : Real) / (a2 * c)) * ((1 : Real) / (u1 * ((1 - a2 - c) - u1))))
      MeasureTheory.volume a1 b1 :=
    (intervalIntegrable_inv_prod_sum ha1 hab1 hb1_a).const_mul _
  have hi2 : IntervalIntegrable
      (fun u1 : Real => ((1 : Real) / (b2 * c)) * ((1 : Real) / (u1 * ((1 - b2 - c) - u1))))
      MeasureTheory.volume a1 b1 :=
    (intervalIntegrable_inv_prod_sum ha1 hab1 hb1_b).const_mul _
  have hfun :
      (fun u1 : Real =>
        ((b2 - a2) / 2) *
          ((1 : Real) / (u1 * a2 * c * (1 - u1 - a2 - c)) +
           (1 : Real) / (u1 * b2 * c * (1 - u1 - b2 - c)))) =
      (fun u1 : Real =>
        ((b2 - a2) / 2) *
          (((1 : Real) / (a2 * c)) * ((1 : Real) / (u1 * ((1 - a2 - c) - u1))) +
           ((1 : Real) / (b2 * c)) * ((1 : Real) / (u1 * ((1 - b2 - c) - u1))))) := by
    funext u1
    have r1 : ((1 : Real) / (a2 * c)) * ((1 : Real) / (u1 * ((1 - a2 - c) - u1))) =
        (1 : Real) / (u1 * a2 * c * (1 - u1 - a2 - c)) := by rw [one_div_mul_one_div]; congr 1; ring
    have r2 : ((1 : Real) / (b2 * c)) * ((1 : Real) / (u1 * ((1 - b2 - c) - u1))) =
        (1 : Real) / (u1 * b2 * c * (1 - u1 - b2 - c)) := by rw [one_div_mul_one_div]; congr 1; ring
    rw [r1, r2]
  rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have ht1 := intervalIntegral_inv_prod_sum_le_trapezoid ha1 hab1 hb1_a
  have ht2 := intervalIntegral_inv_prod_sum_le_trapezoid ha1 hab1 hb1_b
  have hb2 : 0 < b2 := lt_of_lt_of_le ha2 hab2
  have hm1 := mul_le_mul_of_nonneg_left ht1 (div_nonneg zero_le_one (le_of_lt (mul_pos ha2 hc)))
  have hm2 := mul_le_mul_of_nonneg_left ht2 (div_nonneg zero_le_one (le_of_lt (mul_pos hb2 hc)))
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2)
    (div_nonneg (sub_nonneg.mpr hab2) (by norm_num : (0 : Real) ≤ 2))
  have e1 : ((1 : Real) / (a2 * c)) * ((1 : Real) / (a1 * ((1 - a2 - c) - a1))) =
      (1 : Real) / (a1 * a2 * c * (1 - a1 - a2 - c)) := by rw [one_div_mul_one_div]; congr 1; ring
  have e2 : ((1 : Real) / (a2 * c)) * ((1 : Real) / (b1 * ((1 - a2 - c) - b1))) =
      (1 : Real) / (b1 * a2 * c * (1 - b1 - a2 - c)) := by rw [one_div_mul_one_div]; congr 1; ring
  have e3 : ((1 : Real) / (b2 * c)) * ((1 : Real) / (a1 * ((1 - b2 - c) - a1))) =
      (1 : Real) / (a1 * b2 * c * (1 - a1 - b2 - c)) := by rw [one_div_mul_one_div]; congr 1; ring
  have e4 : ((1 : Real) / (b2 * c)) * ((1 : Real) / (b1 * ((1 - b2 - c) - b1))) =
      (1 : Real) / (b1 * b2 * c * (1 - b1 - b2 - c)) := by rw [one_div_mul_one_div]; congr 1; ring
  have halg :
      ((b2 - a2) / 2) *
        (((1 : Real) / (a2 * c)) * (((b1 - a1) / 2) *
            ((1 : Real) / (a1 * ((1 - a2 - c) - a1)) + (1 : Real) / (b1 * ((1 - a2 - c) - b1)))) +
         ((1 : Real) / (b2 * c)) * (((b1 - a1) / 2) *
            ((1 : Real) / (a1 * ((1 - b2 - c) - a1)) + (1 : Real) / (b1 * ((1 - b2 - c) - b1))))) =
      (((b1 - a1) * (b2 - a2)) / 4) *
        ((1 : Real) / (a1 * a2 * c * (1 - a1 - a2 - c)) +
         (1 : Real) / (b1 * a2 * c * (1 - b1 - a2 - c)) +
         (1 : Real) / (a1 * b2 * c * (1 - a1 - b2 - c)) +
         (1 : Real) / (b1 * b2 * c * (1 - b1 - b2 - c))) := by
    calc ((b2 - a2) / 2) *
          (((1 : Real) / (a2 * c)) * (((b1 - a1) / 2) *
              ((1 : Real) / (a1 * ((1 - a2 - c) - a1)) + (1 : Real) / (b1 * ((1 - a2 - c) - b1)))) +
           ((1 : Real) / (b2 * c)) * (((b1 - a1) / 2) *
              ((1 : Real) / (a1 * ((1 - b2 - c) - a1)) + (1 : Real) / (b1 * ((1 - b2 - c) - b1)))))
        = (((b1 - a1) * (b2 - a2)) / 4) *
            (((1 : Real) / (a2 * c)) * ((1 : Real) / (a1 * ((1 - a2 - c) - a1))) +
             ((1 : Real) / (a2 * c)) * ((1 : Real) / (b1 * ((1 - a2 - c) - b1))) +
             ((1 : Real) / (b2 * c)) * ((1 : Real) / (a1 * ((1 - b2 - c) - a1))) +
             ((1 : Real) / (b2 * c)) * ((1 : Real) / (b1 * ((1 - b2 - c) - b1)))) := by ring
      _ = _ := by rw [e1, e2, e3, e4]
  linarith

/-- Full 3D Iterated `intervalIntegral` 8-Vertex Convex Trapezoid Theorem (`Paper 4` Thm 1.2(3)(b)):
    Justifies the exact 8-corner interior cell formula in `c4CellRatEta532` and `c4CellRatEta320`. -/
theorem iterated_3d_inv_prod_sum_le_eight_vertex
    {a1 b1 a2 b2 a3 b3 : Real}
    (ha1 : 0 < a1) (hab1 : a1 ≤ b1)
    (ha2 : 0 < a2) (hab2 : a2 ≤ b2)
    (ha3 : 0 < a3) (hab3 : a3 ≤ b3)
    (hsum : b1 + b2 + b3 < 1)
    (hInt2 : ∀ u1 ∈ Set.Icc a1 b1,
      IntervalIntegrable
        (fun u2 => ∫ u3 in a3..b3, (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3)))
        MeasureTheory.volume a2 b2)
    (hInt1 : IntervalIntegrable
      (fun u1 => ∫ u2 in a2..b2, (∫ u3 in a3..b3, (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3))))
      MeasureTheory.volume a1 b1) :
    (∫ u1 in a1..b1, (∫ u2 in a2..b2, (∫ u3 in a3..b3,
      (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3))))) ≤
      (((b1 - a1) * (b2 - a2) * (b3 - a3)) / 8) *
        ((1 : Real) / (a1 * a2 * a3 * (1 - a1 - a2 - a3)) +
         (1 : Real) / (b1 * a2 * a3 * (1 - b1 - a2 - a3)) +
         (1 : Real) / (a1 * b2 * a3 * (1 - a1 - b2 - a3)) +
         (1 : Real) / (b1 * b2 * a3 * (1 - b1 - b2 - a3)) +
         (1 : Real) / (a1 * a2 * b3 * (1 - a1 - a2 - b3)) +
         (1 : Real) / (b1 * a2 * b3 * (1 - b1 - a2 - b3)) +
         (1 : Real) / (a1 * b2 * b3 * (1 - a1 - b2 - b3)) +
         (1 : Real) / (b1 * b2 * b3 * (1 - b1 - b2 - b3))) := by
  have hsum_a3 : b1 + b2 + a3 < 1 := by linarith
  have hStep2 : ∀ u1 ∈ Set.Icc a1 b1,
      (∫ u2 in a2..b2, (∫ u3 in a3..b3, (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3)))) ≤
        ((b3 - a3) / 2) *
          (((b2 - a2) / 2) *
            ((1 : Real) / (u1 * a2 * a3 * (1 - u1 - a2 - a3)) +
             (1 : Real) / (u1 * b2 * a3 * (1 - u1 - b2 - a3))) +
           ((b2 - a2) / 2) *
            ((1 : Real) / (u1 * a2 * b3 * (1 - u1 - a2 - b3)) +
             (1 : Real) / (u1 * b2 * b3 * (1 - u1 - b2 - b3)))) := by
    intro u1 hu1
    have hu1_pos : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
    have hb2_a3 : b2 < 1 - u1 - a3 := by linarith [hu1.2, hsum_a3]
    have hb2_b3 : b2 < 1 - u1 - b3 := by linarith [hu1.2, hsum]
    have hi_a3 : IntervalIntegrable
        (fun u2 : Real => ((1 : Real) / (u1 * a3)) * ((1 : Real) / (u2 * ((1 - u1 - a3) - u2))))
        MeasureTheory.volume a2 b2 :=
      (intervalIntegrable_inv_prod_sum ha2 hab2 hb2_a3).const_mul _
    have hi_b3 : IntervalIntegrable
        (fun u2 : Real => ((1 : Real) / (u1 * b3)) * ((1 : Real) / (u2 * ((1 - u1 - b3) - u2))))
        MeasureTheory.volume a2 b2 :=
      (intervalIntegrable_inv_prod_sum ha2 hab2 hb2_b3).const_mul _
    have hm := intervalIntegral.integral_mono_on hab2 (hInt2 u1 hu1)
      ((hi_a3.add hi_b3).const_mul ((b3 - a3) / 2)) (fun u2 hu2 => by
        have hin := inner_integral_3d_inv_prod_sum_le ha1 ha2 ha3 hab3 hsum hu1 hu2
        have r1 : (1 : Real) / (u1 * u2 * a3 * (1 - u1 - u2 - a3)) =
            ((1 : Real) / (u1 * a3)) * ((1 : Real) / (u2 * ((1 - u1 - a3) - u2))) := by
          rw [one_div_mul_one_div]; congr 1; ring
        have r2 : (1 : Real) / (u1 * u2 * b3 * (1 - u1 - u2 - b3)) =
            ((1 : Real) / (u1 * b3)) * ((1 : Real) / (u2 * ((1 - u1 - b3) - u2))) := by
          rw [one_div_mul_one_div]; congr 1; ring
        rw [r1, r2] at hin; exact hin)
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi_a3 hi_b3,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hm
    have ht_a3 := intervalIntegral_inv_prod_sum_le_trapezoid ha2 hab2 hb2_a3
    have ht_b3 := intervalIntegral_inv_prod_sum_le_trapezoid ha2 hab2 hb2_b3
    have hb3 : 0 < b3 := lt_of_lt_of_le ha3 hab3
    have hma := mul_le_mul_of_nonneg_left ht_a3
      (div_nonneg zero_le_one (le_of_lt (mul_pos hu1_pos ha3)))
    have hmb := mul_le_mul_of_nonneg_left ht_b3
      (div_nonneg zero_le_one (le_of_lt (mul_pos hu1_pos hb3)))
    have hcb := mul_le_mul_of_nonneg_left (add_le_add hma hmb)
      (div_nonneg (sub_nonneg.mpr hab3) (by norm_num : (0 : Real) ≤ 2))
    have ea1 : ((1 : Real) / (u1 * a3)) * ((1 : Real) / (a2 * ((1 - u1 - a3) - a2))) =
        (1 : Real) / (u1 * a2 * a3 * (1 - u1 - a2 - a3)) := by rw [one_div_mul_one_div]; congr 1; ring
    have ea2 : ((1 : Real) / (u1 * a3)) * ((1 : Real) / (b2 * ((1 - u1 - a3) - b2))) =
        (1 : Real) / (u1 * b2 * a3 * (1 - u1 - b2 - a3)) := by rw [one_div_mul_one_div]; congr 1; ring
    have eb1 : ((1 : Real) / (u1 * b3)) * ((1 : Real) / (a2 * ((1 - u1 - b3) - a2))) =
        (1 : Real) / (u1 * a2 * b3 * (1 - u1 - a2 - b3)) := by rw [one_div_mul_one_div]; congr 1; ring
    have eb2 : ((1 : Real) / (u1 * b3)) * ((1 : Real) / (b2 * ((1 - u1 - b3) - b2))) =
        (1 : Real) / (u1 * b2 * b3 * (1 - u1 - b2 - b3)) := by rw [one_div_mul_one_div]; congr 1; ring
    have heqR :
        ((b3 - a3) / 2) *
          (((1 : Real) / (u1 * a3)) * (((b2 - a2) / 2) *
              ((1 : Real) / (a2 * ((1 - u1 - a3) - a2)) + (1 : Real) / (b2 * ((1 - u1 - a3) - b2)))) +
           ((1 : Real) / (u1 * b3)) * (((b2 - a2) / 2) *
              ((1 : Real) / (a2 * ((1 - u1 - b3) - a2)) + (1 : Real) / (b2 * ((1 - u1 - b3) - b2))))) =
        ((b3 - a3) / 2) *
          (((b2 - a2) / 2) *
            ((1 : Real) / (u1 * a2 * a3 * (1 - u1 - a2 - a3)) +
             (1 : Real) / (u1 * b2 * a3 * (1 - u1 - b2 - a3))) +
           ((b2 - a2) / 2) *
            ((1 : Real) / (u1 * a2 * b3 * (1 - u1 - a2 - b3)) +
             (1 : Real) / (u1 * b2 * b3 * (1 - u1 - b2 - b3)))) := by
      calc ((b3 - a3) / 2) *
            (((1 : Real) / (u1 * a3)) * (((b2 - a2) / 2) *
                ((1 : Real) / (a2 * ((1 - u1 - a3) - a2)) + (1 : Real) / (b2 * ((1 - u1 - a3) - b2)))) +
             ((1 : Real) / (u1 * b3)) * (((b2 - a2) / 2) *
                ((1 : Real) / (a2 * ((1 - u1 - b3) - a2)) + (1 : Real) / (b2 * ((1 - u1 - b3) - b2)))))
          = ((b3 - a3) / 2) *
              (((b2 - a2) / 2) *
                (((1 : Real) / (u1 * a3)) * ((1 : Real) / (a2 * ((1 - u1 - a3) - a2))) +
                 ((1 : Real) / (u1 * a3)) * ((1 : Real) / (b2 * ((1 - u1 - a3) - b2)))) +
               ((b2 - a2) / 2) *
                (((1 : Real) / (u1 * b3)) * ((1 : Real) / (a2 * ((1 - u1 - b3) - a2))) +
                 ((1 : Real) / (u1 * b3)) * ((1 : Real) / (b2 * ((1 - u1 - b3) - b2))))) := by ring
        _ = _ := by rw [ea1, ea2, eb1, eb2]
    linarith
  have hIntA : IntervalIntegrable
      (fun u1 : Real =>
        ((b2 - a2) / 2) *
          ((1 : Real) / (u1 * a2 * a3 * (1 - u1 - a2 - a3)) +
           (1 : Real) / (u1 * b2 * a3 * (1 - u1 - b2 - a3))))
      MeasureTheory.volume a1 b1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab1
    apply continuousOn_const.mul
    apply ContinuousOn.add
    · apply continuousOn_const.div
      · exact ((continuousOn_id.mul continuousOn_const).mul continuousOn_const).mul
          (continuousOn_const.sub continuousOn_id |>.sub continuousOn_const |>.sub continuousOn_const)
      · intro u1 hu1; dsimp only [_root_.id]
        have hp1 : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
        have hp4 : 0 < 1 - u1 - a2 - a3 := by linarith [hu1.2, hab2, hsum_a3]
        exact ne_of_gt (mul_pos (mul_pos (mul_pos hp1 ha2) ha3) hp4)
    · apply continuousOn_const.div
      · exact ((continuousOn_id.mul continuousOn_const).mul continuousOn_const).mul
          (continuousOn_const.sub continuousOn_id |>.sub continuousOn_const |>.sub continuousOn_const)
      · intro u1 hu1; dsimp only [_root_.id]
        have hp1 : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
        have hb2p : 0 < b2 := lt_of_lt_of_le ha2 hab2
        have hp4 : 0 < 1 - u1 - b2 - a3 := by linarith [hu1.2, hsum_a3]
        exact ne_of_gt (mul_pos (mul_pos (mul_pos hp1 hb2p) ha3) hp4)
  have hIntB : IntervalIntegrable
      (fun u1 : Real =>
        ((b2 - a2) / 2) *
          ((1 : Real) / (u1 * a2 * b3 * (1 - u1 - a2 - b3)) +
           (1 : Real) / (u1 * b2 * b3 * (1 - u1 - b2 - b3))))
      MeasureTheory.volume a1 b1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab1
    apply continuousOn_const.mul
    apply ContinuousOn.add
    · apply continuousOn_const.div
      · exact ((continuousOn_id.mul continuousOn_const).mul continuousOn_const).mul
          (continuousOn_const.sub continuousOn_id |>.sub continuousOn_const |>.sub continuousOn_const)
      · intro u1 hu1; dsimp only [_root_.id]
        have hp1 : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
        have hb3p : 0 < b3 := lt_of_lt_of_le ha3 hab3
        have hp4 : 0 < 1 - u1 - a2 - b3 := by linarith [hu1.2, hab2, hsum]
        exact ne_of_gt (mul_pos (mul_pos (mul_pos hp1 ha2) hb3p) hp4)
    · apply continuousOn_const.div
      · exact ((continuousOn_id.mul continuousOn_const).mul continuousOn_const).mul
          (continuousOn_const.sub continuousOn_id |>.sub continuousOn_const |>.sub continuousOn_const)
      · intro u1 hu1; dsimp only [_root_.id]
        have hp1 : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
        have hb2p : 0 < b2 := lt_of_lt_of_le ha2 hab2
        have hb3p : 0 < b3 := lt_of_lt_of_le ha3 hab3
        have hp4 : 0 < 1 - u1 - b2 - b3 := by linarith [hu1.2, hsum]
        exact ne_of_gt (mul_pos (mul_pos (mul_pos hp1 hb2p) hb3p) hp4)
  have ho := intervalIntegral.integral_mono_on hab1 hInt1
    ((hIntA.add hIntB).const_mul ((b3 - a3) / 2)) hStep2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIntA hIntB] at ho
  have h2dA := iterated_2d_shifted_inv_prod_le_four_vertex ha1 hab1 ha2 hab2 ha3 hsum_a3
  have h2dB := iterated_2d_shifted_inv_prod_le_four_vertex ha1 hab1 ha2 hab2
    (lt_of_lt_of_le ha3 hab3) hsum
  have hfin := mul_le_mul_of_nonneg_left (add_le_add h2dA h2dB)
    (div_nonneg (sub_nonneg.mpr hab3) (by norm_num : (0 : Real) ≤ 2))
  linarith

/-- Exact 4D Iterated `intervalIntegral` Upper Bound on Diagonal Simplex Pentatopes
    (`i1 = i2 ∧ i2 = i3 ∧ i3 = i4` branch of `c5CellRatEta532`):
    bounded by `(U - a)^4 / (24 * a^4 * V5)`. -/
theorem intervalIntegral_4d_diagonal_pentatope_le
    {a U V5 : Real} (f : Real → Real → Real → Real → Real)
    (haU : a ≤ U)
    (hInt4 : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U, ∀ u3 ∈ Set.Icc u2 U,
      IntervalIntegrable (f u1 u2 u3) MeasureTheory.volume u3 U)
    (hInt3 : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U,
      IntervalIntegrable (fun u3 => ∫ u4 in u3..U, f u1 u2 u3 u4) MeasureTheory.volume u2 U)
    (hInt2 : ∀ u1 ∈ Set.Icc a U,
      IntervalIntegrable (fun u2 => ∫ u3 in u2..U, (∫ u4 in u3..U, f u1 u2 u3 u4))
        MeasureTheory.volume u1 U)
    (hInt1 : IntervalIntegrable
      (fun u1 => ∫ u2 in u1..U, (∫ u3 in u2..U, (∫ u4 in u3..U, f u1 u2 u3 u4)))
      MeasureTheory.volume a U)
    (hbound : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U, ∀ u3 ∈ Set.Icc u2 U, ∀ u4 ∈ Set.Icc u3 U,
      f u1 u2 u3 u4 ≤ (1 : Real) / (a * a * a * a * V5)) :
    (∫ u1 in a..U, (∫ u2 in u1..U, (∫ u3 in u2..U, (∫ u4 in u3..U, f u1 u2 u3 u4)))) ≤
      (U - a) ^ 4 / (24 * a * a * a * a * V5) := by
  let C : Real := (1 : Real) / (a * a * a * a * V5)
  have h4 : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U, ∀ u3 ∈ Set.Icc u2 U,
      (∫ u4 in u3..U, f u1 u2 u3 u4) ≤ C * (U - u3) := by
    intro u1 hu1 u2 hu2 u3 hu3
    have hm := intervalIntegral.integral_mono_on hu3.2 (hInt4 u1 hu1 u2 hu2 u3 hu3)
      (continuous_const.intervalIntegrable u3 U) (fun u4 hu4 => hbound u1 hu1 u2 hu2 u3 hu3 u4 hu4)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have h3 : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U,
      (∫ u3 in u2..U, (∫ u4 in u3..U, f u1 u2 u3 u4)) ≤ (C / 2) * (U - u2) ^ 2 := by
    intro u1 hu1 u2 hu2
    have hr : IntervalIntegrable (fun u3 : Real => C * (U - u3)) MeasureTheory.volume u2 U :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable u2 U
    have hm := intervalIntegral.integral_mono_on hu2.2 (hInt3 u1 hu1 u2 hu2) hr (h4 u1 hu1 u2 hu2)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_eq_half_sq] at hm
    linarith
  have h2 : ∀ u1 ∈ Set.Icc a U,
      (∫ u2 in u1..U, (∫ u3 in u2..U, (∫ u4 in u3..U, f u1 u2 u3 u4))) ≤
        (C / 6) * (U - u1) ^ 3 := by
    intro u1 hu1
    have hr : IntervalIntegrable (fun u2 : Real => (C / 2) * (U - u2) ^ 2) MeasureTheory.volume u1 U :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable u1 U
    have hm := intervalIntegral.integral_mono_on hu1.2 (hInt2 u1 hu1) hr (h3 u1 hu1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_sq_eq_third_cube] at hm
    linarith
  have hr1 : IntervalIntegrable (fun u1 : Real => (C / 6) * (U - u1) ^ 3) MeasureTheory.volume a U :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).intervalIntegrable a U
  have ho := intervalIntegral.integral_mono_on haU hInt1 hr1 h2
  rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_pow_eq a U 3] at ho
  have halg : (C / 6) * ((U - a) ^ (3 + 1) / ((3 : Real) + 1)) =
      (U - a) ^ 4 / (24 * a * a * a * a * V5) := by
    dsimp [C]
    have h24 : 24 * a * a * a * a * V5 = 24 * (a * a * a * a * V5) := by ring
    rw [h24, ← div_div]
    norm_num
    ring
  linarith

/-- Pointwise 5D simplex integrand upper bound on `Δ_6(5 / 32)`:
    at every point `5/32 ≤ u1 ≤ u2 ≤ u3 ≤ u4 ≤ u5` with `u1 + u2 + u3 + u4 + 2 * u5 ≤ 1`,
    one has `1 / 6 ≤ 1 - u1 - u2 - u3 - u4 - u5` and
    `1 / (u1 * u2 * u3 * u4 * u5 * (1 - u1 - u2 - u3 - u4 - u5)) ≤ 1 / ((5/32)^5 * (1/6))`. -/
theorem pointwise_c6_simplex_eta532_integrand_le
    {u1 u2 u3 u4 u5 : Real}
    (h1 : (5 / 32 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3)
    (h34 : u3 ≤ u4) (h45 : u4 ≤ u5) (hsimp : u1 + u2 + u3 + u4 + 2 * u5 ≤ 1) :
    (1 / 6 : Real) ≤ 1 - u1 - u2 - u3 - u4 - u5 ∧
    (1 : Real) / (u1 * u2 * u3 * u4 * u5 * (1 - u1 - u2 - u3 - u4 - u5)) ≤
      (1 : Real) / (((5 / 32 : Real) ^ 5) * (1 / 6)) := by
  have hu6 : (1 / 6 : Real) ≤ 1 - u1 - u2 - u3 - u4 - u5 := by linarith
  refine ⟨hu6, ?_⟩
  have h2 : (5 / 32 : Real) ≤ u2 := le_trans h1 h12
  have h3 : (5 / 32 : Real) ≤ u3 := le_trans h2 h23
  have h4 : (5 / 32 : Real) ≤ u4 := le_trans h3 h34
  have h5 : (5 / 32 : Real) ≤ u5 := le_trans h4 h45
  have hp0 : (0 : Real) < (5 / 32 : Real) := by norm_num
  have hp_nn : (0 : Real) ≤ (5 / 32 : Real) := le_of_lt hp0
  have m2 : (5 / 32 : Real) ^ 2 ≤ u1 * u2 := by
    calc (5 / 32 : Real) ^ 2 = (5 / 32) * (5 / 32) := sq _
      _ ≤ u1 * u2 := mul_le_mul h1 h2 hp_nn (le_trans hp_nn h1)
  have m3 : (5 / 32 : Real) ^ 3 ≤ u1 * u2 * u3 := by
    calc (5 / 32 : Real) ^ 3 = (5 / 32) ^ 2 * (5 / 32) := by ring
      _ ≤ (u1 * u2) * u3 := mul_le_mul m2 h3 hp_nn (le_trans (by positivity) m2)
  have m4 : (5 / 32 : Real) ^ 4 ≤ u1 * u2 * u3 * u4 := by
    calc (5 / 32 : Real) ^ 4 = (5 / 32) ^ 3 * (5 / 32) := by ring
      _ ≤ (u1 * u2 * u3) * u4 := mul_le_mul m3 h4 hp_nn (le_trans (by positivity) m3)
  have m5 : (5 / 32 : Real) ^ 5 ≤ u1 * u2 * u3 * u4 * u5 := by
    calc (5 / 32 : Real) ^ 5 = (5 / 32) ^ 4 * (5 / 32) := by ring
      _ ≤ (u1 * u2 * u3 * u4) * u5 := mul_le_mul m4 h5 hp_nn (le_trans (by positivity) m4)
  have m6 : ((5 / 32 : Real) ^ 5) * (1 / 6) ≤
      u1 * u2 * u3 * u4 * u5 * (1 - u1 - u2 - u3 - u4 - u5) :=
    mul_le_mul m5 hu6 (by norm_num) (le_trans (by positivity) m5)
  exact one_div_le_one_div_of_le (by norm_num) m6

/-- Exact 5-Fold Nested Lebesgue `intervalIntegral` Evaluation of the `Δ_6(5 / 32)` Majorant:
    Proves unconditionally with zero extra hypotheses that the 5D iterated Lebesgue integral of the
    box majorant `1 / ((5/32)^5 * (1/6))` over `Δ_6(5 / 32)` equals `c6Eta532RatUpper = 1 / 1406250`. -/
theorem c6ContEta532_majorant_eq_c6Eta532RatUpper :
    (∫ u1 in (5 / 32 : Real)..(1 / 6 : Real),
      (∫ u2 in u1..((1 - u1) / 5),
        (∫ u3 in u2..((1 - u1 - u2) / 4),
          (∫ u4 in u3..((1 - u1 - u2 - u3) / 3),
            (∫ _u5 in u4..((1 - u1 - u2 - u3 - u4) / 2),
              (1 : Real) / (((5 / 32 : Real) ^ 5) * (1 / 6))))))) =
      ((c6Eta532RatUpper : Rat) : Real) := by
  let M : Real := (1 : Real) / (((5 / 32 : Real) ^ 5) * (1 / 6))
  have step5 : ∀ u1 u2 u3 u4 : Real,
      (∫ _u5 in u4..((1 - u1 - u2 - u3 - u4) / 2), M) =
        ((3 : Real) / 2 * M) * (((1 - u1 - u2 - u3) / 3 - u4) ^ 1) := by
    intro u1 u2 u3 u4
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [step5]
  have step4 : ∀ u1 u2 u3 : Real,
      (∫ u4 in u3..((1 - u1 - u2 - u3) / 3),
        ((3 : Real) / 2 * M) * (((1 - u1 - u2 - u3) / 3 - u4) ^ 1)) =
      ((4 : Real) / 3 * M) * (((1 - u1 - u2) / 4 - u3) ^ 2) := by
    intro u1 u2 u3
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral_sub_right_pow_eq u3 ((1 - u1 - u2 - u3) / 3) 1]
    norm_num
    ring
  simp only [step4]
  have step3 : ∀ u1 u2 : Real,
      (∫ u3 in u2..((1 - u1 - u2) / 4),
        ((4 : Real) / 3 * M) * (((1 - u1 - u2) / 4 - u3) ^ 2)) =
      ((125 : Real) / 144 * M) * (((1 - u1) / 5 - u2) ^ 3) := by
    intro u1 u2
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral_sub_right_pow_eq u2 ((1 - u1 - u2) / 4) 2]
    norm_num
    ring
  simp only [step3]
  have step2 : ∀ u1 : Real,
      (∫ u2 in u1..((1 - u1) / 5),
        ((125 : Real) / 144 * M) * (((1 - u1) / 5 - u2) ^ 3)) =
      ((9 : Real) / 20 * M) * (((1 : Real) / 6 - u1) ^ 4) := by
    intro u1
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral_sub_right_pow_eq u1 ((1 - u1) / 5) 3]
    norm_num
    ring
  simp only [step2]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral_sub_right_pow_eq (5 / 32 : Real) (1 / 6 : Real) 4]
  unfold c6Eta532RatUpper
  dsimp [M]
  push_cast
  norm_num

/-- Continuum-Integral Sieve Hypotheses at `η = 5 / 32`: replaces discrete rational constants by
    literal Mathlib `Real.log (11 / 5)`, `c2ContEta532 = ∫_{5/32}^{1/2} du/(u(1-u))`, and the
    5-fold Lebesgue `Δ_6(5/32)` majorant integral. -/
structure ZfcContinuumSieveBoundsAtEta532 (M5 M4 : Nat) : Prop where
  iwaniec_continuum_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      siftedRoughGoldbachCountEta532 (2 * N) ≥
        (4 * Real.log ((11 : Real) / 5) - eps) * hlPrimeScale (2 * N)
  motohashi_continuum_ub :
    ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
      omega456GoldbachCountEta532 (2 * N) ≤
        (4 * (((c4Eta532RatUpper M4 + c5Eta532RatUpper M5 : Rat) : Real) +
          (∫ u1 in (5 / 32 : Real)..(1 / 6 : Real),
            (∫ u2 in u1..((1 - u1) / 5),
              (∫ u3 in u2..((1 - u1 - u2) / 4),
                (∫ u4 in u3..((1 - u1 - u2 - u3) / 3),
                  (∫ _u5 in u4..((1 - u1 - u2 - u3 - u4) / 2),
                    (1 : Real) / (((5 / 32 : Real) ^ 5) * (1 / 6)))))))) + eps)
          * hlPrimeScale (2 * N)

def OneSidedContinuumOmega23UpperBoundEta532 (M3 : Nat) (K23 : Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
    omega23GoldbachCountEta532 (2 * N) ≤
      (K23 * (c2ContEta532 + ((c3Eta532RatUpper M3 : Rat) : Real)) + eps) * hlPrimeScale (2 * N)

/-- Continuum-to-Rational End-to-End Literal `Mathlib` Binary Goldbach Theorem at `η = 5 / 32`:
    Bridges `Real.log (11 / 5)`, `c2ContEta532`, and the 5D Lebesgue integral directly to
    `ten_thousand_874_lt_k23Eta532RatCert_10_28_80`. -/
theorem zfc_binary_goldbach_large_even_of_eta532_continuum_integrals
    (hcont : ZfcContinuumSieveBoundsAtEta532 10 28)
    {K23 : Real}
    (hK_nn : 0 ≤ K23)
    (hK : K23 ≤ (10874 / 10000 : Real))
    (hub : OneSidedContinuumOmega23UpperBoundEta532 80 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hatom : ZfcAtomicSieveBoundsAtEta532 10 28 := by
    refine ⟨?_, ?_⟩
    · intro eps heps
      obtain ⟨N1, h1⟩ := hcont.iwaniec_continuum_lb eps heps
      refine ⟨max 1 N1, fun N hN => ?_⟩
      have hN1 : N ≥ N1 := le_trans (le_max_right 1 N1) hN
      have hN_ge1 : 1 ≤ N := le_trans (le_max_left 1 N1) hN
      have hlog := log11_5RatLo_le_real_log
      have hposHL : 0 < hlPrimeScale (2 * N) := hlPrimeScale_pos (by omega : 2 ≤ 2 * N)
      have hmul : (4 * (log11_5RatLo : Real) - eps) * hlPrimeScale (2 * N) ≤
          (4 * Real.log ((11 : Real) / 5) - eps) * hlPrimeScale (2 * N) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hposHL)
      exact le_trans hmul (h1 N hN1)
    · intro eps heps
      obtain ⟨N2, h2⟩ := hcont.motohashi_continuum_ub eps heps
      refine ⟨N2, fun N hN => ?_⟩
      have hc6 := c6ContEta532_majorant_eq_c6Eta532RatUpper
      have heq :
          (((c4Eta532RatUpper 28 + c5Eta532RatUpper 10 : Rat) : Real) +
            ((c6Eta532RatUpper : Rat) : Real)) =
          ((c4Eta532RatUpper 28 + c5Eta532RatUpper 10 + c6Eta532RatUpper : Rat) : Real) := by
        push_cast; ring
      have hN2 := h2 N hN
      rw [hc6, heq] at hN2
      exact hN2
  have hub_rat : OneSidedOmega23UpperBoundEta532 80 K23 := by
    intro eps heps
    obtain ⟨N3, h3⟩ := hub eps heps
    refine ⟨max 1 N3, fun N hN => ?_⟩
    have hN3 : N ≥ N3 := le_trans (le_max_right 1 N3) hN
    have hN_ge1 : 1 ≤ N := le_trans (le_max_left 1 N3) hN
    have hc2 := c2ContEta532_le_c2Eta532RatUpper
    have hposHL : 0 < hlPrimeScale (2 * N) := hlPrimeScale_pos (by omega : 2 ≤ 2 * N)
    have hle_c : c2ContEta532 + ((c3Eta532RatUpper 80 : Rat) : Real) ≤
        ((c2Eta532RatUpper + c3Eta532RatUpper 80 : Rat) : Real) := by
      push_cast; linarith
    have hmulK : K23 * (c2ContEta532 + ((c3Eta532RatUpper 80 : Rat) : Real)) ≤
        K23 * ((c2Eta532RatUpper + c3Eta532RatUpper 80 : Rat) : Real) :=
      mul_le_mul_of_nonneg_left hle_c hK_nn
    have hmulHL := mul_le_mul_of_nonneg_right (add_le_add_right hmulK eps) (le_of_lt hposHL)
    exact le_trans (h3 N hN3) hmulHL
  exact zfc_binary_goldbach_large_even_of_eta532_K23_le_10874_div_10000 hatom hK hub_rat

/-! ### Part 3: Universal Subset-Sum Simplex Coverage Across `η ∈ [1 / 8, 1 / 4]` (`Paper 4` Thm 1.2(3)(b)) -/

/-- `Δ_4(η)` Universal BFI `[1 / 7, 3 / 7]` Coverage (`η ≥ 1 / 14`, covering all `η ∈ [1 / 8, 1 / 4]`):
    Every sorted `4`-prime exponent tuple `(u1, u2, u3, u4)` summing to `1` with `1 / 14 ≤ u1`
    satisfies either `u1 + u2 ∈ [1 / 7, 3 / 7]` or `u4 ∈ [1 / 4, 5 / 14] ⊂ [1 / 7, 3 / 7]`. -/
theorem delta4_subset_sum_in_bfi_window
    {u1 u2 u3 u4 : Real}
    (h1 : (1 / 14 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (h34 : u3 ≤ u4)
    (hsum : u1 + u2 + u3 + u4 = 1) :
    (u1 + u2 ∈ Set.Icc (1 / 7 : Real) (3 / 7 : Real)) ∨
    (u4 ∈ Set.Icc (1 / 7 : Real) (3 / 7 : Real)) := by
  by_cases hle : u1 + u2 ≤ (3 / 7 : Real)
  · left; exact ⟨by linarith, hle⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- `Δ_5(η)` Universal BFI `[1 / 7, 3 / 7]` Coverage (`η ≥ 1 / 14`, covering all `η ∈ [1 / 8, 1 / 5]`):
    Every sorted `5`-prime exponent tuple satisfies `u1 + u2 ∈ [2 * u1, 2 / 5] ⊂ [1 / 7, 3 / 7]`. -/
theorem delta5_subset_sum_in_bfi_window
    {u1 u2 u3 u4 u5 : Real}
    (h1 : (1 / 14 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (h34 : u3 ≤ u4) (h45 : u4 ≤ u5)
    (hsum : u1 + u2 + u3 + u4 + u5 = 1) :
    u1 + u2 ∈ Set.Icc (1 / 7 : Real) (3 / 7 : Real) :=
  ⟨by linarith, by linarith⟩

/-- `Δ_6(η)` Universal BFI `[1 / 7, 3 / 7]` Coverage (`η ≥ 1 / 14`, covering all `η ∈ [1 / 8, 1 / 6]`):
    Every sorted `6`-prime exponent tuple satisfies `u1 + u2 ∈ [2 * u1, 1 / 3] ⊂ [1 / 7, 3 / 7]`. -/
theorem delta6_subset_sum_in_bfi_window
    {u1 u2 u3 u4 u5 u6 : Real}
    (h1 : (1 / 14 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (h34 : u3 ≤ u4)
    (h45 : u4 ≤ u5) (h56 : u5 ≤ u6)
    (hsum : u1 + u2 + u3 + u4 + u5 + u6 = 1) :
    u1 + u2 ∈ Set.Icc (1 / 7 : Real) (3 / 7 : Real) :=
  ⟨by linarith, by linarith⟩

/-- `Δ_7(η)` Universal Simultaneous Harman `[1 / 3, 0.451]` & BFI `[1 / 7, 3 / 7]` Coverage
    (`η ∈ [1 / 8, 1 / 7]`): Every sorted `7`-prime exponent tuple satisfies
    `u1 + u2 + u3 ∈ [3 / 8, 3 / 7] ⊂ [1 / 3, 451 / 1000] ∩ [1 / 7, 3 / 7]`. -/
theorem delta7_subset_sum_in_harman_and_bfi_window
    {u1 u2 u3 u4 u5 u6 u7 : Real}
    (h1 : (1 / 8 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (h34 : u3 ≤ u4)
    (h45 : u4 ≤ u5) (h56 : u5 ≤ u6) (h67 : u6 ≤ u7)
    (hsum : u1 + u2 + u3 + u4 + u5 + u6 + u7 = 1) :
    u1 + u2 + u3 ∈ Set.Icc (3 / 8 : Real) (3 / 7 : Real) ∧
    u1 + u2 + u3 ∈ Set.Icc (1 / 3 : Real) (451 / 1000 : Real) ∧
    u1 + u2 + u3 ∈ Set.Icc (1 / 7 : Real) (3 / 7 : Real) :=
  ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `Δ_3(1 / 8)` Universal Collar-Free `[7 / 32, 7 / 16]` Coverage:
    Every sorted `3`-prime exponent tuple at `η = 1 / 8` possesses an explicit factor
    (`u3`, `u2`, or `u1 + u2`) inside `[7 / 32, 7 / 16]` (strictly avoiding `(7 / 16, 1 / 2]`). -/
theorem delta3_eta_eighth_subset_sum_in_7_32_to_7_16
    {u1 u2 u3 : Real}
    (h1 : (1 / 8 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3)
    (hsum : u1 + u2 + u3 = 1) :
    (u3 ∈ Set.Icc (7 / 32 : Real) (7 / 16 : Real)) ∨
    (u2 ∈ Set.Icc (7 / 32 : Real) (7 / 16 : Real)) ∨
    (u1 + u2 ∈ Set.Icc (7 / 32 : Real) (7 / 16 : Real)) := by
  by_cases h3_le : u3 ≤ (7 / 16 : Real)
  · left; exact ⟨by linarith, h3_le⟩
  · by_cases h3_ge : (9 / 16 : Real) ≤ u3
    · right; right; exact ⟨by linarith, by linarith⟩
    · right; left; exact ⟨by linarith, by linarith⟩

/-- Symmetric Middle-Third `[1 / 3, 1 / 2]` Coverage of `Δ_4(η)` for all `η ≥ 1 / 9`. -/
theorem delta4_subset_sum_in_middle_third
    {u1 u2 u3 u4 : Real}
    (h1 : (1 / 9 : Real) ≤ u1) (h12 : u1 ≤ u2) (h23 : u2 ≤ u3) (h34 : u3 ≤ u4)
    (hsum : u1 + u2 + u3 + u4 = 1) :
    (u4 ∈ Set.Icc (1 / 3 : Real) (1 / 2 : Real)) ∨
    (u1 + u2 + u3 ∈ Set.Icc (1 / 3 : Real) (1 / 2 : Real)) ∨
    (u1 + u2 ∈ Set.Icc (1 / 3 : Real) (1 / 2 : Real)) := by
  by_cases h4_hi : (1 / 2 : Real) < u4
  · right; left; exact ⟨by linarith, by linarith⟩
  · by_cases h4_lo : (1 / 3 : Real) ≤ u4
    · left; exact ⟨h4_lo, h4_hi |> not_lt.mp⟩
    · right; right; exact ⟨by linarith, by linarith⟩

/-! ### Part 4: Pure-Kernel `decide` Zero-ODE Certificates at `η = 1 / 7` (`Ω ≤ 6`, `[1/7, 9/20]`) -/

lemma exists_gt_pow7 (m : Nat) : ∃ z : Nat, m < z ^ 7 := by
  refine ⟨m + 2, ?_⟩
  have h1 : m + 2 ≤ (m + 2) ^ 7 :=
    Nat.le_self_pow (by decide : 7 ≠ 0) (m + 2)
  omega

/-- Smallest integer `z` strictly exceeding `m^{1/7}` (`m < z^7`, i.e., `⌊m^{1/7}⌋ + 1`). -/
def aboveSeventhRoot (m : Nat) : Nat :=
  Nat.find (exists_gt_pow7 m)

theorem lt_aboveSeventhRoot_pow7 (m : Nat) :
    m < (aboveSeventhRoot m) ^ 7 :=
  Nat.find_spec (exists_gt_pow7 m)

theorem two_le_aboveSeventhRoot {m : Nat} (hm : 1 ≤ m) :
    2 ≤ aboveSeventhRoot m := by
  have hspec := lt_aboveSeventhRoot_pow7 m
  by_contra hlt
  have h01 : aboveSeventhRoot m = 0 ∨ aboveSeventhRoot m = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at hspec; norm_num at hspec
  · rw [h1] at hspec; norm_num at hspec; omega

/-- Strict `Ω(n) ≤ 6` theorem at `η = 1 / 7` (`twoN < z ^ 7`):
    Every integer `1 < n < twoN` with `z ≤ n.minFac` and `twoN < z ^ 7` has `cardFactors n ≤ 6`. -/
theorem cardFactors_le_six_of_lt_pow7 {z n twoN : Nat}
    (_hn1 : 1 < n) (hnt : n < twoN) (hz1 : 1 ≤ z) (hz : z ≤ n.minFac) (h7 : twoN < z ^ 7) :
    ArithmeticFunction.cardFactors n ≤ 6 := by
  have hn0 : n ≠ 0 := by omega
  have hpow : z ^ ArithmeticFunction.cardFactors n ≤ n := pow_cardFactors_le_of_le_minFac hn0 hz
  by_contra hgt
  have hge7 : 7 ≤ ArithmeticFunction.cardFactors n := by omega
  have hz7_le : z ^ 7 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega : 0 < z) hge7) hpow
  omega

/-- Pure-`Bool` integer bounds (`certScale = 10^9`) at `η = 1 / 7` on `(M5, M4, M3) = (8, 24, 64)`. -/
def log5_2NatLo : Nat :=
  (List.range 12).foldl
    (fun acc k => acc + (2 * (3 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (7 ^ (2 * k + 1)))) 0

def c2Eta17NatHi : Nat :=
  let log3_2Hi := (List.range 8).foldl
    (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (5 ^ (2 * k + 1))) + 1)) 0 +
    ((25 * certScale) / (204 * (5 ^ 17)) + 1)
  2 * log2NatHi + log3_2Hi

def log11_9NatLo : Nat :=
  (List.range 6).foldl
    (fun acc k => acc + (2 * certScale) / ((2 * k + 1) * (10 ^ (2 * k + 1)))) 0

def log11_9NatHi : Nat :=
  (List.range 6).foldl
    (fun acc k => acc + ((2 * certScale) / ((2 * k + 1) * (10 ^ (2 * k + 1))) + 1)) 0 +
  ((200 * certScale) / (1287 * (10 ^ 13)) + 1)

def c6Eta17NatHi : Nat := (7 * certScale) / 86400 + 1

def c3BoxBEta17_64 (i j : Nat) : Nat :=
  let D3 := 1344
  let I := 192 + 4 * i
  let B1 := I + 4
  let J := 192 + 4 * j
  let B2 := J + 4
  cond (Nat.ble i j)
    (cond (Nat.ble D3 (I + 2 * J)) 0
      (cond (and (Nat.ble (i + 1) j) (Nat.ble (B1 + 2 * B2) D3))
        (let numS := (4 * D3) * certScale
         (numS / (I * J * (D3 - I - J)) + 1) +
         (numS / (B1 * J * (D3 - B1 - J)) + 1) +
         (numS / (I * B2 * (D3 - I - B2)) + 1) +
         (numS / (B1 * B2 * (D3 - B1 - B2)) + 1))
        (let cap := 576 - 2 * i
         let U := cond (Nat.ble B2 cap) B2 cap
         cond (Nat.ble U J) 0
           (let rem := D3 - (B1 + U)
            let V := cond (Nat.ble J rem) rem J
            cond (Nat.beq i j)
              (((D3 * (U - J) * (U - J)) * certScale) / (2 * I * J * V) + 1)
              (((4 * D3 * (U - J)) * certScale) / (I * J * V) + 1)))))
    0

def c3Eta17NatHi64 : Nat :=
  bTreeSum 6 (fun i => bTreeSum 7 (c3BoxBEta17_64 i) 0 128) 0 64

def c4BoxBEta17_24 (i j k : Nat) : Nat :=
  let D4 := 1344
  let A1 := 192 + 6 * i
  let B1 := A1 + 6
  let A2 := 192 + 6 * j
  let B2 := A2 + 6
  let A3 := 192 + 6 * k
  let B3 := A3 + 6
  cond (Nat.ble j k)
    (cond (Nat.ble D4 (A1 + A2 + 2 * A3)) 0
      (cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) D4)))
        (let numS := (27 * D4) * certScale
         sum2 (fun u1 =>
           sum2 (fun u2 =>
             sum2 (fun u3 =>
               numS / (u1 * u2 * u3 * (D4 - u1 - u2 - u3)) + 1) A3 B3) A2 B2) A1 B1)
        (let cap := 480 - 3 * (i + j)
         let U3 := cond (Nat.ble B3 cap) B3 cap
         cond (Nat.ble U3 A3) 0
           (let rem := D4 - (B1 + B2 + U3)
            let V4 := cond (Nat.ble A3 rem) rem A3
            let den := A1 * A2 * A3 * V4
            let d := U3 - A3
            cond (and (Nat.beq i j) (Nat.beq j k))
              (((D4 * d * d * d) * certScale) / (6 * den) + 1)
              (cond (Nat.beq j k)
                (((3 * D4 * d * d) * certScale) / den + 1)
                (cond (Nat.beq i j)
                  (((18 * D4 * d) * certScale) / den + 1)
                  (((36 * D4 * d) * certScale) / den + 1)))))))
    0

def c4Eta17NatHi24 : Nat :=
  bTreeSum 5 (fun i =>
    bTreeSum 6 (fun j =>
      cond (Nat.ble i j)
        (cond (Nat.ble 1344 ((192 + 6 * i) + 3 * (192 + 6 * j))) 0
          (bTreeSum 6 (c4BoxBEta17_24 i j) 0 48))
        0) 0 48) 0 24

def c5BoxBEta17_8 (i1 i2 i3 i4 : Nat) : Nat :=
  let D5 := 560
  let A1 := 80 + 4 * i1
  let B1 := A1 + 4
  let A2 := 80 + 4 * i2
  let B2 := A2 + 4
  let A3 := 80 + 4 * i3
  let B3 := A3 + 4
  let A4 := 80 + 4 * i4
  let B4 := A4 + 4
  cond (Nat.ble i3 i4)
    (cond (Nat.ble D5 (A1 + A2 + A3 + 2 * A4)) 0
      (let cap := 160 - 2 * (i1 + i2 + i3)
       let U4 := cond (Nat.ble B4 cap) B4 cap
       cond (Nat.ble U4 A4) 0
         (cond (and (Nat.ble (i1 + 1) i2)
                 (and (Nat.ble (i2 + 1) i3)
                   (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) D5))))
           (let numS := (16 * D5) * certScale
            sum2 (fun u1 =>
              sum2 (fun u2 =>
                sum2 (fun u3 =>
                  sum2 (fun u4 =>
                    numS / (u1 * u2 * u3 * u4 * (D5 - u1 - u2 - u3 - u4)) + 1)
                  A4 B4) A3 B3) A2 B2) A1 B1)
           (let mu24 :=
              cond (and (Nat.beq i1 i2) (and (Nat.beq i2 i3) (Nat.beq i3 i4))) 1
                (cond (or (and (Nat.beq i1 i2) (Nat.beq i2 i3)) (and (Nat.beq i2 i3) (Nat.beq i3 i4))) 4
                  (cond (and (Nat.beq i1 i2) (Nat.beq i3 i4)) 6
                    (cond (or (Nat.beq i1 i2) (or (Nat.beq i2 i3) (Nat.beq i3 i4))) 12 24)))
            let rem := D5 - (B1 + B2 + B3 + U4)
            let V5 := cond (Nat.ble A4 rem) rem A4
            (((8 * D5 * (U4 - A4) * mu24) * certScale) / (3 * A1 * A2 * A3 * A4 * V5) + 1)))))
    0

def c5Eta17NatHi8 : Nat :=
  bTreeSum 3 (fun i1 =>
    bTreeSum 4 (fun i2 =>
      cond (Nat.ble i1 i2)
        (cond (Nat.ble 560 ((80 + 4 * i1) + 4 * (80 + 4 * i2))) 0
          (bTreeSum 4 (fun i3 =>
            cond (Nat.ble i2 i3)
              (cond (Nat.ble 560 ((80 + 4 * i1) + (80 + 4 * i2) + 3 * (80 + 4 * i3))) 0
                (bTreeSum 5 (c5BoxBEta17_8 i1 i2 i3) 0 24))
              0) 0 16))
        0) 0 16) 0 8

/-- Rational threshold ratios at `η = 1 / 7` (`(8, 24, 64)`) directly over `certScale`-certified integers. -/
def k23Eta17PeeledRatCert : Rat :=
  (((4 * log5_2NatLo - (c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi) : Nat) : Rat)) /
    (((c2Eta17NatHi + c3Eta17NatHi64 : Nat) : Rat))

def kAllEta17RatCert : Rat :=
  (((4 * log5_2NatLo : Nat) : Rat)) /
    (((c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi : Nat) : Rat))

def kSubEta17CollarFreeRatCert : Rat :=
  (((4 * log5_2NatLo - 4 * log11_9NatHi : Nat) : Rat)) /
    (((c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi -
      log11_9NatLo : Nat) : Rat))

set_option maxHeartbeats 16000000 in
theorem nat_cert_margins_eta17 :
    (c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi) < 4 * log5_2NatLo ∧
    4 * log11_9NatHi < 4 * log5_2NatLo ∧
    log11_9NatLo < (c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi) ∧
    0 < c2Eta17NatHi + c3Eta17NatHi64 ∧
    12622 * (c2Eta17NatHi + c3Eta17NatHi64) <
      10000 * (4 * log5_2NatLo - (c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi)) ∧
    12453 * (c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi) <
      10000 * (4 * log5_2NatLo) ∧
    10437 * (c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi -
        log11_9NatLo) <
      10000 * (4 * log5_2NatLo - 4 * log11_9NatHi) := by
  decide

/-- Pure-Kernel `[1/7, 3/7]`-Peeled `{Ω = 2, 3}` Rational Certificate at `η = 1 / 7`: `> 1.2622`. -/
theorem twelve_thousand_622_lt_k23Eta17PeeledRatCert :
    (12622 / 10000 : Rat) < k23Eta17PeeledRatCert := by
  unfold k23Eta17PeeledRatCert
  obtain ⟨_, _, _, hden, hm, _, _⟩ := nat_cert_margins_eta17
  have hdenQ : (0 : Rat) < ((c2Eta17NatHi + c3Eta17NatHi64 : Nat) : Rat) := by exact_mod_cast hden
  have hmQ : (12622 : Rat) * ((c2Eta17NatHi + c3Eta17NatHi64 : Nat) : Rat) <
      (10000 : Rat) *
        (((4 * log5_2NatLo - (c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi) : Nat) : Rat)) := by
    exact_mod_cast hm
  rw [div_lt_div_iff₀ (by norm_num) hdenQ]
  linarith

/-- Pure-Kernel Uniform All-Composite (`Ω ∈ {2..6}`) Rational Certificate at `η = 1 / 7`: `> 1.2453`. -/
theorem twelve_thousand_453_lt_kAllEta17RatCert :
    (12453 / 10000 : Rat) < kAllEta17RatCert := by
  unfold kAllEta17RatCert
  obtain ⟨_, _, hsub, hden, _, hm, _⟩ := nat_cert_margins_eta17
  have hden_all : 0 < c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi := by
    omega
  have hdenQ : (0 : Rat) <
      ((c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi : Nat) : Rat) := by
    exact_mod_cast hden_all
  have hmQ : (12453 : Rat) *
      ((c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi : Nat) : Rat) <
      (10000 : Rat) * (((4 * log5_2NatLo : Nat) : Rat)) := by
    exact_mod_cast hm
  rw [div_lt_div_iff₀ (by norm_num) hdenQ]
  linarith

/-- Pure-Kernel Zero-Tree Collar-Avoiding `[1 / 7, 9 / 20]` Rational Certificate (`> 1.0437`):
    Strictly avoids the balanced collar `(9 / 20, 1 / 2] = (0.45, 0.50]` (`δ_0 = 0.05`) with zero
    Buchstab tree recursion and zero differential-delay ODEs. -/
theorem ten_thousand_437_lt_kSubEta17CollarFreeRatCert :
    (10437 / 10000 : Rat) < kSubEta17CollarFreeRatCert := by
  unfold kSubEta17CollarFreeRatCert
  obtain ⟨_, _, hsub, _, _, _, hm⟩ := nat_cert_margins_eta17
  have hden : 0 <
      c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi - log11_9NatLo := by
    omega
  have hdenQ : (0 : Rat) <
      (((c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi -
        log11_9NatLo : Nat) : Rat)) := by
    exact_mod_cast hden
  have hmQ : (10437 : Rat) *
      (((c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi -
        log11_9NatLo : Nat) : Rat)) <
      (10000 : Rat) * (((4 * log5_2NatLo - 4 * log11_9NatHi : Nat) : Rat)) := by
    exact_mod_cast hm
  rw [div_lt_div_iff₀ (by norm_num) hdenQ]
  linarith

/-- Concrete `aboveSeventhRoot (2N)`-rough (`η = 1 / 7`, `Ω ≤ 6`) sifted Goldbach counts and
    end-to-end collar-avoiding `[1 / 7, 9 / 20]` literal `Mathlib` binary Goldbach theorem. -/
def siftedRoughGoldbachCountEta17 (twoN : Nat) : Real :=
  ((siftedRoughSet twoN (aboveSeventhRoot twoN)).card : Real)

def compositeGoldbachCountEta17 (twoN : Nat) : Real :=
  (((siftedRoughSet twoN (aboveSeventhRoot twoN)).filter
    (fun n => 2 ≤ ArithmeticFunction.cardFactors n)).card : Real)

theorem fullGoldbachPrimeSet_real_lb_at_eta17 {twoN : Nat} (h2 : 2 ≤ twoN) :
    ((fullGoldbachPrimeSet twoN).card : Real) ≥
      siftedRoughGoldbachCountEta17 twoN - compositeGoldbachCountEta17 twoN := by
  let z := aboveSeventhRoot twoN
  have hdisj : Disjoint (roughPrimeGoldbachSet twoN z)
      ((siftedRoughSet twoN z).filter (fun n => 2 ≤ ArithmeticFunction.cardFactors n)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [roughPrimeGoldbachSet, Finset.mem_filter] at hn1 hn2
    omega
  have hunion : roughPrimeGoldbachSet twoN z ∪
      ((siftedRoughSet twoN z).filter (fun n => 2 ≤ ArithmeticFunction.cardFactors n)) =
      siftedRoughSet twoN z := by
    ext n
    simp only [Finset.mem_union, roughPrimeGoldbachSet, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hn1 : 1 < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hs).1).1
      have hge1 : 1 ≤ ArithmeticFunction.cardFactors n := one_le_cardFactors_of_one_lt hn1
      by_cases hc1 : ArithmeticFunction.cardFactors n = 1
      · exact Or.inl ⟨hs, hc1⟩
      · exact Or.inr ⟨hs, by omega⟩
  have hcard : (siftedRoughSet twoN z).card =
      (roughPrimeGoldbachSet twoN z).card +
        ((siftedRoughSet twoN z).filter (fun n => 2 ≤ ArithmeticFunction.cardFactors n)).card := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h1
    exact h1
  have hcardR : siftedRoughGoldbachCountEta17 twoN =
      ((roughPrimeGoldbachSet twoN z).card : Real) + compositeGoldbachCountEta17 twoN := by
    unfold siftedRoughGoldbachCountEta17 compositeGoldbachCountEta17
    exact_mod_cast hcard
  have hleR : ((roughPrimeGoldbachSet twoN z).card : Real) ≤ ((fullGoldbachPrimeSet twoN).card : Real) := by
    exact_mod_cast roughPrimeGoldbachSet_card_le_full twoN z
  have _ := h2
  linarith

/-- Helper casting a `certScale`-scaled `Nat` certificate constant cleanly to `Real`. -/
noncomputable def natScaledCertReal (m : Nat) : Real :=
  ((m : Real) / (certScale : Real))

structure ZfcCollarFreeSieveBoundsAtEta17 (Ksub : Real) : Prop where
  iwaniec_lb_eta17 :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      siftedRoughGoldbachCountEta17 (2 * N) ≥
        (natScaledCertReal (4 * log5_2NatLo) - eps) * hlPrimeScale (2 * N)
  collar_free_composite_ub_eta17 :
    ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
      compositeGoldbachCountEta17 (2 * N) ≤
        (natScaledCertReal (4 * log11_9NatHi) +
          Ksub * natScaledCertReal
            (c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi -
              log11_9NatLo) + eps) *
          hlPrimeScale (2 * N)

/-- De-Opaqued End-to-End Zero-Tree Collar-Avoiding (`[1 / 7, 9 / 20]`, `K_+ ≤ 10437 / 10000`)
    Literal `Mathlib` Binary Goldbach Theorem at `η = 1 / 7`. -/
theorem zfc_binary_goldbach_large_even_of_eta17_collar_free_10437
    {Ksub : Real}
    (hK : Ksub ≤ (10437 / 10000 : Real))
    (hbounds : ZfcCollarFreeSieveBoundsAtEta17 Ksub) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hcert : ((10437 / 10000 : Rat) : Real) < ((kSubEta17CollarFreeRatCert : Rat) : Real) := by
    exact_mod_cast ten_thousand_437_lt_kSubEta17CollarFreeRatCert
  obtain ⟨_, hnum_lt, _, _, _, _, _⟩ := nat_cert_margins_eta17
  let Dnat : Nat :=
    c2Eta17NatHi + c3Eta17NatHi64 + c4Eta17NatHi24 + c5Eta17NatHi8 + c6Eta17NatHi - log11_9NatLo
  let Nnat : Nat := 4 * log5_2NatLo - 4 * log11_9NatHi
  have hDnat_pos : 0 < Dnat := by
    obtain ⟨_, _, hden_lt, _, _, _, _⟩ := nat_cert_margins_eta17
    dsimp [Dnat]; omega
  let D : Real := natScaledCertReal Dnat
  let Num : Real := natScaledCertReal Nnat
  have hS_pos : (0 : Real) < (certScale : Real) := by
    have hq : (0 : Rat) < (certScale : Rat) := certScale_rat_pos
    exact_mod_cast hq
  have hS_ne : (certScale : Real) ≠ 0 := ne_of_gt hS_pos
  have hD_pos : 0 < D := div_pos (by exact_mod_cast hDnat_pos) hS_pos
  have hDnat_ne : (Dnat : Real) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDnat_pos)
  have hCertEq : ((kSubEta17CollarFreeRatCert : Rat) : Real) = Num / D := by
    unfold kSubEta17CollarFreeRatCert
    dsimp [Num, D, natScaledCertReal, Nnat, Dnat]
    push_cast
    field_simp [hS_ne, hDnat_ne]
  rw [hCertEq] at hcert
  have hK_lt : Ksub < Num / D := by push_cast at hcert; linarith
  have hMargin : 0 < Num - Ksub * D := by
    have h1 : Ksub * D < (Num / D) * D := mul_lt_mul_of_pos_right hK_lt hD_pos
    rw [div_mul_cancel₀ Num (ne_of_gt hD_pos)] at h1
    linarith
  let eps : Real := (Num - Ksub * D) / 4
  have heps : 0 < eps := div_pos hMargin (by norm_num)
  obtain ⟨N1, hlb⟩ := hbounds.iwaniec_lb_eta17 eps heps
  obtain ⟨N2, hub⟩ := hbounds.collar_free_composite_ub_eta17 eps heps
  refine ⟨max 1 (max N1 N2), fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN12 : N ≥ max N1 N2 := le_trans (le_max_right _ _) hN
  have hN1 : N ≥ N1 := le_trans (le_max_left _ _) hN12
  have hN2 : N ≥ N2 := le_trans (le_max_right _ _) hN12
  have h2N : 2 ≤ 2 * N := by omega
  have hposHL : 0 < hlPrimeScale (2 * N) := hlPrimeScale_pos h2N
  have hpart := fullGoldbachPrimeSet_real_lb_at_eta17 h2N
  have h1 := hlb N hN1
  have h2 := hub N hN2
  have hNumSub :
      natScaledCertReal (4 * log5_2NatLo) - natScaledCertReal (4 * log11_9NatHi) = Num := by
    dsimp [Num, Nnat, natScaledCertReal]
    rw [Nat.cast_sub (le_of_lt hnum_lt)]
    ring
  have hdiff :
      siftedRoughGoldbachCountEta17 (2 * N) - compositeGoldbachCountEta17 (2 * N) ≥
        ((Num - Ksub * D) / 2) * hlPrimeScale (2 * N) := by
    have halg :
        ((natScaledCertReal (4 * log5_2NatLo) - eps) * hlPrimeScale (2 * N)) -
        ((natScaledCertReal (4 * log11_9NatHi) + Ksub * D + eps) * hlPrimeScale (2 * N)) =
        ((Num - Ksub * D) / 2) * hlPrimeScale (2 * N) := by
      dsimp [eps]
      rw [← hNumSub]
      ring
    dsimp [D, Dnat] at halg
    linarith
  have hpos_half : 0 < ((Num - Ksub * D) / 2) * hlPrimeScale (2 * N) :=
    mul_pos (div_pos hMargin (by norm_num)) hposHL
  have hcard_pos : 0 < goldbachPrimeCount (2 * N) := by
    unfold goldbachPrimeCount
    linarith
  exact exists_goldbach_prime_pair_of_card_pos hcard_pos

/-! ### Part 5: Selberg-Weighted Subblock Sparsity Elimination & Schatten-4 Zero-Edge Exclusion -/

/-- Finite Selberg square envelope weight `w_R(k) = (∑_{d ∣ k, d ≤ R} λ_d)^2`. -/
def selbergSqWeight (R : Nat) (lam : Nat → Real) (k : Nat) : Real :=
  (∑ d ∈ k.divisors.filter (fun d => d ≤ R), lam d) ^ 2

lemma selbergSqWeight_nonneg (R : Nat) (lam : Nat → Real) (k : Nat) :
    0 ≤ selbergSqWeight R lam k :=
  sq_nonneg _

/-- Exact Prime Reproduction (`Paper 6` Theorem 1.2(1)):
    Whenever `lam 1 = 1` and `1 ≤ R < p` for a prime `p`, `selbergSqWeight R lam p = 1` identically. -/
theorem selbergSqWeight_prime_gt_eq_one
    {R p : Nat} {lam : Nat → Real}
    (hR : 1 ≤ R) (hp : Nat.Prime p) (hRp : R < p) (hlam1 : lam 1 = 1) :
    selbergSqWeight R lam p = 1 := by
  unfold selbergSqWeight
  have hfilt : p.divisors.filter (fun d => d ≤ R) = {1} := by
    ext d
    simp only [Finset.mem_filter, hp.divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, hle⟩)
      · rfl
      · omega
    · intro hd; subst hd; exact ⟨Or.inl rfl, hR⟩
  rw [hfilt, Finset.sum_singleton, hlam1]
  norm_num

/-- Exact Reproduction of the Unweighted Prime-Subblock Edge Sum inside `A_W = W_1^{1/2} A W_2^{1/2}`:
    Whenever `s1 i = 1` on `P1` and `s2 j = 1` on `P2` (`s_r = √w_R`), the weighted operator paired
    against prime subblock indicators equals the exact unweighted prime-subblock edge sum. -/
theorem weighted_prime_subblock_sum_eq
    {ι1 ι2 : Type*} [Fintype ι1] [Fintype ι2] [DecidableEq ι1] [DecidableEq ι2]
    (A : Matrix ι1 ι2 Real) (s1 : ι1 → Real) (s2 : ι2 → Real)
    (P1 : Finset ι1) (P2 : Finset ι2)
    (hs1 : ∀ i ∈ P1, s1 i = 1) (hs2 : ∀ j ∈ P2, s2 j = 1) :
    (∑ i : ι1, ∑ j : ι2,
      (if i ∈ P1 then (1 : Real) else 0) * (s1 i * A i j * s2 j) *
        (if j ∈ P2 then (1 : Real) else 0)) =
      ∑ i ∈ P1, ∑ j ∈ P2, A i j := by
  classical
  have h1 : ∀ i : ι1,
      (∑ j : ι2,
        (if i ∈ P1 then (1 : Real) else 0) * (s1 i * A i j * s2 j) *
          (if j ∈ P2 then (1 : Real) else 0)) =
      if i ∈ P1 then (∑ j ∈ P2, A i j) else 0 := by
    intro i
    by_cases hi : i ∈ P1
    · simp only [if_pos hi]
      have hsi : s1 i = 1 := hs1 i hi
      trans (∑ j : ι2, if j ∈ P2 then A i j else 0)
      · apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ P2
        · simp only [if_pos hj, hsi, hs2 j hj]; ring
        · simp only [if_neg hj]; ring
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp only [if_neg hi, zero_mul, Finset.sum_const_zero]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Universal Rectangular Matrix Schatten-4 Bilinear Inequality (`Paper 6` Theorem 1.2(1)):
    For any real matrix `B : Matrix ι1 ι2 Real` and vectors `u : ι1 → Real`, `v : ι2 → Real`,
      `(∑ i, ∑ j, u i * B i j * v j)^4 ≤ (∑ i, (u i)^2)^2 * (∑ j, (v j)^2)^2 * Tr((Bᵀ B) * (Bᵀ B))`. -/
theorem matrix_bilinear_pow4_le_fourth_trace
    {ι1 ι2 : Type*} [Fintype ι1] [Fintype ι2]
    (B : Matrix ι1 ι2 Real) (u : ι1 → Real) (v : ι2 → Real) :
    (∑ i : ι1, ∑ j : ι2, u i * B i j * v j) ^ 4 ≤
      (∑ i : ι1, (u i) ^ 2) ^ 2 * (∑ j : ι2, (v j) ^ 2) ^ 2 *
        Matrix.trace ((B.transpose * B) * (B.transpose * B)) := by
  generalize hBv_eq_fn : (fun i : ι1 => ∑ j : ι2, B i j * v j) = Bv
  have hBv_apply : ∀ i : ι1, Bv i = ∑ j : ι2, B i j * v j := by
    intro i; rw [← hBv_eq_fn]
  have hlin : (∑ i : ι1, ∑ j : ι2, u i * B i j * v j) = ∑ i : ι1, u i * Bv i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hBv_apply i, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hlin]
  have hcs1 : (∑ i : ι1, u i * Bv i) ^ 2 ≤ (∑ i : ι1, (u i) ^ 2) * (∑ i : ι1, (Bv i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u Bv
  have hpow4 : (∑ i : ι1, u i * Bv i) ^ 4 ≤
      (∑ i : ι1, (u i) ^ 2) ^ 2 * (∑ i : ι1, (Bv i) ^ 2) ^ 2 := by
    have hsq2 : ((∑ i : ι1, u i * Bv i) ^ 2) ^ 2 ≤
        ((∑ i : ι1, (u i) ^ 2) * (∑ i : ι1, (Bv i) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h4 : (∑ i : ι1, u i * Bv i) ^ 4 = ((∑ i : ι1, u i * Bv i) ^ 2) ^ 2 := by ring
    have hr : (∑ i : ι1, (u i) ^ 2) ^ 2 * (∑ i : ι1, (Bv i) ^ 2) ^ 2 =
        ((∑ i : ι1, (u i) ^ 2) * (∑ i : ι1, (Bv i) ^ 2)) ^ 2 := by ring
    linarith
  generalize hG_eq : B.transpose * B = G
  have hG_apply : ∀ j k : ι2, G j k = ∑ i : ι1, B i j * B i k := by
    intro j k
    rw [← hG_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hBv_eq : (∑ i : ι1, (Bv i) ^ 2) =
      ∑ p ∈ (Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2),
        G p.1 p.2 * (v p.1 * v p.2) := by
    rw [Finset.sum_product]
    trans (∑ i : ι1, ∑ j : ι2, ∑ k : ι2, (B i j * B i k) * (v j * v k))
    · apply Finset.sum_congr rfl
      intro i _
      rw [hBv_apply i, sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [hG_apply j k, Finset.sum_mul]
  have hcs2 :
      (∑ p ∈ (Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2),
        G p.1 p.2 * (v p.1 * v p.2)) ^ 2 ≤
      (∑ p ∈ (Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2), (G p.1 p.2) ^ 2) *
      (∑ p ∈ (Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2), (v p.1 * v p.2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq
      ((Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2))
      (fun p : ι2 × ι2 => G p.1 p.2)
      (fun p : ι2 × ι2 => v p.1 * v p.2)
  have hG_tr :
      (∑ p ∈ (Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2), (G p.1 p.2) ^ 2) =
        Matrix.trace (G * G) := by
    rw [Finset.sum_product]
    unfold Matrix.trace Matrix.diag
    apply Finset.sum_congr rfl; intro j _
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro k _
    have hsym : G k j = G j k := by
      rw [hG_apply k j, hG_apply j k]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsym, sq]
  have hv_sq :
      (∑ p ∈ (Finset.univ : Finset ι2) ×ˢ (Finset.univ : Finset ι2), (v p.1 * v p.2) ^ 2) =
        (∑ j : ι2, (v j) ^ 2) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [← hBv_eq, hG_tr, hv_sq] at hcs2
  have hu2_nn : 0 ≤ (∑ i : ι1, (u i) ^ 2) ^ 2 := sq_nonneg _
  calc (∑ i : ι1, u i * Bv i) ^ 4
      ≤ (∑ i : ι1, (u i) ^ 2) ^ 2 * (∑ i : ι1, (Bv i) ^ 2) ^ 2 := hpow4
    _ ≤ (∑ i : ι1, (u i) ^ 2) ^ 2 *
          (Matrix.trace (G * G) * (∑ j : ι2, (v j) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs2 hu2_nn
    _ = (∑ i : ι1, (u i) ^ 2) ^ 2 * (∑ j : ι2, (v j) ^ 2) ^ 2 * Matrix.trace (G * G) := by ring

/-- Weighted Subblock Schatten-4 Zero-Edge Exclusion Theorem (`Paper 6` Theorem 1.2(1)):
    Suppose the prime-subblock pairing splits into main term `mainPP > 0` plus orthogonal error
    `∑_{i, j} u_i (A_{W,⊥})_{i,j} v_j` (plus negligible cherry error `|errCherry| ≤ eps * mainPP`),
    where `‖u‖₂^2 * ‖v‖₂^2 * √(Tr((A_{W,⊥}ᵀ A_{W,⊥})^2)) ≤ (theta ^ 2) * (mainPP ^ 2)` (`0 ≤ theta`,
    `theta + eps < 1`). Then the actual prime-subblock edge count is strictly positive:
      `edgesPP ≥ (1 - theta - eps) * mainPP > 0` (excluding zero-edge sparse subblocks). -/
theorem weighted_subblock_pos_of_perp_fourth_trace_lt
    {ι1 ι2 : Type*} [Fintype ι1] [Fintype ι2]
    (Aperp : Matrix ι1 ι2 Real) (u : ι1 → Real) (v : ι2 → Real)
    {edgesPP mainPP errCherry theta eps : Real}
    (hmain : 0 < mainPP)
    (htheta_nn : 0 ≤ theta) (_heps_nn : 0 ≤ eps) (hmargin : theta + eps < 1)
    (hdecomp : edgesPP = mainPP + errCherry + ∑ i : ι1, ∑ j : ι2, u i * Aperp i j * v j)
    (hcherry : |errCherry| ≤ eps * mainPP)
    (htr4 :
      (∑ i : ι1, (u i) ^ 2) ^ 2 * (∑ j : ι2, (v j) ^ 2) ^ 2 *
        Matrix.trace ((Aperp.transpose * Aperp) * (Aperp.transpose * Aperp)) ≤
      (theta * mainPP) ^ 4) :
    (1 - theta - eps) * mainPP ≤ edgesPP ∧ 0 < edgesPP := by
  have hsch4 := le_trans (matrix_bilinear_pow4_le_fourth_trace Aperp u v) htr4
  let E : Real := ∑ i : ι1, ∑ j : ι2, u i * Aperp i j * v j
  have htm_nn : 0 ≤ theta * mainPP := mul_nonneg htheta_nn (le_of_lt hmain)
  have hE2 : E ^ 2 ≤ (theta * mainPP) ^ 2 := by
    by_contra hgt
    push_neg at hgt
    have h4gt : (theta * mainPP) ^ 4 < E ^ 4 := by
      have eL : (theta * mainPP) ^ 4 = ((theta * mainPP) ^ 2) ^ 2 := by ring
      have eR : E ^ 4 = (E ^ 2) ^ 2 := by ring
      rw [eL, eR]
      nlinarith [sq_nonneg (theta * mainPP), sq_nonneg E]
    linarith
  have hE_abs : - (theta * mainPP) ≤ E := by
    by_contra hlt
    push_neg at hlt
    have : (theta * mainPP) ^ 2 < E ^ 2 := by nlinarith
    linarith
  have hC_lo : - (eps * mainPP) ≤ errCherry := (abs_le.mp hcherry).1
  have hlb : (1 - theta - eps) * mainPP ≤ edgesPP := by
    rw [hdecomp]
    have : (1 - theta - eps) * mainPP = mainPP - theta * mainPP - eps * mainPP := by ring
    linarith
  have hpos : 0 < (1 - theta - eps) * mainPP :=
    mul_pos (by linarith) hmain
  exact ⟨hlb, lt_of_lt_of_le hpos hlb⟩

end GoldbachZfcReduction
