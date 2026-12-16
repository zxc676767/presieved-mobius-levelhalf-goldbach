import Paper7FullDavenport
import Paper7ShortInterval
import Paper7BilateralUnconditional
import GoldbachZfcReduction.MicroWindowBlockCoinAndSmoothSL4
import GoldbachZfcReduction.SubhalfFejerAndTriprimeSplit
import GoldbachZfcReduction.EvenNodePackingAndFareySqueeze
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.TopShellFareyGapDichotomyAndBoundaryCalculus

/- Paper 7 Tail Clearance, Module 5 (`Paper7ShortIntervalTails.lean`):
   Complete unconditional ZFC formalization of all remaining short-interval and local
   internal tails of `Paper 7`, Theorem 1.5 (`thm:short-interval`):
   1. Unconditional sub-dyadic Fejér-tube supremum (`unconditional_subdyadic_fejer_supremum`)
      and short-interval `S_{2, 1}^{stat}` variance (`unconditional_subdyadic_S21_short_variance`)
      across `X₀ / (log X₀)^B ≤ H ≤ X₀` (Theorem 1.5(i)).
   2. Complete finite-probability 1-dependent Bernoulli block-coin existence theorem
      (`block_coin_prime_deletion_existence`) via exact Hoeffding MGF factorization over
      disjoint coin pairs, odd/even block-sum splitting, and finite union bound (Theorem 1.5(ii)).
   3. Periodic `(2H)⁻¹`-tube translation identity (`periodic_tube_double_integral_eq`) and
      minor-arc Cauchy-Schwarz quadratic floor (`minor_arc_tube_quadratic_floor`, Theorem 1.5(i)).
   4. Exact four-character mod-`q` orthogonality (`four_dirichletCharacter_orthogonality`),
      finite-abelian-group Young `ℓ^{4/3} * ℓ^{4/3} → ℓ^2` inequality
      (`finite_group_young_l43_l43_to_l2`), and dyadic shell fluctuation bound
      (`shell_fluctuation_fourth_moment_young_bound`, Theorem 1.5(i)).
   5. Unconditional full-circle uniform exponential-sum cancellation
      `sup_{α ∈ [0, 1]} ‖S_{f_R^{odd}}(α)‖ ≤ K * scale X₀ B` with zero major-arc main term
      (`unconditional_odd_presieved_composite_exp_sum_bound`, Theorem 1.5(ii)). -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GoldbachZfcReduction.Paper7ShortIntervalTails
noncomputable section
open Finset Filter Real ArithmeticFunction DirichletCharacter
open UniformTransfer SquareScales ReflectionWave SievePolynomial
open ShortBoxes ShortProjection ShortTransfer Paper7ShortTransfer
open Paper7Cut WeightedPan BadModulus ProgressionBridge
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open PresievedFormula Paper7VaughanMu Paper7PresievedKernel Paper7BilateralComposite
open Paper7FullSiegelWalfisz Paper7FullDavenport
open Paper7KernelContinuum Paper7BilateralUnconditional Paper7ShortInterval
open scoped Classical ComplexConjugate Topology

/- ### 1. Unconditional Sub-Dyadic Fejér-Tube Supremum & Short-Interval `S_{2, 1}^{stat}` Variance -/

theorem box_icc_eq_icc (M H j : ℕ) :
    ShortBoxes.box (Icc 2 M) H j = Icc (max 2 (j + 1 - H)) (min M j) := by
  ext m
  simp only [ShortBoxes.box, mem_filter, mem_Icc, max_le_iff, le_min_iff]
  omega

theorem F_icc_coeff_eq_logSum_sub {a u : ℕ} (ha : 2 ≤ a) (α : ℝ) :
    ShortProjection.F (Icc a u) Paper7ShortTransfer.coeff α =
      if a ≤ u then
        Paper7Davenport.logSum (Paper7Davenport.twist α) u -
          Paper7Davenport.logSum (Paper7Davenport.twist α) (a - 1)
      else 0 := by
  by_cases hau : a ≤ u
  · rw [if_pos hau]
    have hunion : Icc 2 u = Icc 2 (a - 1) ∪ Icc a u := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 2 (a - 1)) (Icc a u) := by
      rw [disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1 h2; omega
    have hsum : ShortProjection.F (Icc 2 u) Paper7ShortTransfer.coeff α =
        ShortProjection.F (Icc 2 (a - 1)) Paper7ShortTransfer.coeff α +
          ShortProjection.F (Icc a u) Paper7ShortTransfer.coeff α := by
      unfold ShortProjection.F SievePolynomial.poly
      rw [hunion, sum_union hdisj]
    rw [Paper7Davenport.identity u α, Paper7Davenport.identity (a - 1) α] at hsum
    linear_combination -hsum
  · rw [if_neg hau, Icc_eq_empty hau]
    simp [ShortProjection.F, SievePolynomial.poly]

/-- Unconditional ZFC sub-dyadic `(2H)⁻¹`-tube Fejér supremum bound (`Paper 7`, Theorem 1.5(i)):
    for every `A > 0` and `B ≥ 0`, `supremum X₀ H ≪_{A, B} H * X₀ / (log X₀)^(A + 2)` uniformly
    across all `H ∈ [1, X₀]` with `X₀ / (log X₀)^B ≤ H`. -/
theorem unconditional_subdyadic_fejer_supremum {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ X₀ : ℕ in atTop,
      ∀ H ∈ Icc 1 X₀, (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ B ≤ (H : ℝ) →
        Paper7ShortTransfer.supremum X₀ H ≤
          C₀ * (H : ℝ) * (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ (A + 2) := by
  let b : ℝ := A / 2 + B + 3
  have hb_pos : 0 < b := by dsimp [b]; linarith
  obtain ⟨C_d, hCd, hdav⟩ := Paper7FullDavenport.unconditional_prefix_mobius b hb_pos
  obtain ⟨M_min, hM_min⟩ := eventually_atTop.mp hdav
  refine ⟨768 * (C_d + 1) ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 16 M_min), absorb (A + 2)] with X₀ hX₀_ge hxA H hHI hH_lo
  obtain ⟨hH1, hHX₀⟩ := mem_Icc.mp hHI
  have hl : 1 ≤ Real.log (X₀ : ℝ) := hxA.2.1
  have hlog_pos : 0 < Real.log (X₀ : ℝ) := by linarith
  have hX₀_pos : (0 : ℝ) < X₀ := by exact_mod_cast (show 0 < X₀ by omega)
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  let M : ℕ := X₀ + H
  have hM_ge : M_min ≤ M := ((le_max_right 16 M_min).trans hX₀_ge).trans (Nat.le_add_right X₀ H)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM_le_2X : (M : ℝ) ≤ 2 * (X₀ : ℝ) := by
    dsimp [M]; push_cast; linarith [show (H : ℝ) ≤ X₀ by exact_mod_cast hHX₀]
  have hlogM_ge : Real.log (X₀ : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hX₀_pos (by exact_mod_cast Nat.le_add_right X₀ H)
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hlog_pos hlogM_ge
  have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (X₀ : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.log (M : ℝ) ≤ Real.log (2 * (X₀ : ℝ)) := Real.log_le_log hM_pos hM_le_2X
      _ = Real.log 2 + Real.log (X₀ : ℝ) := Real.log_mul two_ne_zero hX₀_pos.ne'
      _ ≤ 2 * Real.log (X₀ : ℝ) := by linarith
  obtain ⟨α, hα, hsup_eq, _, _⟩ := Paper7ShortTransfer.peak (X := X₀) (show 0 < H by omega)
  rw [hsup_eq, Paper7ShortTransfer.energy_eq]
  have hpref_M := hM_min M hM_ge α hα
  let B_box : ℝ := 4 * Real.log (M : ℝ) * ((C_d + 1) * (M : ℝ) / (Real.log (M : ℝ)) ^ b)
  have hB_nn : 0 ≤ B_box := by dsimp [B_box]; positivity
  have hper_j : ∀ j ∈ range (M + H),
      ‖ShortProjection.F (ShortBoxes.box (Icc 2 M) H j) Paper7ShortTransfer.coeff α‖ ^ 2 ≤ B_box ^ 2 := by
    intro j _
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [box_icc_eq_icc, F_icc_coeff_eq_logSum_sub (le_max_left 2 _)]
    split_ifs with hau
    · have hu_le : min M j ≤ M := min_le_left M j
      have ha_le : max 2 (j + 1 - H) - 1 ≤ M := (Nat.sub_le _ 1).trans (hau.trans hu_le)
      have hK_le : C_d * (M : ℝ) / (Real.log (M : ℝ)) ^ b ≤ (C_d + 1) * (M : ℝ) / (Real.log (M : ℝ)) ^ b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM_pos.le) (by positivity)
      have hb1 : ‖Paper7Davenport.logSum (Paper7Davenport.twist α) (min M j)‖ ≤
          2 * Real.log (M : ℝ) * ((C_d + 1) * (M : ℝ) / (Real.log (M : ℝ)) ^ b) := by
        refine (Paper7Davenport.log_bound _ _ fun n hn => (hpref_M n (hn.trans hu_le)).trans hK_le).trans ?_
        by_cases h0 : min M j = 0
        · rw [h0, Nat.cast_zero, Real.log_zero, mul_zero, zero_mul]; positivity
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hu_le))
              zero_le_two) (by positivity)
      have hb2 : ‖Paper7Davenport.logSum (Paper7Davenport.twist α) (max 2 (j + 1 - H) - 1)‖ ≤
          2 * Real.log (M : ℝ) * ((C_d + 1) * (M : ℝ) / (Real.log (M : ℝ)) ^ b) := by
        refine (Paper7Davenport.log_bound _ _ fun n hn => (hpref_M n (hn.trans ha_le)).trans hK_le).trans ?_
        have ha1 : 1 ≤ max 2 (j + 1 - H) - 1 := by have := le_max_left 2 (j + 1 - H); omega
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast ha1) (by exact_mod_cast ha_le))
            zero_le_two) (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by dsimp [B_box]; ring))
    · rw [norm_zero]; exact hB_nn
  have hspec_le : ShortTransfer.spec (Icc 2 M) M H Paper7ShortTransfer.coeff α ≤
      3 * (X₀ : ℝ) * B_box ^ 2 := by
    unfold ShortTransfer.spec
    refine (sum_le_card_nsmul _ _ (B_box ^ 2) hper_j).trans ?_
    rw [card_range, nsmul_eq_mul]
    have hcard3 : ((M + H : ℕ) : ℝ) ≤ 3 * (X₀ : ℝ) := by
      dsimp [M]; push_cast; linarith [show (H : ℝ) ≤ X₀ by exact_mod_cast hHX₀]
    exact mul_le_mul_of_nonneg_right hcard3 (sq_nonneg B_box)
  have hB_sq_le : B_box ^ 2 ≤
      256 * (C_d + 1) ^ 2 * (X₀ : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ 2 /
        (Real.log (X₀ : ℝ)) ^ (2 * b) := by
    dsimp [B_box]
    have hrpow_ge : (Real.log (X₀ : ℝ)) ^ (2 * b) ≤ ((Real.log (M : ℝ)) ^ b) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hlogM_pos.le, mul_comm b 2]
      exact Real.rpow_le_rpow (by positivity) hlogM_ge (by positivity)
    have hnum_le : (4 * Real.log (M : ℝ) * ((C_d + 1) * (M : ℝ))) ^ 2 ≤
        256 * (C_d + 1) ^ 2 * (X₀ : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ 2 := by
      have h1 : 4 * Real.log (M : ℝ) * ((C_d + 1) * (M : ℝ)) ≤
          16 * (C_d + 1) * (X₀ : ℝ) * Real.log (X₀ : ℝ) := by
        calc 4 * Real.log (M : ℝ) * ((C_d + 1) * (M : ℝ))
            ≤ 4 * (2 * Real.log (X₀ : ℝ)) * ((C_d + 1) * (2 * (X₀ : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogM_le zero_le_four)
                (mul_le_mul_of_nonneg_left hM_le_2X (by positivity)) (by positivity) (by positivity)
          _ = 16 * (C_d + 1) * (X₀ : ℝ) * Real.log (X₀ : ℝ) := by ring
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
    rw [mul_div_assoc', div_pow]
    exact div_le_div₀ (by positivity) hnum_le (Real.rpow_pos_of_pos hlog_pos _) hrpow_ge
  have hX_le_HL : (X₀ : ℝ) ≤ (H : ℝ) * (Real.log (X₀ : ℝ)) ^ B :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hlog_pos B)).mp hH_lo
  have hX2_le : (X₀ : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ (2 * B) := by
    calc (X₀ : ℝ) ^ 2 ≤ ((H : ℝ) * (Real.log (X₀ : ℝ)) ^ B) ^ 2 :=
          pow_le_pow_left₀ hX₀_pos.le hX_le_HL 2
      _ = (H : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ (2 * B) := by
          rw [mul_pow, ← Real.rpow_two ((Real.log (X₀ : ℝ)) ^ B),
            ← Real.rpow_mul hlog_pos.le, mul_comm B 2]
  calc ShortTransfer.spec (Icc 2 M) M H Paper7ShortTransfer.coeff α / (H : ℝ)
      ≤ (3 * (X₀ : ℝ) *
          (256 * (C_d + 1) ^ 2 * (X₀ : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ 2 /
            (Real.log (X₀ : ℝ)) ^ (2 * b))) / (H : ℝ) :=
        div_le_div_of_nonneg_right
          (hspec_le.trans (mul_le_mul_of_nonneg_left hB_sq_le (by positivity))) hH_pos.le
    _ = 768 * (C_d + 1) ^ 2 * (X₀ : ℝ) * (X₀ : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ 2 /
          ((H : ℝ) * (Real.log (X₀ : ℝ)) ^ (2 * b)) := by ring
    _ ≤ 768 * (C_d + 1) ^ 2 * (X₀ : ℝ) * ((H : ℝ) ^ 2 * (Real.log (X₀ : ℝ)) ^ (2 * B)) *
          (Real.log (X₀ : ℝ)) ^ 2 / ((H : ℝ) * (Real.log (X₀ : ℝ)) ^ (2 * b)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hX2_le (by positivity)) (sq_nonneg _)
    _ = 768 * (C_d + 1) ^ 2 * (H : ℝ) * (X₀ : ℝ) *
          ((Real.log (X₀ : ℝ)) ^ (2 * B + 2) / (Real.log (X₀ : ℝ)) ^ (2 * b)) := by
        have hpow_add : (Real.log (X₀ : ℝ)) ^ (2 * B) * (Real.log (X₀ : ℝ)) ^ 2 =
            (Real.log (X₀ : ℝ)) ^ (2 * B + 2) := by
          rw [Real.rpow_add hlog_pos, Real.rpow_two]
        have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
        have hL_ne : (Real.log (X₀ : ℝ)) ^ (2 * b) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
        field_simp [hH_ne, hL_ne]
        rw [← hpow_add]; ring
    _ ≤ (768 * (C_d + 1) ^ 2 + 1) * (H : ℝ) * (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ (A + 2) := by
        have hpow_split : (Real.log (X₀ : ℝ)) ^ (2 * b) =
            (Real.log (X₀ : ℝ)) ^ (2 * B + 2) * (Real.log (X₀ : ℝ)) ^ (A + 4) := by
          rw [← Real.rpow_add hlog_pos]; congr 1; dsimp [b]; ring
        rw [hpow_split]
        have hL1 : (Real.log (X₀ : ℝ)) ^ (2 * B + 2) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
        have hLA4 : (Real.log (X₀ : ℝ)) ^ (A + 2) ≤ (Real.log (X₀ : ℝ)) ^ (A + 4) :=
          Real.rpow_le_rpow_of_exponent_le hl (by linarith)
        have hdiv_canc : (Real.log (X₀ : ℝ)) ^ (2 * B + 2) /
            ((Real.log (X₀ : ℝ)) ^ (2 * B + 2) * (Real.log (X₀ : ℝ)) ^ (A + 4)) =
            1 / (Real.log (X₀ : ℝ)) ^ (A + 4) := by
          field_simp [hL1, (Real.rpow_pos_of_pos hlog_pos (A + 4)).ne']
        rw [hdiv_canc, mul_one_div]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hH_pos.le) hX₀_pos.le)
          (Real.rpow_pos_of_pos hlog_pos (A + 2)) hLA4

/-- Unconditional ZFC short-interval `S_{2, 1}^{stat}` variance bound (`Paper 7`, Theorem 1.5(i),
    `eq:I1-ZFC-L2` second bound across `X₀ / (log X₀)^B ≤ H ≤ X₀`). -/
theorem unconditional_subdyadic_S21_short_variance {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X₀ : ℕ in atTop,
      ∀ H ∈ Icc 1 X₀, (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ B ≤ (H : ℝ) →
        (∑ h ∈ Icc 0 H, |S2 (X₀ + h) 1 (X₀ + h - 2)| ^ 2) ≤
          C * (H : ℝ) * (X₀ : ℝ) ^ 2 / (Real.log (X₀ : ℝ)) ^ A := by
  obtain ⟨C₀, hC₀, hsup⟩ := unconditional_subdyadic_fejer_supremum hA hB
  refine ⟨16 * C₀, by positivity, ?_⟩
  filter_upwards [hsup, absorb A] with X₀ hsup_X hxA H hHI hH_lo
  obtain ⟨hH1, hHX₀⟩ := mem_Icc.mp hHI
  exact Paper7ShortInterval.short_interval_S21_variance_from_fejer
    (by have := hxA.1; omega) hxA.2.1 hH1 hHX₀ hC₀.le (hsup_X H hHI hH_lo)

/- ### 2. Complete Finite-Probability 1-Dependent Bernoulli Block-Coin Existence Theorem -/

theorem exp_le_one_add_id_add_sq {t : ℝ} (_ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  let g (u : ℝ) : ℝ := (1 + u + u ^ 2) * Real.exp (-u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * (1 - u) * Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2) (1 + 2 * u) u := by
      simpa [pow_one] using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).add
        (hasDerivAt_pow 2 u)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
    convert h1.mul h2 using 1; ring
  have hg_cont : Continuous fun u : ℝ => u * (1 - u) * Real.exp (-u) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul (Real.continuous_exp.comp continuous_neg)
  have hg0 : g 0 = 1 := by simp [g]
  have hge1 : 1 ≤ g t := by
    by_cases ht0 : 0 ≤ t
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hg_deriv u) (hg_cont.intervalIntegrable 0 t)
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, u * (1 - u) * Real.exp (-u) :=
        intervalIntegral.integral_nonneg ht0 fun u hu =>
          mul_nonneg (mul_nonneg hu.1 (by linarith [hu.2])) (Real.exp_pos _).le
      linarith
    · have hle0 : t ≤ 0 := (not_le.mp ht0).le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hg_deriv u) (hg_cont.intervalIntegrable t 0)
      have hnp : (∫ u in t..(0 : ℝ), u * (1 - u) * Real.exp (-u)) ≤ 0 := by
        have hneg_nn : 0 ≤ ∫ u in t..(0 : ℝ), -(u * (1 - u) * Real.exp (-u)) :=
          intervalIntegral.integral_nonneg hle0 fun u hu => by
            have : u * (1 - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu.2 (by linarith [hu.2])
            exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos _).le)
        rw [intervalIntegral.integral_neg] at hneg_nn
        linarith
      linarith
  have hmul := mul_le_mul_of_nonneg_right hge1 (Real.exp_pos t).le
  dsimp [g] at hmul
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

theorem cosh_le_exp_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · obtain ⟨h1, h2⟩ := abs_le.mp hx
    have he1 := exp_le_one_add_id_add_sq h1 h2
    have he2 := exp_le_one_add_id_add_sq (by linarith : -1 ≤ -x) (by linarith : -x ≤ 1)
    have havg : (Real.exp x + Real.exp (-x)) / 2 ≤ 1 + x ^ 2 := by linarith
    exact havg.trans ((by linarith : 1 + x ^ 2 ≤ x ^ 2 + 1).trans (Real.add_one_le_exp (x ^ 2)))
  · have hgt : 1 < |x| := not_le.mp hx
    have hsq_ge : |x| ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have he1 : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr ((le_abs_self x).trans hsq_ge)
    have he2 : Real.exp (-x) ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr ((neg_le_abs x).trans hsq_ge)
    linarith

theorem centered_bool_mgf_le (Y : Bool → ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (hmean : Y true + Y false = 0) (hbd : ∀ b : Bool, |Y b| ≤ c) (t : ℝ) :
    (Real.exp (t * Y true) + Real.exp (t * Y false)) / 2 ≤ Real.exp (t ^ 2 * c ^ 2) := by
  have hYf : Y false = -Y true := by linarith
  rw [hYf, mul_neg]
  refine (cosh_le_exp_sq (t * Y true)).trans (Real.exp_le_exp.mpr ?_)
  have h1 : |t * Y true| ≤ |t| * c := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd true) (abs_nonneg t)
  calc (t * Y true) ^ 2 = |t * Y true| ^ 2 := (sq_abs _).symm
    _ ≤ (|t| * c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = t ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]

theorem centered_bool_pair_mgf_le (Y : Bool × Bool → ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (hmean : Y (true, true) + Y (true, false) + Y (false, true) + Y (false, false) = 0)
    (hbd : ∀ p : Bool × Bool, |Y p| ≤ c) (t : ℝ) :
    (Real.exp (t * Y (true, true)) + Real.exp (t * Y (true, false)) +
      Real.exp (t * Y (false, true)) + Real.exp (t * Y (false, false))) / 4 ≤
      Real.exp (2 * t ^ 2 * c ^ 2) := by
  have hc_nn : 0 ≤ c := (abs_nonneg _).trans (hbd (true, true))
  let m (b₁ : Bool) : ℝ := (Y (b₁, true) + Y (b₁, false)) / 2
  let d (b₁ : Bool) : ℝ := (Y (b₁, true) - Y (b₁, false)) / 2
  have hm_mean : m true + m false = 0 := by dsimp [m]; linarith
  have hm_bd : ∀ b₁ : Bool, |m b₁| ≤ c := fun b₁ => by
    dsimp [m]
    have h1 := hbd (b₁, true); have h2 := hbd (b₁, false)
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hd_bd : ∀ b₁ : Bool, |d b₁| ≤ c := fun b₁ => by
    dsimp [d]
    have h1 := hbd (b₁, true); have h2 := hbd (b₁, false)
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hrow : ∀ b₁ : Bool,
      (Real.exp (t * Y (b₁, true)) + Real.exp (t * Y (b₁, false))) / 2 ≤
        Real.exp (t * m b₁) * Real.exp (t ^ 2 * c ^ 2) := by
    intro b₁
    have hYt : Y (b₁, true) = m b₁ + d b₁ := by dsimp [m, d]; ring
    have hYf : Y (b₁, false) = m b₁ - d b₁ := by dsimp [m, d]; ring
    rw [hYt, hYf, mul_add, mul_sub, Real.exp_add, sub_eq_add_neg, Real.exp_add]
    have hfact : (Real.exp (t * m b₁) * Real.exp (t * d b₁) +
        Real.exp (t * m b₁) * Real.exp (-(t * d b₁))) / 2 =
        Real.exp (t * m b₁) * ((Real.exp (t * d b₁) + Real.exp (-(t * d b₁))) / 2) := by ring
    rw [hfact]
    refine mul_le_mul_of_nonneg_left ((cosh_le_exp_sq (t * d b₁)).trans (Real.exp_le_exp.mpr ?_))
      (Real.exp_pos _).le
    have h1 : |t * d b₁| ≤ |t| * c := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_bd b₁) (abs_nonneg t)
    calc (t * d b₁) ^ 2 = |t * d b₁| ^ 2 := (sq_abs _).symm
      _ ≤ (|t| * c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = t ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]
  have hm_mgf := centered_bool_mgf_le m hc_nn hm_mean hm_bd t
  calc (Real.exp (t * Y (true, true)) + Real.exp (t * Y (true, false)) +
          Real.exp (t * Y (false, true)) + Real.exp (t * Y (false, false))) / 4
      = ((Real.exp (t * Y (true, true)) + Real.exp (t * Y (true, false))) / 2 +
          (Real.exp (t * Y (false, true)) + Real.exp (t * Y (false, false))) / 2) / 2 := by ring
    _ ≤ (Real.exp (t * m true) * Real.exp (t ^ 2 * c ^ 2) +
          Real.exp (t * m false) * Real.exp (t ^ 2 * c ^ 2)) / 2 := by
        linarith [hrow true, hrow false]
    _ = ((Real.exp (t * m true) + Real.exp (t * m false)) / 2) * Real.exp (t ^ 2 * c ^ 2) := by ring
    _ ≤ Real.exp (t ^ 2 * c ^ 2) * Real.exp (t ^ 2 * c ^ 2) :=
        mul_le_mul_of_nonneg_right hm_mgf (Real.exp_pos _).le
    _ = Real.exp (2 * t ^ 2 * c ^ 2) := by rw [← Real.exp_add]; congr 1; ring

def flip2 {K : ℕ} (p₁ p₂ : Fin K) (b₁ b₂ : Bool) (om : Fin K → Bool) (x : Fin K) : Bool :=
  if x = p₁ then Bool.xor b₁ (om x) else if x = p₂ then Bool.xor b₂ (om x) else om x

theorem flip2_involutive {K : ℕ} (p₁ p₂ : Fin K) (b₁ b₂ : Bool) (om : Fin K → Bool) :
    flip2 p₁ p₂ b₁ b₂ (flip2 p₁ p₂ b₁ b₂ om) = om := by
  funext x
  unfold flip2
  by_cases h1 : x = p₁
  · rw [if_pos h1, if_pos h1]
    cases b₁ <;> cases om x <;> rfl
  · by_cases h2 : x = p₂
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      cases b₂ <;> cases om x <;> rfl
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

theorem bool_xor_sum4 (f : Bool × Bool → ℝ) (u₁ u₂ : Bool) :
    f (Bool.xor true u₁, Bool.xor true u₂) + f (Bool.xor true u₁, Bool.xor false u₂) +
      f (Bool.xor false u₁, Bool.xor true u₂) + f (Bool.xor false u₁, Bool.xor false u₂) =
    f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  cases u₁ <;> cases u₂
  · change f (true, true) + f (true, false) + f (false, true) + f (false, false) = _; ring
  · change f (true, false) + f (true, true) + f (false, false) + f (false, true) = _; ring
  · change f (false, true) + f (false, false) + f (true, true) + f (true, false) = _; ring
  · change f (false, false) + f (false, true) + f (true, false) + f (true, true) = _; ring

theorem injective_pair_sum_mgf_le {K : ℕ} :
    ∀ (r : ℕ) (emb : Fin (2 * r) → Fin K),
      Function.Injective emb →
      ∀ (Y : ℕ → Bool × Bool → ℝ) (c : ℕ → ℝ),
        (∀ i < r, 0 ≤ c i) →
        (∀ i < r, Y i (true, true) + Y i (true, false) + Y i (false, true) + Y i (false, false) = 0) →
        (∀ i < r, ∀ p : Bool × Bool, |Y i p| ≤ c i) →
        ∀ t : ℝ,
          (∑ om : Fin K → Bool,
            Real.exp (t * ∑ i : Fin r,
              Y i.val (om (emb ⟨2 * i.val, by omega⟩), om (emb ⟨2 * i.val + 1, by omega⟩)))) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * ∑ i ∈ range r, (c i) ^ 2)
  | 0, _, _, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, sum_empty, mul_zero, Real.exp_zero, sum_const,
        card_univ, nsmul_eq_mul, mul_one, range_zero, le_rfl]
  | r + 1, emb, hinj, Y, c, hc, hmean, hbd, t => by
      let p₁ : Fin K := emb ⟨2 * r, by omega⟩
      let p₂ : Fin K := emb ⟨2 * r + 1, by omega⟩
      have hp12 : p₁ ≠ p₂ := fun heq => by
        have := hinj heq; simp only [Fin.mk.injEq] at this; omega
      let emb₀ : Fin (2 * r) → Fin K := fun j => emb ⟨j.val, by omega⟩
      have hinj₀ : Function.Injective emb₀ := fun j₁ j₂ heq =>
        Fin.ext (by simpa only [Fin.mk.injEq] using hinj heq)
      let F (om : Fin K → Bool) : ℝ :=
        Real.exp (t * ∑ i : Fin (r + 1),
          Y i.val (om (emb ⟨2 * i.val, by omega⟩), om (emb ⟨2 * i.val + 1, by omega⟩)))
      let F₀ (om : Fin K → Bool) : ℝ :=
        Real.exp (t * ∑ i : Fin r,
          Y i.val (om (emb₀ ⟨2 * i.val, by omega⟩), om (emb₀ ⟨2 * i.val + 1, by omega⟩)))
      have hflip_inv : ∀ (b₁ b₂ : Bool), (∑ om : Fin K → Bool, F om) =
          ∑ om : Fin K → Bool, F (flip2 p₁ p₂ b₁ b₂ om) := fun b₁ b₂ =>
        sum_bij' (fun om _ => flip2 p₁ p₂ b₁ b₂ om) (fun om _ => flip2 p₁ p₂ b₁ b₂ om)
          (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
          (fun om _ => flip2_involutive p₁ p₂ b₁ b₂ om)
          (fun om _ => flip2_involutive p₁ p₂ b₁ b₂ om)
          (fun om _ => by dsimp only; rw [flip2_involutive])
      have havg4 : (∑ om : Fin K → Bool, F om) =
          ∑ om : Fin K → Bool,
            ((F (flip2 p₁ p₂ true true om) + F (flip2 p₁ p₂ true false om) +
              F (flip2 p₁ p₂ false true om) + F (flip2 p₁ p₂ false false om)) / 4) := by
        have h4 : 4 * (∑ om : Fin K → Bool, F om) =
            (∑ om, F (flip2 p₁ p₂ true true om)) + (∑ om, F (flip2 p₁ p₂ true false om)) +
            (∑ om, F (flip2 p₁ p₂ false true om)) + (∑ om, F (flip2 p₁ p₂ false false om)) := by
          rw [← hflip_inv true true, ← hflip_inv true false,
            ← hflip_inv false true, ← hflip_inv false false]; ring
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib] at h4
        rw [← sum_div]; linarith
      have hper_om : ∀ om : Fin K → Bool,
          (F (flip2 p₁ p₂ true true om) + F (flip2 p₁ p₂ true false om) +
            F (flip2 p₁ p₂ false true om) + F (flip2 p₁ p₂ false false om)) / 4 ≤
          F₀ om * Real.exp (2 * t ^ 2 * (c r) ^ 2) := by
        intro om
        have hF_split : ∀ b₁ b₂ : Bool,
            F (flip2 p₁ p₂ b₁ b₂ om) =
              F₀ om * Real.exp (t * Y r (Bool.xor b₁ (om p₁), Bool.xor b₂ (om p₂))) := by
          intro b₁ b₂
          dsimp [F, F₀]
          rw [Fin.sum_univ_castSucc, mul_add, Real.exp_add]
          congr 2
          · congr 1
            refine sum_congr rfl fun i _ => ?_
            have h1a : emb ⟨2 * i.val, by omega⟩ ≠ p₁ := fun h => by
              have := hinj h; simp only [Fin.mk.injEq] at this; omega
            have h1b : emb ⟨2 * i.val, by omega⟩ ≠ p₂ := fun h => by
              have := hinj h; simp only [Fin.mk.injEq] at this; omega
            have h2a : emb ⟨2 * i.val + 1, by omega⟩ ≠ p₁ := fun h => by
              have := hinj h; simp only [Fin.mk.injEq] at this; omega
            have h2b : emb ⟨2 * i.val + 1, by omega⟩ ≠ p₂ := fun h => by
              have := hinj h; simp only [Fin.mk.injEq] at this; omega
            dsimp [emb₀, Fin.castSucc]
            unfold flip2
            rw [if_neg h1a, if_neg h1b, if_neg h2a, if_neg h2b]
          · dsimp [Fin.last]
            change t * Y r (flip2 p₁ p₂ b₁ b₂ om p₁, flip2 p₁ p₂ b₁ b₂ om p₂) = _
            unfold flip2
            rw [if_pos rfl, if_neg hp12.symm, if_pos rfl]
        rw [hF_split true true, hF_split true false, hF_split false true, hF_split false false]
        have hfact : (F₀ om * Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor true (om p₂))) +
            F₀ om * Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor false (om p₂))) +
            F₀ om * Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor true (om p₂))) +
            F₀ om * Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor false (om p₂)))) / 4 =
            F₀ om * ((Real.exp (t * Y r (true, true)) + Real.exp (t * Y r (true, false)) +
              Real.exp (t * Y r (false, true)) + Real.exp (t * Y r (false, false))) / 4) := by
          have hs : Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor true (om p₂))) +
              Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor false (om p₂))) +
              Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor true (om p₂))) +
              Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor false (om p₂))) =
              Real.exp (t * Y r (true, true)) + Real.exp (t * Y r (true, false)) +
              Real.exp (t * Y r (false, true)) + Real.exp (t * Y r (false, false)) :=
            bool_xor_sum4 (fun p => Real.exp (t * Y r p)) (om p₁) (om p₂)
          have hring : (F₀ om * Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor true (om p₂))) +
              F₀ om * Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor false (om p₂))) +
              F₀ om * Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor true (om p₂))) +
              F₀ om * Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor false (om p₂)))) / 4 =
              F₀ om * ((Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor true (om p₂))) +
                Real.exp (t * Y r (Bool.xor true (om p₁), Bool.xor false (om p₂))) +
                Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor true (om p₂))) +
                Real.exp (t * Y r (Bool.xor false (om p₁), Bool.xor false (om p₂)))) / 4) := by ring
          rw [hring, hs]
        rw [hfact]
        exact mul_le_mul_of_nonneg_left
          (centered_bool_pair_mgf_le (Y r) (hc r (Nat.lt_succ_self r))
            (hmean r (Nat.lt_succ_self r)) (hbd r (Nat.lt_succ_self r)) t)
          (by dsimp [F₀]; positivity)
      have ih := injective_pair_sum_mgf_le r emb₀ hinj₀ Y c
        (fun i hi => hc i (Nat.lt_succ_of_lt hi))
        (fun i hi => hmean i (Nat.lt_succ_of_lt hi))
        (fun i hi => hbd i (Nat.lt_succ_of_lt hi)) t
      change (∑ om : Fin K → Bool, F om) ≤ _
      rw [havg4]
      calc (∑ om : Fin K → Bool, _)
          ≤ ∑ om : Fin K → Bool, F₀ om * Real.exp (2 * t ^ 2 * (c r) ^ 2) := sum_le_sum fun om _ => hper_om om
        _ = (∑ om : Fin K → Bool, F₀ om) * Real.exp (2 * t ^ 2 * (c r) ^ 2) := (sum_mul _ _ _).symm
        _ ≤ ((Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * ∑ i ∈ range r, (c i) ^ 2)) *
              Real.exp (2 * t ^ 2 * (c r) ^ 2) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = (Fintype.card (Fin K → Bool) : ℝ) *
              Real.exp (2 * t ^ 2 * ∑ i ∈ range (r + 1), (c i) ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, sum_range_succ]; congr 2; ring

def coinBit {K : ℕ} (om : Fin K → Bool) (k : ℕ) : ℝ :=
  if hk : k < K then (if om ⟨k, hk⟩ then 1 else 0) else 0

theorem coinBit_zero_or_one {K : ℕ} (om : Fin K → Bool) (k : ℕ) :
    coinBit om k = 0 ∨ coinBit om k = 1 := by
  unfold coinBit
  split_ifs <;> simp

/-- The 1-dependent Bernoulli block-coin prime sequence `b_n^{(H)}(om) ≥ 0` on strips of width `2H`
    around `M₀ := X₀ / 2` (`Paper 7`, Proof of Theorem 1.5(ii), line 390). -/
def blockCoinSeq (X₀ H K : ℕ) (om : Fin K → Bool) (n : ℕ) : ℝ :=
  if ¬ n.Prime then 0
  else if X₀ + 2 * H < n then 0
  else
    let M₀ := X₀ / 2
    if n + 2 * H ≤ M₀ then
      let k := (M₀ - n - 1) / (2 * H) + 1
      4 * Real.log (n : ℝ) * coinBit om k * coinBit om (k + 1)
    else if M₀ + 2 * H ≤ n then
      let m := (n - M₀ - 1) / (2 * H) + 1
      2 * Real.log (n : ℝ) * (1 - coinBit om m)
    else 0

theorem blockCoinSeq_nonneg (X₀ H K : ℕ) (om : Fin K → Bool) (n : ℕ) :
    0 ≤ blockCoinSeq X₀ H K om n := by
  unfold blockCoinSeq
  by_cases hnp : ¬ n.Prime
  · rw [if_pos hnp]
  · rw [if_neg hnp]
    have hp : n.Prime := not_not.mp hnp
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    by_cases hhi : X₀ + 2 * H < n
    · rw [if_pos hhi]
    · rw [if_neg hhi]
      dsimp only
      by_cases hleft : n + 2 * H ≤ X₀ / 2
      · rw [if_pos hleft]
        rcases coinBit_zero_or_one om ((X₀ / 2 - n - 1) / (2 * H) + 1) with h1 | h1 <;>
          rcases coinBit_zero_or_one om ((X₀ / 2 - n - 1) / (2 * H) + 1 + 1) with h2 | h2 <;>
          rw [h1, h2] <;> positivity
      · rw [if_neg hleft]
        by_cases hright : X₀ / 2 + 2 * H ≤ n
        · rw [if_pos hright]
          rcases coinBit_zero_or_one om ((n - X₀ / 2 - 1) / (2 * H) + 1) with h1 | h1 <;>
            rw [h1] <;> positivity
        · rw [if_neg hright]

theorem blockCoinSeq_not_prime (X₀ H K : ℕ) (om : Fin K → Bool) {n : ℕ} (hnp : ¬ n.Prime) :
    blockCoinSeq X₀ H K om n = 0 := by
  unfold blockCoinSeq; rw [if_pos hnp]

/-- Simultaneous Goldbach deletion across ALL `H` even targets `X₀ + 2h` (`1 ≤ h ≤ H`)
    for every coin outcome `om` (`Paper 7`, Theorem 1.5(ii), line 390). -/
theorem blockCoinSeq_simultaneous_goldbach_zero
    {X₀ H K : ℕ} (he : Even X₀) (hH1 : 1 ≤ H) (om : Fin K → Bool) :
    ∀ h ∈ Icc 1 H,
      (∑ n ∈ Icc 1 (X₀ + 2 * H - 1),
        blockCoinSeq X₀ H K om n * blockCoinSeq X₀ H K om (X₀ + 2 * h - n)) = 0 := by
  intro h hh
  obtain ⟨hh1, hhH⟩ := mem_Icc.mp hh
  obtain ⟨M₀, hX₀_eq⟩ := even_iff_two_dvd.mp he
  have hM₀_div : X₀ / 2 = M₀ := by rw [hX₀_eq, Nat.mul_div_right M₀ zero_lt_two]
  refine sum_eq_zero fun n hn => ?_
  by_cases hgt : X₀ + 2 * h ≤ n
  · have h0 : X₀ + 2 * h - n = 0 := Nat.sub_eq_zero_of_le hgt
    rw [h0, blockCoinSeq_not_prime X₀ H K om Nat.not_prime_zero, mul_zero]
  · have hn_lt : n < X₀ + 2 * h := not_le.mp hgt
    let r := X₀ + 2 * h - n
    have hsum_nr : n + r = 2 * M₀ + 2 * h := by dsimp [r]; omega
    -- Helper: whenever `a + b = 2 * M₀ + 2 * h` and `a + 2 * H ≤ M₀`, `b` lies in `B_k` or `B_{k+1}`.
    have hpair_zero : ∀ a b : ℕ, a + b = 2 * M₀ + 2 * h →
        blockCoinSeq X₀ H K om a * blockCoinSeq X₀ H K om b = 0 := by
      intro a b hab
      unfold blockCoinSeq
      simp only [hM₀_div]
      by_cases hpa : ¬ a.Prime
      · rw [if_pos hpa, zero_mul]
      · by_cases hpb : ¬ b.Prime
        · rw [if_pos hpb, mul_zero]
        · rw [if_neg hpa, if_neg hpb]
          by_cases ha_hi : X₀ + 2 * H < a
          · rw [if_pos ha_hi, zero_mul]
          · by_cases hb_hi : X₀ + 2 * H < b
            · rw [if_pos hb_hi, mul_zero]
            · rw [if_neg ha_hi, if_neg hb_hi]
              by_cases ha_left : a + 2 * H ≤ M₀
              · rw [if_pos ha_left]
                have hb_not_left : ¬ (b + 2 * H ≤ M₀) := by omega
                have hb_right : M₀ + 2 * H ≤ b := by omega
                rw [if_neg hb_not_left, if_pos hb_right]
                let qa := (M₀ - a - 1) / (2 * H)
                let qb := (b - M₀ - 1) / (2 * H)
                let k := qa + 1
                let m := qb + 1
                have hk_div : 2 * H * qa + (M₀ - a - 1) % (2 * H) = M₀ - a - 1 :=
                  Nat.div_add_mod (M₀ - a - 1) (2 * H)
                have hk_mod : (M₀ - a - 1) % (2 * H) < 2 * H := Nat.mod_lt _ (by omega)
                have hkm : m = k ∨ m = k + 1 := by
                  have hqa_le : qa ≤ qb := by
                    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
                    rw [mul_comm]
                    omega
                  have hqb_lt : qb < qa + 2 := by
                    refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
                    rw [add_mul, mul_comm qa (2 * H)]
                    omega
                  rcases Nat.eq_or_lt_of_le hqa_le with heq | hlt
                  · left; dsimp [k, m]; rw [heq]
                  · right
                    have heq2 : qb = qa + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hqb_lt) hlt
                    dsimp [k, m]; rw [heq2]
                have hdel := GoldbachZfcReduction.block_coin_simultaneous_deletion_and_expectation
                  (Lp := Real.log (a : ℝ)) (Lr := Real.log (b : ℝ))
                  (coinBit_zero_or_one om k) (coinBit_zero_or_one om (k + 1))
                rcases hkm with hmk | hmk
                · change (4 * Real.log (a : ℝ) * coinBit om k * coinBit om (k + 1)) *
                      (2 * Real.log (b : ℝ) * (1 - coinBit om m)) = 0
                  rw [hmk]; exact hdel.1
                · change (4 * Real.log (a : ℝ) * coinBit om k * coinBit om (k + 1)) *
                      (2 * Real.log (b : ℝ) * (1 - coinBit om m)) = 0
                  rw [hmk]; exact hdel.2.1
              · rw [if_neg ha_left]
                by_cases ha_right : M₀ + 2 * H ≤ a
                · rw [if_pos ha_right]
                  by_cases hb_left : b + 2 * H ≤ M₀
                  · rw [if_pos hb_left]
                    let qb := (M₀ - b - 1) / (2 * H)
                    let qa := (a - M₀ - 1) / (2 * H)
                    let k := qb + 1
                    let m := qa + 1
                    have hk_div : 2 * H * qb + (M₀ - b - 1) % (2 * H) = M₀ - b - 1 :=
                      Nat.div_add_mod (M₀ - b - 1) (2 * H)
                    have hk_mod : (M₀ - b - 1) % (2 * H) < 2 * H := Nat.mod_lt _ (by omega)
                    have hkm : m = k ∨ m = k + 1 := by
                      have hqb_le : qb ≤ qa := by
                        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
                        rw [mul_comm]
                        omega
                      have hqa_lt : qa < qb + 2 := by
                        refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
                        rw [add_mul, mul_comm qb (2 * H)]
                        omega
                      rcases Nat.eq_or_lt_of_le hqb_le with heq | hlt
                      · left; dsimp [k, m]; rw [heq]
                      · right
                        have heq2 : qa = qb + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hqa_lt) hlt
                        dsimp [k, m]; rw [heq2]
                    have hdel := GoldbachZfcReduction.block_coin_simultaneous_deletion_and_expectation
                      (Lp := Real.log (b : ℝ)) (Lr := Real.log (a : ℝ))
                      (coinBit_zero_or_one om k) (coinBit_zero_or_one om (k + 1))
                    change (2 * Real.log (a : ℝ) * (1 - coinBit om m)) *
                      (4 * Real.log (b : ℝ) * coinBit om k * coinBit om (k + 1)) = 0
                    rw [mul_comm]
                    rcases hkm with hmk | hmk
                    · rw [hmk]; exact hdel.1
                    · rw [hmk]; exact hdel.2.1
                  · rw [if_neg hb_left]
                    have hb_not_right : ¬ (M₀ + 2 * H ≤ b) := by omega
                    rw [if_neg hb_not_right, mul_zero]
                · rw [if_neg ha_right, zero_mul]
    exact hpair_zero n r hsum_nr

/-- Complete unconditional ZFC proof of the 1-dependent Bernoulli block-coin barrier
    (`Paper 7`, Theorem 1.5(ii), lines 219 & 390):
    for any `D > 0` and any `1 ≤ H ≤ X₀ / (log X₀)^4`, there exists a prime-supported sequence
    `b : ℕ → ℝ` (`b n ≥ 0`) simultaneously deleting ALL Goldbach representations of `X₀ + 2h`
    (`1 ≤ h ≤ H`) while matching `vonMangoldt` within `O_D(√(X₀ H) (log X₀)^{3/2})` across any
    `M_tests ≤ X₀^D` bounded linear tests (`|f j n| ≤ 1`). -/
theorem block_coin_prime_deletion_existence {D : ℝ} (hD : 0 < D) :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ᶠ X₀ : ℕ in atTop, Even X₀ →
      ∀ H ∈ Icc 1 X₀, (H : ℝ) ≤ (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ 4 →
        ∀ (M_tests : ℕ) (f : ℕ → ℕ → ℝ),
          (M_tests : ℝ) ≤ (X₀ : ℝ) ^ D →
          (∀ j < M_tests, ∀ n ∈ Icc 1 (X₀ + 2 * H), |f j n| ≤ 1) →
          ∃ b : ℕ → ℝ,
            (∀ n, 0 ≤ b n) ∧
            (∀ n, ¬ n.Prime → b n = 0) ∧
            (∀ h ∈ Icc 1 H,
              ∑ n ∈ Icc 1 (X₀ + 2 * H - 1), b n * b (X₀ + 2 * h - n) = 0) ∧
            (∀ j < M_tests,
              |∑ n ∈ Icc 1 (X₀ + 2 * H), (b n - vonMangoldt n) * f j n| ≤
                C_D * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) *
                  (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2)) := by
  let C_tail : ℝ := 256 * Real.sqrt (D + 3)
  refine ⟨C_tail + 40, by dsimp [C_tail]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 64, absorb 4] with X₀ hX₀_64 hx4 he H hHI hH_hi M_tests f hM_pow hf_bd
  obtain ⟨hH1, hHX₀⟩ := mem_Icc.mp hHI
  have hl : 1 ≤ Real.log (X₀ : ℝ) := hx4.2.1
  have hlog_pos : 0 < Real.log (X₀ : ℝ) := by linarith
  have hX₀_pos : (0 : ℝ) < X₀ := by exact_mod_cast (show 0 < X₀ by omega)
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hlog4_ge : (2 : ℝ) ≤ Real.log (X₀ : ℝ) := by
    have h64 : (64 : ℝ) ≤ X₀ := by exact_mod_cast hX₀_64
    have hl2 : (Real.log 2 : ℝ) ≥ 1 / 2 := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 := exp_le_one_add_id_add_sq (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        linarith
      exact Real.le_log_iff_exp_le zero_lt_two |>.mpr this
    have h64_eq : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; ring
    have := Real.log_le_log (by norm_num) h64
    linarith
  let M₀ : ℕ := X₀ / 2
  let N_top : ℕ := X₀ + 2 * H
  let S_num : ℕ := X₀ / (2 * H) + 4
  let R_half : ℕ := S_num / 2 + 2
  let K : ℕ := 2 * R_half + 6
  have hN_le_3X : (N_top : ℝ) ≤ 3 * (X₀ : ℝ) := by
    dsimp [N_top]; push_cast; linarith [show (H : ℝ) ≤ X₀ by exact_mod_cast hHX₀]
  have hlogN_le : Real.log (N_top : ℝ) ≤ 2 * Real.log (X₀ : ℝ) := by
    have h3_le : 3 * (X₀ : ℝ) ≤ (X₀ : ℝ) ^ 2 := by
      have h3X : (3 : ℝ) ≤ X₀ := by exact_mod_cast (show 3 ≤ X₀ by omega)
      nlinarith only [h3X]
    calc Real.log (N_top : ℝ)
        ≤ Real.log ((X₀ : ℝ) ^ 2) := Real.log_le_log (by dsimp [N_top]; positivity) (hN_le_3X.trans h3_le)
      _ = 2 * Real.log (X₀ : ℝ) := by rw [Real.log_pow]; ring
  -- If `M_tests = 0`, any `om₀` works vacuously.
  by_cases hM0 : M_tests = 0
  · subst hM0
    let om₀ : Fin K → Bool := fun _ => false
    exact ⟨blockCoinSeq X₀ H K om₀,
      blockCoinSeq_nonneg X₀ H K om₀,
      fun _ hnp => blockCoinSeq_not_prime X₀ H K om₀ hnp,
      blockCoinSeq_simultaneous_goldbach_zero he hH1 om₀,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · have hM1 : 1 ≤ M_tests := Nat.pos_of_ne_zero hM0
    -- Partition `Icc 1 N_top` into deterministic center/non-prime bias and active prime strips `k ∈ Icc 2 (S_num + 1)`
    let Active := (Icc 1 N_top).filter
      (fun n => n.Prime ∧ (n + 2 * H ≤ M₀ ∨ M₀ + 2 * H ≤ n))
    have hdet_bias : ∀ j < M_tests,
        |(∑ n ∈ (Icc 1 N_top) \ Active, -vonMangoldt n * f j n)| ≤
          32 * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
      intro j hj
      let Collar_pr := (Icc 1 N_top).filter
        (fun n => n.Prime ∧ ¬ (n + 2 * H ≤ M₀ ∨ M₀ + 2 * H ≤ n))
      let NonPrime := (Icc 1 N_top).filter (fun n => ¬ n.Prime)
      have hsdiff_sub : (Icc 1 N_top) \ Active ⊆ Collar_pr ∪ NonPrime := by
        intro n hn
        obtain ⟨hI, hna⟩ := mem_sdiff.mp hn
        by_cases hp : n.Prime
        · exact mem_union_left _ (mem_filter.mpr ⟨hI, hp, fun ho => hna (mem_filter.mpr ⟨hI, hp, ho⟩)⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hI, hp⟩)
      have h1 : |∑ n ∈ (Icc 1 N_top) \ Active, -vonMangoldt n * f j n| ≤
          (∑ n ∈ Collar_pr, vonMangoldt n) + (∑ n ∈ NonPrime, vonMangoldt n) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hle : ∀ n ∈ (Icc 1 N_top) \ Active, |-vonMangoldt n * f j n| ≤ vonMangoldt n := by
          intro n hn
          rw [abs_mul, abs_neg, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_right vonMangoldt_nonneg (hf_bd j hj n (mem_sdiff.mp hn).1)
        refine (sum_le_sum hle).trans ?_
        have hunion_le : (∑ n ∈ Collar_pr ∪ NonPrime, vonMangoldt n) ≤
            (∑ n ∈ Collar_pr, vonMangoldt n) + (∑ n ∈ NonPrime, vonMangoldt n) := by
          have hsub_sd : (Collar_pr ∪ NonPrime) \ Collar_pr ⊆ NonPrime := fun x hx =>
            (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
          rw [← sum_sdiff (subset_union_left (s₁ := Collar_pr) (s₂ := NonPrime)), add_comm]
          exact add_le_add_left
            (sum_le_sum_of_subset_of_nonneg hsub_sd (fun _ _ _ => vonMangoldt_nonneg)) _
        exact (sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun _ _ _ => vonMangoldt_nonneg)).trans
          hunion_le
      -- Collar primes: `M₀ - 2H < n < M₀ + 2H` (`≤ 4H` integers, each `≤ 2 log X₀`)
      have hcollar_bd : (∑ n ∈ Collar_pr, vonMangoldt n) ≤
          8 * (H : ℝ) * Real.log (X₀ : ℝ) := by
        have hsub_c : Collar_pr ⊆ Icc (M₀ + 1 - 2 * H) (M₀ + 2 * H) := by
          intro n hn
          obtain ⟨_, _, hno⟩ := mem_filter.mp hn
          rw [not_or] at hno
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        have hcard_c : (Collar_pr.card : ℝ) ≤ 4 * (H : ℝ) := by
          have hc : Collar_pr.card ≤ 4 * H :=
            (card_le_card hsub_c).trans (by rw [Nat.card_Icc]; omega)
          exact_mod_cast hc
        refine (sum_le_card_nsmul _ _ (2 * Real.log (X₀ : ℝ)) fun n hn => ?_).trans ?_
        · obtain ⟨hn1, hnN⟩ := mem_Icc.mp (mem_filter.mp hn).1
          exact (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN))).trans hlogN_le
        · rw [nsmul_eq_mul]
          calc (Collar_pr.card : ℝ) * (2 * Real.log (X₀ : ℝ))
              ≤ (4 * (H : ℝ)) * (2 * Real.log (X₀ : ℝ)) := mul_le_mul_of_nonneg_right hcard_c (by positivity)
            _ = 8 * (H : ℝ) * Real.log (X₀ : ℝ) := by ring
      -- Proper prime powers in `NonPrime`: `≤ 12 * √X₀ * log X₀`
      have hnpr_bd : (∑ n ∈ NonPrime, vonMangoldt n) ≤
          12 * Real.sqrt (X₀ : ℝ) * Real.log (X₀ : ℝ) := by
        -- Filter `NonPrime` to `IsPrimePow` so `Squarefree n` is impossible
        have heq_pp : (∑ n ∈ NonPrime, vonMangoldt n) =
            ∑ n ∈ NonPrime.filter IsPrimePow, vonMangoldt n := by
          symm; apply sum_subset (filter_subset _ _)
          intro n _ hnot; rw [mem_filter] at hnot
          exact vonMangoldt_eq_zero_iff.mpr fun hpp => hnot ⟨by assumption, hpp⟩
        rw [heq_pp]
        have hsub_sf : NonPrime.filter IsPrimePow ⊆
            (Icc 1 N_top).filter (fun n => ¬ (Squarefree n ∧ Nat.Coprime n N_top)) := by
          intro n hn
          obtain ⟨hnp_m, hpp⟩ := mem_filter.mp hn
          obtain ⟨hI, hnp⟩ := mem_filter.mp hnp_m
          exact mem_filter.mpr ⟨hI, fun ⟨hsf, _⟩ =>
            hnp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)⟩
        have hN1 : 1 ≤ N_top := by dsimp [N_top]; omega
        have hlN : 1 ≤ Real.log (N_top : ℝ) :=
          hl.trans (Real.log_le_log hX₀_pos (by exact_mod_cast (Nat.le_add_right X₀ (2 * H))))
        have hpp := (sum_le_sum_of_subset_of_nonneg hsub_sf (fun _ _ _ => vonMangoldt_nonneg)).trans
          (proper_prime_powers_and_factors_sum_le hN1 hlN)
        have hsqN : (Nat.sqrt N_top : ℝ) ≤ 2 * Real.sqrt (X₀ : ℝ) := by
          have h1 : (Nat.sqrt N_top : ℝ) ≤ Real.sqrt (N_top : ℝ) :=
            Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N_top)
          have h2 : Real.sqrt (N_top : ℝ) ≤ Real.sqrt (4 * (X₀ : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
          exact h1.trans h2
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (X₀ : ℝ) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ X₀ by omega))
        calc (∑ n ∈ NonPrime.filter IsPrimePow, vonMangoldt n)
            ≤ (2 * (Nat.sqrt N_top : ℝ) + 1) * Real.log (N_top : ℝ) := hpp
          _ ≤ (2 * (2 * Real.sqrt (X₀ : ℝ)) + Real.sqrt (X₀ : ℝ)) * (2 * Real.log (X₀ : ℝ)) :=
              mul_le_mul (by linarith) hlogN_le (Real.log_nonneg (by exact_mod_cast hN1)) (by positivity)
          _ ≤ 12 * Real.sqrt (X₀ : ℝ) * Real.log (X₀ : ℝ) := by
              have hnn : 0 ≤ Real.sqrt (X₀ : ℝ) * Real.log (X₀ : ℝ) := by positivity
              nlinarith only [hnn]
      -- Both `8 H log X₀` (`H ≤ X₀ / (log X₀)^4`) and `12 √X₀ log X₀` are `≤ 16 √(X₀ H) (log X₀)^(3/2)`.
      have hH_le_rt : (H : ℝ) ≤ Real.sqrt ((X₀ : ℝ) * (H : ℝ)) / (Real.log (X₀ : ℝ)) ^ 2 := by
        have hsq : ((H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2) ^ 2 ≤ (X₀ : ℝ) * (H : ℝ) := by
          have h4 : ((Real.log (X₀ : ℝ)) ^ 2) ^ 2 = (Real.log (X₀ : ℝ)) ^ 4 := by ring
          have hmul := (le_div_iff₀ (pow_pos hlog_pos 4)).mp hH_hi
          calc ((H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2) ^ 2
              = (H : ℝ) * ((H : ℝ) * ((Real.log (X₀ : ℝ)) ^ 2) ^ 2) := by ring
            _ = (H : ℝ) * ((H : ℝ) * (Real.log (X₀ : ℝ)) ^ 4) := by rw [h4]
            _ ≤ (H : ℝ) * (X₀ : ℝ) := mul_le_mul_of_nonneg_left hmul hH_pos.le
            _ = (X₀ : ℝ) * (H : ℝ) := mul_comm _ _
        rw [le_div_iff₀ (by positivity)]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2)]
        exact Real.sqrt_le_sqrt hsq
      have hL_1_32 : Real.log (X₀ : ℝ) ≤ (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
        conv_lhs => rw [← Real.rpow_one (Real.log (X₀ : ℝ))]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      have hterm1 : 8 * (H : ℝ) * Real.log (X₀ : ℝ) ≤
          8 * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
        have hdiv_le : (H : ℝ) ≤ Real.sqrt ((X₀ : ℝ) * (H : ℝ)) :=
          hH_le_rt.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hL_1_32
          hlog_pos.le (by positivity)
      have hterm2 : 12 * Real.sqrt (X₀ : ℝ) * Real.log (X₀ : ℝ) ≤
          12 * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
        have hrt_X : Real.sqrt (X₀ : ℝ) ≤ Real.sqrt ((X₀ : ℝ) * (H : ℝ)) :=
          Real.sqrt_le_sqrt (le_mul_of_one_le_right hX₀_pos.le (by exact_mod_cast hH1))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrt_X (by norm_num)) hL_1_32
          hlog_pos.le (by positivity)
      have hrt_nn : 0 ≤ Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
        positivity
      linarith only [h1, hcollar_bd, hnpr_bd, hterm1, hterm2, hrt_nn]
    -- Group `Active` by strip index `stripIdx n ∈ Icc 1 (S_num + 1)`
    let stripIdx (n : ℕ) : ℕ :=
      if n + 2 * H ≤ M₀ then (M₀ - n - 1) / (2 * H) + 1
      else (n - M₀ - 1) / (2 * H) + 1
    have hidx_range1 : ∀ n ∈ Active, stripIdx n ∈ Icc 1 (S_num + 1) := by
      intro n hn
      obtain ⟨hI, _, _⟩ := mem_filter.mp hn
      obtain ⟨_, hnN⟩ := mem_Icc.mp hI
      dsimp [stripIdx]
      split_ifs with hleft
      · refine mem_Icc.mpr ⟨Nat.le_add_left 1 _, ?_⟩
        have h1 : (M₀ - n - 1) / (2 * H) ≤ X₀ / (2 * H) :=
          Nat.div_le_div_right (by dsimp [M₀]; omega)
        exact Nat.add_le_add_right (h1.trans (Nat.le_add_right _ 4)) 1
      · refine mem_Icc.mpr ⟨Nat.le_add_left 1 _, ?_⟩
        have hle_X2H : n - M₀ - 1 ≤ X₀ + 2 * H := by dsimp [N_top] at hnN; omega
        have h1 : (n - M₀ - 1) / (2 * H) ≤ X₀ / (2 * H) + 1 :=
          (Nat.div_le_div_right hle_X2H).trans_eq (Nat.add_div_right X₀ (by omega : 0 < 2 * H))
        exact Nat.add_le_add_right (h1.trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)) 1
    -- Each active strip `k ∈ Icc 1 (S_num + 1)` satisfies `k + 1 < K`
    have hk_lt_K : ∀ k ∈ Icc 1 (S_num + 1), k + 1 < K := by
      intro k hk
      have := (mem_Icc.mp hk).2
      dsimp [K, R_half, S_num] at *; omega
    -- Define the centered 2-coin variable `Y_strip j k : Bool × Bool → ℝ` for test `j` and strip `k`
    let b2 : Bool → ℝ := fun b => if b then 1 else 0
    let Y_strip (j k : ℕ) (p : Bool × Bool) : ℝ :=
      ∑ n ∈ Active.filter (fun n => stripIdx n = k),
        f j n * Real.log (n : ℝ) *
          (if n + 2 * H ≤ M₀ then 4 * b2 p.1 * b2 p.2 - 1 else 2 * (1 - b2 p.1) - 1)
    let c_strip (k : ℕ) : ℝ :=
      3 * ∑ n ∈ Active.filter (fun n => stripIdx n = k), Real.log (n : ℝ)
    have hc_strip_nn : ∀ k : ℕ, 0 ≤ c_strip k := fun k =>
      mul_nonneg (by norm_num) (sum_nonneg fun n hn =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hn).1).2.1.one_le))
    have hY_mean : ∀ j k : ℕ,
        Y_strip j k (true, true) + Y_strip j k (true, false) +
          Y_strip j k (false, true) + Y_strip j k (false, false) = 0 := by
      intro j k; dsimp [Y_strip, b2]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_eq_zero fun n _ => ?_
      split_ifs <;> ring
    have hY_bd : ∀ j < M_tests, ∀ k : ℕ, ∀ p : Bool × Bool, |Y_strip j k p| ≤ c_strip k := by
      intro j hj k p; dsimp [Y_strip, c_strip]
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      have hact := (mem_filter.mp hn).1
      have hI := (mem_filter.mp hact).1
      have hpr := (mem_filter.mp hact).2.1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hmult : |if n + 2 * H ≤ M₀ then 4 * b2 p.1 * b2 p.2 - 1 else 2 * (1 - b2 p.1) - 1| ≤ 3 := by
        rcases p with ⟨b₁, b₂⟩
        cases b₁ <;> cases b₂ <;> dsimp [b2] <;> split_ifs <;> norm_num
      rw [abs_mul, abs_mul, abs_of_nonneg hlog_nn]
      calc |f j n| * Real.log (n : ℝ) * _
          ≤ 1 * Real.log (n : ℝ) * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hf_bd j hj n hI) hlog_nn)
              hmult (abs_nonneg _) (by positivity)
        _ = 3 * Real.log (n : ℝ) := by ring
    -- Sum of `(c_strip k)^2` over all `k ∈ Icc 1 (S_num + 1)` is `≤ 864 * X₀ * H * (log X₀)^2`
    have hc_sq_sum : (∑ k ∈ Icc 1 (S_num + 1), (c_strip k) ^ 2) ≤
        864 * (X₀ : ℝ) * (H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2 := by
      have hc_max : ∀ k ∈ Icc 1 (S_num + 1), c_strip k ≤ 24 * (H : ℝ) * Real.log (X₀ : ℝ) := by
        intro k _
        dsimp [c_strip]
        let A_k := Active.filter (fun n => stripIdx n = k ∧ n + 2 * H ≤ M₀)
        let B_k := Active.filter (fun n => stripIdx n = k ∧ ¬ (n + 2 * H ≤ M₀))
        have hpart : Active.filter (fun n => stripIdx n = k) = A_k ∪ B_k := by
          ext n; simp only [A_k, B_k, mem_union, mem_filter]; tauto
        have hcard_A : A_k.card ≤ 2 * H := by
          have hinj_A : Set.InjOn (fun n => (M₀ - n - 1) % (2 * H)) A_k := by
            intro n₁ h₁ n₂ h₂ hmod
            dsimp at hmod
            obtain ⟨_, hk₁, hl₁⟩ := mem_filter.mp h₁
            obtain ⟨_, hk₂, hl₂⟩ := mem_filter.mp h₂
            dsimp [stripIdx] at hk₁ hk₂
            rw [if_pos hl₁] at hk₁; rw [if_pos hl₂] at hk₂
            have hq : (M₀ - n₁ - 1) / (2 * H) = (M₀ - n₂ - 1) / (2 * H) :=
              Nat.add_right_cancel (hk₁.trans hk₂.symm)
            have hd₁ := Nat.div_add_mod (M₀ - n₁ - 1) (2 * H)
            have hd₂ := Nat.div_add_mod (M₀ - n₂ - 1) (2 * H)
            have hsub_eq : M₀ - n₁ - 1 = M₀ - n₂ - 1 := by rw [← hd₁, ← hd₂, hq, hmod]
            omega
          have himg_A : A_k.image (fun n => (M₀ - n - 1) % (2 * H)) ⊆ range (2 * H) := by
            intro r hr; obtain ⟨n, _, rfl⟩ := mem_image.mp hr
            exact mem_range.mpr (Nat.mod_lt _ (by omega))
          rw [← card_image_of_injOn hinj_A]
          exact (card_le_card himg_A).trans_eq (card_range _)
        have hcard_B : B_k.card ≤ 2 * H := by
          have hinj_B : Set.InjOn (fun n => (n - M₀ - 1) % (2 * H)) B_k := by
            intro n₁ h₁ n₂ h₂ hmod
            dsimp at hmod
            obtain ⟨ha₁, hk₁, hl₁⟩ := mem_filter.mp h₁
            obtain ⟨ha₂, hk₂, hl₂⟩ := mem_filter.mp h₂
            have hr₁ : M₀ + 2 * H ≤ n₁ := (mem_filter.mp ha₁).2.2.resolve_left hl₁
            have hr₂ : M₀ + 2 * H ≤ n₂ := (mem_filter.mp ha₂).2.2.resolve_left hl₂
            dsimp [stripIdx] at hk₁ hk₂
            rw [if_neg hl₁] at hk₁; rw [if_neg hl₂] at hk₂
            have hq : (n₁ - M₀ - 1) / (2 * H) = (n₂ - M₀ - 1) / (2 * H) :=
              Nat.add_right_cancel (hk₁.trans hk₂.symm)
            have hd₁ := Nat.div_add_mod (n₁ - M₀ - 1) (2 * H)
            have hd₂ := Nat.div_add_mod (n₂ - M₀ - 1) (2 * H)
            have hsub_eq : n₁ - M₀ - 1 = n₂ - M₀ - 1 := by rw [← hd₁, ← hd₂, hq, hmod]
            omega
          have himg_B : B_k.image (fun n => (n - M₀ - 1) % (2 * H)) ⊆ range (2 * H) := by
            intro r hr; obtain ⟨n, _, rfl⟩ := mem_image.mp hr
            exact mem_range.mpr (Nat.mod_lt _ (by omega))
          rw [← card_image_of_injOn hinj_B]
          exact (card_le_card himg_B).trans_eq (card_range _)
        have hcard_tot : ((Active.filter (fun n => stripIdx n = k)).card : ℝ) ≤ 4 * (H : ℝ) := by
          have hc : (Active.filter (fun n => stripIdx n = k)).card ≤ 4 * H := by
            rw [hpart]; exact (card_union_le A_k B_k).trans (by omega)
          exact_mod_cast hc
        have hsum_le : (∑ n ∈ Active.filter (fun n => stripIdx n = k), Real.log (n : ℝ)) ≤
            (4 * (H : ℝ)) * (2 * Real.log (X₀ : ℝ)) := by
          refine (sum_le_card_nsmul _ _ (2 * Real.log (X₀ : ℝ)) fun n hn => ?_).trans ?_
          · obtain ⟨hn1, hnN⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
            exact (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)).trans hlogN_le
          · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard_tot (by positivity)
        linarith
      have hc_l1 : (∑ k ∈ Icc 1 (S_num + 1), c_strip k) ≤ 36 * (X₀ : ℝ) * Real.log (X₀ : ℝ) := by
        dsimp [c_strip]
        rw [← mul_sum, Finset.sum_fiberwise_of_maps_to hidx_range1]
        have hact_le : (∑ n ∈ Active, Real.log (n : ℝ)) ≤ 12 * (X₀ : ℝ) * Real.log (X₀ : ℝ) := by
          refine (sum_le_card_nsmul _ _ (2 * Real.log (X₀ : ℝ)) fun n hn => ?_).trans ?_
          · obtain ⟨hn1, hnN⟩ := mem_Icc.mp (mem_filter.mp hn).1
            exact (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)).trans hlogN_le
          · rw [nsmul_eq_mul]
            have hc : (Active.card : ℝ) ≤ 6 * (X₀ : ℝ) := by
              have h1 : (Active.card : ℝ) ≤ (N_top : ℝ) := by
                have : Active.card ≤ N_top := (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Icc])
                exact_mod_cast this
              linarith
            calc (Active.card : ℝ) * (2 * Real.log (X₀ : ℝ))
                ≤ (6 * (X₀ : ℝ)) * (2 * Real.log (X₀ : ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
              _ = 12 * (X₀ : ℝ) * Real.log (X₀ : ℝ) := by ring
        linarith
      calc (∑ k ∈ Icc 1 (S_num + 1), (c_strip k) ^ 2)
          ≤ ∑ k ∈ Icc 1 (S_num + 1), (24 * (H : ℝ) * Real.log (X₀ : ℝ)) * c_strip k :=
            sum_le_sum fun k hk => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hc_max k hk) (hc_strip_nn k)
        _ = (24 * (H : ℝ) * Real.log (X₀ : ℝ)) * ∑ k ∈ Icc 1 (S_num + 1), c_strip k := (mul_sum _ _ _).symm
        _ ≤ (24 * (H : ℝ) * Real.log (X₀ : ℝ)) * (36 * (X₀ : ℝ) * Real.log (X₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hc_l1 (by positivity)
        _ = 864 * (X₀ : ℝ) * (H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2 := by ring
    -- Exact decomposition of `∑ n ∈ Active, (blockCoinSeq X₀ H K ω n - vonMangoldt n) * f j n`
    -- into `S_even j ω + S_odd j ω` across `i < R_half`
    let cIdx (k : ℕ) : Fin K :=
      if hk : k < K then ⟨k, hk⟩ else ⟨0, by dsimp [K]; omega⟩
    have hcIdx_eq : ∀ (k : ℕ) (hk : k < K), cIdx k = ⟨k, hk⟩ := fun k hk => by
      dsimp [cIdx]; rw [dif_pos hk]
    let emb_even : Fin (2 * R_half) → Fin K := fun t => cIdx (t.val + 1)
    let emb_odd : Fin (2 * R_half) → Fin K := fun t => cIdx (t.val + 2)
    have hinj_even : Function.Injective emb_even := by
      intro t₁ t₂ heq
      have h1 : t₁.val + 1 < K := by dsimp [K]; omega
      have h2 : t₂.val + 1 < K := by dsimp [K]; omega
      dsimp [emb_even] at heq
      rw [hcIdx_eq _ h1, hcIdx_eq _ h2, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    have hinj_odd : Function.Injective emb_odd := by
      intro t₁ t₂ heq
      have h1 : t₁.val + 2 < K := by dsimp [K]; omega
      have h2 : t₂.val + 2 < K := by dsimp [K]; omega
      dsimp [emb_odd] at heq
      rw [hcIdx_eq _ h1, hcIdx_eq _ h2, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    let S_even (j : ℕ) (om : Fin K → Bool) : ℝ :=
      ∑ i : Fin R_half,
        Y_strip j (2 * i.val + 1)
          (om (emb_even ⟨2 * i.val, by omega⟩), om (emb_even ⟨2 * i.val + 1, by omega⟩))
    let S_odd (j : ℕ) (om : Fin K → Bool) : ℝ :=
      ∑ i : Fin R_half,
        Y_strip j (2 * i.val + 2)
          (om (emb_odd ⟨2 * i.val, by omega⟩), om (emb_odd ⟨2 * i.val + 1, by omega⟩))
    have hact_split : ∀ j < M_tests, ∀ om : Fin K → Bool,
        (∑ n ∈ Active, (blockCoinSeq X₀ H K om n - vonMangoldt n) * f j n) =
          S_even j om + S_odd j om := by
      intro j _ om
      have hpt : ∀ n ∈ Active,
          (blockCoinSeq X₀ H K om n - vonMangoldt n) * f j n =
            f j n * Real.log (n : ℝ) *
              (if n + 2 * H ≤ M₀ then
                4 * b2 (om (cIdx (stripIdx n))) * b2 (om (cIdx (stripIdx n + 1))) - 1
               else
                2 * (1 - b2 (om (cIdx (stripIdx n)))) - 1) := by
        intro n hn
        obtain ⟨hI, hpr, hlr⟩ := mem_filter.mp hn
        obtain ⟨_, hnN⟩ := mem_Icc.mp hI
        have hk2 := hk_lt_K _ (hidx_range1 n hn)
        have hk1 := (Nat.lt_succ_self _).trans hk2
        rw [vonMangoldt_apply_prime hpr, hcIdx_eq _ hk1, hcIdx_eq _ hk2]
        unfold blockCoinSeq
        have hM₀_eq : X₀ / 2 = M₀ := rfl
        simp only [not_not.mpr hpr, if_false, show ¬ (X₀ + 2 * H < n) from not_lt.mpr hnN, hM₀_eq]
        by_cases hleft : n + 2 * H ≤ M₀
        · rw [if_pos hleft, if_pos hleft]
          have hidx_eq : (M₀ - n - 1) / (2 * H) + 1 = stripIdx n := by dsimp [stripIdx]; rw [if_pos hleft]
          simp only [hidx_eq, coinBit, hk1, hk2, dite_true, b2]
          ring
        · have hright : M₀ + 2 * H ≤ n := hlr.resolve_left hleft
          rw [if_neg hleft, if_pos hright, if_neg hleft]
          have hidx_eq : (n - M₀ - 1) / (2 * H) + 1 = stripIdx n := by dsimp [stripIdx]; rw [if_neg hleft]
          simp only [hidx_eq, coinBit, hk1, dite_true, b2]
          ring
      rw [sum_congr rfl hpt]
      have hsub_R : Icc 1 (S_num + 1) ⊆ Icc 1 (2 * R_half) :=
        Icc_subset_Icc le_rfl (by dsimp [R_half]; omega)
      have hidx_2R : ∀ n ∈ Active, stripIdx n ∈ Icc 1 (2 * R_half) :=
        fun n hn => hsub_R (hidx_range1 n hn)
      rw [← Finset.sum_fiberwise_of_maps_to hidx_2R]
      have hrw : (∑ k ∈ Icc 1 (2 * R_half),
          ∑ n ∈ Active.filter (fun n => stripIdx n = k),
            f j n * Real.log (n : ℝ) *
              (if n + 2 * H ≤ M₀ then
                4 * b2 (om (cIdx (stripIdx n))) * b2 (om (cIdx (stripIdx n + 1))) - 1
               else
                2 * (1 - b2 (om (cIdx (stripIdx n)))) - 1)) =
          ∑ k ∈ Icc 1 (2 * R_half), Y_strip j k (om (cIdx k), om (cIdx (k + 1))) := by
        refine sum_congr rfl fun k _ => ?_
        dsimp [Y_strip]
        refine sum_congr rfl fun n hn => ?_
        rw [(mem_filter.mp hn).2]
      rw [hrw]
      have hind : ∀ m : ℕ,
          (∑ k ∈ Icc 1 (2 * m), Y_strip j k (om (cIdx k), om (cIdx (k + 1)))) =
          (∑ i ∈ range m, Y_strip j (2 * i + 1) (om (cIdx (2 * i + 1)), om (cIdx (2 * i + 2)))) +
          (∑ i ∈ range m, Y_strip j (2 * i + 2) (om (cIdx (2 * i + 2)), om (cIdx (2 * i + 3)))) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hI_split : Icc 1 (2 * (m + 1)) = insert (2 * m + 2) (insert (2 * m + 1) (Icc 1 (2 * m))) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hI_split, sum_insert (by simp), sum_insert (by simp),
            ih, sum_range_succ, sum_range_succ]
          have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
          have h2 : 2 * m + 2 + 1 = 2 * m + 3 := by ring
          rw [h1, h2]; ring
      rw [hind R_half]
      dsimp [S_even, S_odd, emb_even, emb_odd]
      rw [Fin.sum_univ_eq_sum_range (fun i => Y_strip j (2 * i + 1) (om (cIdx (2 * i + 1)), om (cIdx (2 * i + 1 + 1)))),
        Fin.sum_univ_eq_sum_range (fun i => Y_strip j (2 * i + 2) (om (cIdx (2 * i + 2)), om (cIdx (2 * i + 1 + 2))))]
    -- Variance proxy bounds for odd and even strip sub-sums
    let V_sq : ℝ := 864 * (X₀ : ℝ) * (H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2
    have hV_pos : 0 < V_sq := by dsimp [V_sq]; positivity
    have hc_zero_gt : ∀ k : ℕ, S_num + 1 < k → c_strip k = 0 := by
      intro k hk_gt
      dsimp [c_strip]
      have hemp : Active.filter (fun n => stripIdx n = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn heq
        have := (mem_Icc.mp (hidx_range1 n hn)).2
        omega
      rw [hemp, sum_empty, mul_zero]
    have hc_even_sq : (∑ i ∈ range R_half, (c_strip (2 * i + 1)) ^ 2) ≤ V_sq := by
      let S_ev := (range R_half).filter (fun i => 2 * i + 1 ≤ S_num + 1)
      have hsupp : (∑ i ∈ range R_half, (c_strip (2 * i + 1)) ^ 2) =
          ∑ i ∈ S_ev, (c_strip (2 * i + 1)) ^ 2 := by
        symm; apply sum_subset (filter_subset _ _)
        intro i _ hnot; rw [mem_filter] at hnot
        have hgt : S_num + 1 < 2 * i + 1 := not_le.mp fun hle => hnot ⟨by assumption, hle⟩
        rw [hc_zero_gt _ hgt, zero_pow two_ne_zero]
      have hinj : Set.InjOn (fun i : ℕ => 2 * i + 1) S_ev := fun a _ b _ h => by dsimp at h; omega
      rw [hsupp, ← sum_image (f := fun k => (c_strip k) ^ 2) hinj]
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans hc_sq_sum
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨by omega, (mem_filter.mp hi).2⟩
    have hc_odd_sq : (∑ i ∈ range R_half, (c_strip (2 * i + 2)) ^ 2) ≤ V_sq := by
      let S_od := (range R_half).filter (fun i => 2 * i + 2 ≤ S_num + 1)
      have hsupp : (∑ i ∈ range R_half, (c_strip (2 * i + 2)) ^ 2) =
          ∑ i ∈ S_od, (c_strip (2 * i + 2)) ^ 2 := by
        symm; apply sum_subset (filter_subset _ _)
        intro i _ hnot; rw [mem_filter] at hnot
        have hgt : S_num + 1 < 2 * i + 2 := not_le.mp fun hle => hnot ⟨by assumption, hle⟩
        rw [hc_zero_gt _ hgt, zero_pow two_ne_zero]
      have hinj : Set.InjOn (fun i : ℕ => 2 * i + 2) S_od := fun a _ b _ h => by dsimp at h; omega
      rw [hsupp, ← sum_image (f := fun k => (c_strip k) ^ 2) hinj]
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans hc_sq_sum
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨by omega, (mem_filter.mp hi).2⟩
    -- Laplace parameter `t := τ_half / (4 * V_sq)` and Hoeffding tail probability bound
    let τ_half : ℝ := 128 * Real.sqrt (D + 3) *
      Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2)
    have hτ_pos : 0 < τ_half := by dsimp [τ_half]; positivity
    let t : ℝ := τ_half / (4 * V_sq)
    have ht_pos : 0 < t := div_pos hτ_pos (by positivity)
    have hexp_tail : Real.exp (2 * t ^ 2 * V_sq - t * τ_half) ≤ 1 / (X₀ : ℝ) ^ (D + 3) := by
      have hτ_sq : τ_half ^ 2 =
          16384 * (D + 3) * ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ 3 := by
        dsimp [τ_half]
        have hL3 : ((Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.log (X₀ : ℝ)) ^ 3 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le,
            show ((3 : ℝ) / 2) * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), hL3]
        ring
      have halg : 2 * t ^ 2 * V_sq - t * τ_half = -(τ_half ^ 2 / (8 * V_sq)) := by
        dsimp [t]
        field_simp [hV_pos.ne']
        ring
      have hratio : (D + 3) * Real.log (X₀ : ℝ) ≤ τ_half ^ 2 / (8 * V_sq) := by
        rw [le_div_iff₀ (by positivity)]
        rw [hτ_sq]; dsimp [V_sq]
        have hpos_prod : 0 < (D + 3) * ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ 3 := by positivity
        have h6912 : ((D + 3) * Real.log (X₀ : ℝ)) *
            (8 * (864 * (X₀ : ℝ) * (H : ℝ) * (Real.log (X₀ : ℝ)) ^ 2)) =
            6912 * ((D + 3) * ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ 3) := by ring
        rw [h6912]; linarith only [hpos_prod]
      rw [halg, one_div, ← Real.rpow_neg hX₀_pos.le, Real.rpow_def_of_pos hX₀_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    -- General finite-space Markov bound from MGF bound
    have hmarkov_tail : ∀ Z : (Fin K → Bool) → ℝ,
        (∑ om : Fin K → Bool, Real.exp (t * Z om)) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * V_sq) →
        (((univ.filter (fun om : Fin K → Bool => τ_half < Z om)).card : ℝ)) ≤
          (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) := by
      intro Z hmgf
      let Bad := univ.filter (fun om : Fin K → Bool => τ_half < Z om)
      have h1 : (Bad.card : ℝ) * Real.exp (t * τ_half) ≤ ∑ om ∈ Bad, Real.exp (t * Z om) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun om hom => Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_left (mem_filter.mp hom).2.le ht_pos.le
      have h2 : (∑ om ∈ Bad, Real.exp (t * Z om)) ≤ ∑ om : Fin K → Bool, Real.exp (t * Z om) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ Bad) fun _ _ _ => (Real.exp_pos _).le
      have h3 : (Bad.card : ℝ) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * V_sq - t * τ_half) := by
        rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
        exact h1.trans (h2.trans hmgf)
      exact h3.trans ((mul_le_mul_of_nonneg_left hexp_tail (Nat.cast_nonneg _)).trans_eq (mul_one_div _ _))
    -- Apply to the 4 tails (`± S_even j`, `± S_odd j`) for each test `j < M_tests`
    let Bad_j (j : ℕ) : Finset (Fin K → Bool) :=
      univ.filter (fun om => τ_half < |S_even j om| ∨ τ_half < |S_odd j om|)
    have hBad_j_card : ∀ j ∈ range M_tests,
        ((Bad_j j).card : ℝ) ≤
          4 * (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) := by
      intro j hj
      have hj_lt := mem_range.mp hj
      let B1 := univ.filter (fun om : Fin K → Bool => τ_half < S_even j om)
      let B2 := univ.filter (fun om : Fin K → Bool => τ_half < -S_even j om)
      let B3 := univ.filter (fun om : Fin K → Bool => τ_half < S_odd j om)
      let B4 := univ.filter (fun om : Fin K → Bool => τ_half < -S_odd j om)
      have hsub4 : Bad_j j ⊆ (B1 ∪ B2) ∪ (B3 ∪ B4) := by
        intro om hom
        simp only [Bad_j, B1, B2, B3, B4, mem_union, mem_filter, mem_univ, true_and, lt_abs] at hom ⊢
        tauto
      have hmgf1 : (∑ om : Fin K → Bool, Real.exp (t * S_even j om)) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * V_sq) := by
        refine (injective_pair_sum_mgf_le R_half emb_even hinj_even
          (fun i p => Y_strip j (2 * i + 1) p) (fun i => c_strip (2 * i + 1))
          (fun i _ => hc_strip_nn _) (fun i _ => hY_mean j _)
          (fun i _ => hY_bd j hj_lt _) t).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_even_sq (by positivity)))
          (Nat.cast_nonneg _)
      have hmgf2 : (∑ om : Fin K → Bool, Real.exp (t * (-S_even j om))) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * V_sq) := by
        have hneg_eq : ∀ om, t * (-S_even j om) =
            t * ∑ i : Fin R_half, (-Y_strip j (2 * i.val + 1)
              (om (emb_even ⟨2 * i.val, by omega⟩), om (emb_even ⟨2 * i.val + 1, by omega⟩))) :=
          fun om => by dsimp [S_even]; rw [sum_neg_distrib, mul_neg]
        simp_rw [hneg_eq]
        refine (injective_pair_sum_mgf_le R_half emb_even hinj_even
          (fun i p => -Y_strip j (2 * i + 1) p) (fun i => c_strip (2 * i + 1))
          (fun i _ => hc_strip_nn _)
          (fun i _ => by dsimp only; linarith only [hY_mean j (2 * i + 1)])
          (fun i _ p => by rw [abs_neg]; exact hY_bd j hj_lt _ p) t).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_even_sq (by positivity)))
          (Nat.cast_nonneg _)
      have hmgf3 : (∑ om : Fin K → Bool, Real.exp (t * S_odd j om)) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * V_sq) := by
        refine (injective_pair_sum_mgf_le R_half emb_odd hinj_odd
          (fun i p => Y_strip j (2 * i + 2) p) (fun i => c_strip (2 * i + 2))
          (fun i _ => hc_strip_nn _) (fun i _ => hY_mean j _)
          (fun i _ => hY_bd j hj_lt _) t).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_odd_sq (by positivity)))
          (Nat.cast_nonneg _)
      have hmgf4 : (∑ om : Fin K → Bool, Real.exp (t * (-S_odd j om))) ≤
          (Fintype.card (Fin K → Bool) : ℝ) * Real.exp (2 * t ^ 2 * V_sq) := by
        have hneg_eq : ∀ om, t * (-S_odd j om) =
            t * ∑ i : Fin R_half, (-Y_strip j (2 * i.val + 2)
              (om (emb_odd ⟨2 * i.val, by omega⟩), om (emb_odd ⟨2 * i.val + 1, by omega⟩))) :=
          fun om => by dsimp [S_odd]; rw [sum_neg_distrib, mul_neg]
        simp_rw [hneg_eq]
        refine (injective_pair_sum_mgf_le R_half emb_odd hinj_odd
          (fun i p => -Y_strip j (2 * i + 2) p) (fun i => c_strip (2 * i + 2))
          (fun i _ => hc_strip_nn _)
          (fun i _ => by dsimp only; linarith only [hY_mean j (2 * i + 2)])
          (fun i _ p => by rw [abs_neg]; exact hY_bd j hj_lt _ p) t).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_odd_sq (by positivity)))
          (Nat.cast_nonneg _)
      have hc1 : (B1.card : ℝ) ≤ (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) :=
        hmarkov_tail _ hmgf1
      have hc2 : (B2.card : ℝ) ≤ (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) :=
        hmarkov_tail _ hmgf2
      have hc3 : (B3.card : ℝ) ≤ (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) :=
        hmarkov_tail _ hmgf3
      have hc4 : (B4.card : ℝ) ≤ (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) :=
        hmarkov_tail _ hmgf4
      have hnat : (Bad_j j).card ≤ B1.card + B2.card + B3.card + B4.card := by
        have hu1 := (card_le_card hsub4).trans (card_union_le _ _)
        have hu2 := card_union_le B1 B2
        have hu3 := card_union_le B3 B4
        omega
      have hcast : ((Bad_j j).card : ℝ) ≤
          (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by exact_mod_cast hnat
      calc ((Bad_j j).card : ℝ)
          ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := hcast
        _ ≤ _ := add_le_add (add_le_add (add_le_add hc1 hc2) hc3) hc4
        _ = 4 * (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3) := by ring
    -- Finite union bound over all `M_tests ≤ X₀^D` tests
    let Bad_all : Finset (Fin K → Bool) := (range M_tests).biUnion Bad_j
    have hcard_pos : 0 < (Fintype.card (Fin K → Bool) : ℝ) := by
      have _hne : Nonempty (Fin K → Bool) := ⟨fun _ => false⟩
      exact_mod_cast Fintype.card_pos
    have hBad_lt : (Bad_all.card : ℝ) < (Fintype.card (Fin K → Bool) : ℝ) := by
      have h1 : (Bad_all.card : ℝ) ≤ ∑ j ∈ range M_tests, ((Bad_j j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : (∑ j ∈ range M_tests, ((Bad_j j).card : ℝ)) ≤
          (M_tests : ℝ) * (4 * (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3)) := by
        refine (sum_le_card_nsmul _ _ _ hBad_j_card).trans ?_
        rw [card_range, nsmul_eq_mul]
      have h4M_lt : 4 * (M_tests : ℝ) < (X₀ : ℝ) ^ (D + 3) := by
        have h64 : (64 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_64
        have hX3 : (4 : ℝ) < (X₀ : ℝ) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc (4 : ℝ) < (64 : ℝ) ^ 3 := by norm_num
            _ ≤ (X₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h64 3
        calc 4 * (M_tests : ℝ) ≤ 4 * (X₀ : ℝ) ^ D := mul_le_mul_of_nonneg_left hM_pow zero_le_four
          _ < (X₀ : ℝ) ^ (3 : ℝ) * (X₀ : ℝ) ^ D :=
              mul_lt_mul_of_pos_right hX3 (Real.rpow_pos_of_pos hX₀_pos D)
          _ = (X₀ : ℝ) ^ (D + 3) := by rw [← Real.rpow_add hX₀_pos, add_comm]
      have h3 : (M_tests : ℝ) * (4 * (Fintype.card (Fin K → Bool) : ℝ) / (X₀ : ℝ) ^ (D + 3)) <
          (Fintype.card (Fin K → Bool) : ℝ) := by
        rw [mul_div_assoc', div_lt_iff₀ (Real.rpow_pos_of_pos hX₀_pos (D + 3))]
        nlinarith only [h4M_lt, hcard_pos]
      exact (h1.trans h2).trans_lt h3
    have hgood_nonempty : (univ \ Bad_all).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub_u : (univ : Finset (Fin K → Bool)) ⊆ Bad_all := sdiff_eq_empty_iff_subset.mp hemp
      have hle_u : Fintype.card (Fin K → Bool) ≤ Bad_all.card := by
        simpa only [card_univ] using card_le_card hsub_u
      have hle_r : (Fintype.card (Fin K → Bool) : ℝ) ≤ (Bad_all.card : ℝ) := by exact_mod_cast hle_u
      linarith
    obtain ⟨om_good, hom_good⟩ := hgood_nonempty
    have hnot_bad : om_good ∉ Bad_all := (mem_sdiff.mp hom_good).2
    refine ⟨blockCoinSeq X₀ H K om_good,
      blockCoinSeq_nonneg X₀ H K om_good,
      fun _ hnp => blockCoinSeq_not_prime X₀ H K om_good hnp,
      blockCoinSeq_simultaneous_goldbach_zero he hH1 om_good, ?_⟩
    intro j hj
    have hj_not : om_good ∉ Bad_j j := fun h =>
      hnot_bad (mem_biUnion.mpr ⟨j, mem_range.mpr hj, h⟩)
    simp only [Bad_j, mem_filter, mem_univ, true_and, not_or, not_lt] at hj_not
    obtain ⟨hev_le, hod_le⟩ := hj_not
    have hpart_I : (∑ n ∈ Icc 1 N_top, (blockCoinSeq X₀ H K om_good n - vonMangoldt n) * f j n) =
        (∑ n ∈ (Icc 1 N_top) \ Active, -vonMangoldt n * f j n) +
        (∑ n ∈ Active, (blockCoinSeq X₀ H K om_good n - vonMangoldt n) * f j n) := by
      have hsub_A : Active ⊆ Icc 1 N_top := filter_subset _ _
      rw [← sum_sdiff hsub_A]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hI, hna⟩ := mem_sdiff.mp hn
      obtain ⟨_, hnN⟩ := mem_Icc.mp hI
      have hb0 : blockCoinSeq X₀ H K om_good n = 0 := by
        by_cases hp : n.Prime
        · have hno : ¬ (n + 2 * H ≤ M₀ ∨ M₀ + 2 * H ≤ n) :=
            fun ho => hna (mem_filter.mpr ⟨hI, hp, ho⟩)
          rw [not_or] at hno
          unfold blockCoinSeq
          have hM₀_eq : X₀ / 2 = M₀ := rfl
          rw [if_neg (not_not.mpr hp), if_neg (not_lt.mpr hnN), hM₀_eq, if_neg hno.1, if_neg hno.2]
        · exact blockCoinSeq_not_prime X₀ H K om_good hp
      rw [hb0, zero_sub]
    change |∑ n ∈ Icc 1 N_top, (blockCoinSeq X₀ H K om_good n - vonMangoldt n) * f j n| ≤ _
    rw [hpart_I, hact_split j hj om_good]
    have htri := (abs_add_le (∑ n ∈ (Icc 1 N_top) \ Active, -vonMangoldt n * f j n)
      (S_even j om_good + S_odd j om_good)).trans
      (add_le_add (hdet_bias j hj) ((abs_add_le _ _).trans (add_le_add hev_le hod_le)))
    have hrt_nn : 0 ≤ Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) := by
      positivity
    refine htri.trans ?_
    dsimp [τ_half, C_tail]
    have halg_end : 32 * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) +
        (128 * Real.sqrt (D + 3) * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2) +
          128 * Real.sqrt (D + 3) * Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2)) =
        (256 * Real.sqrt (D + 3) + 32) *
          (Real.sqrt ((X₀ : ℝ) * (H : ℝ)) * (Real.log (X₀ : ℝ)) ^ ((3 : ℝ) / 2)) := by ring
    rw [halg_end, mul_assoc (256 * Real.sqrt (D + 3) + 40)]
    exact mul_le_mul_of_nonneg_right (by linarith only []) hrt_nn

/- ### 3. Periodic `(2H)⁻¹`-Tube Translation Identity & Minor-Arc Cauchy-Schwarz Floor -/

/-- Exact 1-periodic local-tube translation identity (`Paper 7`, Proof of Theorem 1.5(i), line 381):
    for any continuous `1`-periodic function `G : ℝ → ℝ` and any half-width `δ : ℝ`,
    `∫ α in (0 : ℝ)..1, (∫ β in (α - δ)..(α + δ), G β) = 2 * δ * ∫ β in (0 : ℝ)..1, G β`. -/
theorem periodic_tube_double_integral_raw
    {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_per : Function.Periodic G 1) (δ : ℝ) :
    (∫ α in (0 : ℝ)..1, ∫ β in (α - δ)..(α + δ), G β) =
      2 * δ * ∫ β in (0 : ℝ)..1, G β := by
  let P (x : ℝ) : ℝ := ∫ β in (0 : ℝ)..x, G β
  let I₀ : ℝ := ∫ β in (0 : ℝ)..1, G β
  have hP_deriv : ∀ x : ℝ, HasDerivAt P (G x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 x)
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
  have hP_cont : Continuous P :=
    continuous_iff_continuousAt.mpr fun x => (hP_deriv x).continuousAt
  have hP_shift : ∀ x : ℝ, P (x + 1) - P x = I₀ := by
    intro x
    let Q (u : ℝ) : ℝ := P (u + 1) - P u
    have hQ_deriv : ∀ u : ℝ, HasDerivAt Q 0 u := fun u => by
      have h1 : HasDerivAt (fun y : ℝ => P (y + 1)) (G (u + 1)) u := by
        simpa using (hP_deriv (u + 1)).comp u ((hasDerivAt_id u).add (hasDerivAt_const u (1 : ℝ)))
      have h2 := h1.sub (hP_deriv u)
      rwa [hG_per u, sub_self] at h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hQ_deriv u) (continuous_const.intervalIntegrable 0 x)
    simp only [intervalIntegral.integral_zero] at hftc
    have hQ0 : Q 0 = I₀ := by dsimp [Q, P, I₀]; simp
    dsimp [Q] at hftc hQ0
    linarith
  have htube_eq : ∀ α : ℝ, (∫ β in (α - δ)..(α + δ), G β) = P (α + δ) - P (α - δ) := fun α => by
    have hadj : (∫ β in (0 : ℝ)..(α - δ), G β) + (∫ β in (α - δ)..(α + δ), G β) =
        ∫ β in (0 : ℝ)..(α + δ), G β :=
      intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable 0 (α - δ)) (hG_cont.intervalIntegrable (α - δ) (α + δ))
    dsimp [P]; linarith
  simp_rw [htube_eq]
  let F₂ (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, P u
  have hF₂_deriv : ∀ x : ℝ, HasDerivAt F₂ (P x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hP_cont.intervalIntegrable 0 x)
      (hP_cont.stronglyMeasurableAtFilter _ _) hP_cont.continuousAt
  have hR_lin : ∀ y : ℝ, (F₂ (y + 1) - F₂ y) - I₀ * y = F₂ 1 - F₂ 0 := by
    intro y
    let R (u : ℝ) : ℝ := (F₂ (u + 1) - F₂ u) - I₀ * u
    have hR_deriv : ∀ u : ℝ, HasDerivAt R 0 u := fun u => by
      have h1 : HasDerivAt (fun z : ℝ => F₂ (z + 1)) (P (u + 1)) u := by
        simpa using (hF₂_deriv (u + 1)).comp u ((hasDerivAt_id u).add (hasDerivAt_const u (1 : ℝ)))
      have h2 : HasDerivAt (fun z : ℝ => I₀ * z) I₀ u := by
        simpa using (hasDerivAt_id u).const_mul I₀
      have h3 := (h1.sub (hF₂_deriv u)).sub h2
      rwa [hP_shift u, sub_self] at h3
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hR_deriv u) (continuous_const.intervalIntegrable 0 y)
    simp only [intervalIntegral.integral_zero] at hftc
    dsimp [R] at hftc
    rw [zero_add, mul_zero, sub_zero] at hftc
    linarith
  have hint_plus : (∫ α in (0 : ℝ)..1, P (α + δ)) = F₂ (δ + 1) - F₂ δ := by
    have h1 := intervalIntegral.integral_comp_add_right (f := P) δ (a := (0 : ℝ)) (b := 1)
    rw [zero_add, add_comm (1 : ℝ) δ] at h1
    have hadj : (∫ u in (0 : ℝ)..δ, P u) + (∫ u in δ..(δ + 1), P u) =
        ∫ u in (0 : ℝ)..(δ + 1), P u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hP_cont.intervalIntegrable 0 δ) (hP_cont.intervalIntegrable δ (δ + 1))
    dsimp [F₂]; linarith
  have hint_minus : (∫ α in (0 : ℝ)..1, P (α - δ)) = F₂ (-δ + 1) - F₂ (-δ) := by
    have h1 := intervalIntegral.integral_comp_sub_right (f := P) δ (a := (0 : ℝ)) (b := 1)
    rw [zero_sub, show (1 : ℝ) - δ = -δ + 1 by ring] at h1
    have hadj : (∫ u in (0 : ℝ)..(-δ), P u) + (∫ u in (-δ)..(-δ + 1), P u) =
        ∫ u in (0 : ℝ)..(-δ + 1), P u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hP_cont.intervalIntegrable 0 (-δ)) (hP_cont.intervalIntegrable (-δ) (-δ + 1))
    dsimp [F₂]; linarith
  have h1 : Continuous fun α : ℝ => P (α + δ) := hP_cont.comp (continuous_id.add continuous_const)
  have h2 : Continuous fun α : ℝ => P (α - δ) := hP_cont.comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
    hint_plus, hint_minus]
  have hr1 := hR_lin δ
  have hr2 := hR_lin (-δ)
  dsimp [I₀] at hr1 hr2 ⊢
  linarith

/-- Normalized `(2δ)⁻¹`-tube translation identity (`Paper 7`, Proof of Theorem 1.5(i), line 381). -/
theorem periodic_tube_double_integral_eq
    {G : ℝ → ℝ} (hG_cont : Continuous G) (hG_per : Function.Periodic G 1)
    {δ : ℝ} (hδ : δ ≠ 0) :
    (∫ α in (0 : ℝ)..1, (1 / (2 * δ)) * ∫ β in (α - δ)..(α + δ), G β) =
      ∫ β in (0 : ℝ)..1, G β := by
  rw [intervalIntegral.integral_const_mul, periodic_tube_double_integral_raw hG_cont hG_per δ]
  have h2δ : 2 * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  field_simp [h2δ]

/-- Minor-arc local `(2H)⁻¹`-tube Cauchy-Schwarz quadratic floor (`Paper 7`, Proof of Theorem 1.5(i),
    line 381): for any continuous `F : ℝ → ℂ`, any center `α : ℝ`, and any `H ≥ 1`
    (with half-width `δ = 1 / (4 * H)` so tube length is `2 * δ = 1 / (2 * H)`),
    `‖∫ β in (α - 1 / (4 * H))..(α + 1 / (4 * H)), F β‖ ^ 2 ≤ (1 / (2 * H)) * ∫ β in ..., ‖F β‖ ^ 2`. -/
theorem minor_arc_tube_quadratic_floor
    {F : ℝ → ℂ} (hF_cont : Continuous F) (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ β in (α - δ)..(α + δ), F β‖ ^ 2 ≤
      (2 * δ) * ∫ β in (α - δ)..(α + δ), ‖F β‖ ^ 2 := by
  let a : ℝ := α - δ
  let b : ℝ := α + δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hlen : b - a = 2 * δ := by dsimp [a, b]; ring
  have hlen_pos : 0 < b - a := by rw [hlen]; positivity
  have hg_cont : Continuous fun β : ℝ => ‖F β‖ := hF_cont.norm
  have hnorm_le : ‖∫ β in a..b, F β‖ ≤ ∫ β in a..b, ‖F β‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h1 : ‖∫ β in a..b, F β‖ ^ 2 ≤ (∫ β in a..b, ‖F β‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine h1.trans ?_
  let I₁ : ℝ := ∫ β in a..b, ‖F β‖
  let I₂ : ℝ := ∫ β in a..b, ‖F β‖ ^ 2
  let m_avg : ℝ := I₁ / (b - a)
  have hsq_nn : 0 ≤ ∫ β in a..b, (‖F β‖ - m_avg) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun β _ => sq_nonneg _
  have hexp : ∀ β : ℝ, (‖F β‖ - m_avg) ^ 2 = (‖F β‖ ^ 2 - 2 * m_avg * ‖F β‖) + m_avg ^ 2 :=
    fun _ => by ring
  simp_rw [hexp] at hsq_nn
  have hc1 : Continuous fun β : ℝ => ‖F β‖ ^ 2 := hg_cont.pow 2
  have hc2 : Continuous fun β : ℝ => 2 * m_avg * ‖F β‖ := continuous_const.mul hg_cont
  rw [intervalIntegral.integral_add ((hc1.sub hc2).intervalIntegrable a b)
        (continuous_const.intervalIntegrable a b),
      intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul] at hsq_nn
  change 0 ≤ (I₂ - 2 * m_avg * I₁) + (b - a) * m_avg ^ 2 at hsq_nn
  have hident : 2 * m_avg * I₁ - (b - a) * m_avg ^ 2 = I₁ ^ 2 / (b - a) := by
    dsimp [m_avg]
    field_simp [hlen_pos.ne']
    ring
  have hdiv_le : I₁ ^ 2 / (b - a) ≤ I₂ := by
    have hsub_eq : (I₂ - 2 * m_avg * I₁) + (b - a) * m_avg ^ 2 =
        I₂ - (2 * m_avg * I₁ - (b - a) * m_avg ^ 2) := by ring
    rw [hsub_eq, hident, sub_nonneg] at hsq_nn
    exact hsq_nn
  rw [div_le_iff₀ hlen_pos, hlen, mul_comm] at hdiv_le
  exact hdiv_le

/- ### 4. Four-Character Mod-`q` Orthogonality & Finite-Group Young `ℓ^{4/3} * ℓ^{4/3} → ℓ^2` Bound -/

/-- Exact four-character mod-`q` residue-class orthogonality (`Paper 7`, Proof of Theorem 1.5(i),
    line 382): summing `χ₁(a) * conj(χ₂(a)) * χ₃(a) * conj(χ₄(a))` over all reduced residue
    classes `a : (ZMod q)ˣ` gives `φ(q)` when `χ₁ * χ₃ = χ₂ * χ₄` and `0` otherwise. -/
theorem four_dirichletCharacter_orthogonality {q : ℕ} [NeZero q]
    (χ₁ χ₂ χ₃ χ₄ : DirichletCharacter ℂ q) :
    (∑ a : (ZMod q)ˣ, χ₁ a * conj (χ₂ a) * (χ₃ a * conj (χ₄ a))) =
      if χ₁ * χ₃ = χ₂ * χ₄ then (q.totient : ℂ) else 0 := by
  have hunit_conj : ∀ (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ),
      χ a * conj (χ a) = 1 := fun χ a => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, unit_norm_eq_one]; simp
  let ψ : (ZMod q)ˣ → ℂ := fun a => χ₁ a * conj (χ₂ a) * (χ₃ a * conj (χ₄ a))
  have hψ_mul : ∀ a b : (ZMod q)ˣ, ψ (a * b) = ψ a * ψ b := fun a b => by
    dsimp [ψ]
    simp only [Units.val_mul, map_mul]
    ring
  by_cases heq : χ₁ * χ₃ = χ₂ * χ₄
  · rw [if_pos heq]
    have hψ1 : ∀ a : (ZMod q)ˣ, ψ a = 1 := fun a => by
      have h13 : χ₁ a * χ₃ a = χ₂ a * χ₄ a := by
        simpa only [MulChar.mul_apply] using congrArg (fun χ => χ (a : ZMod q)) heq
      dsimp [ψ]
      calc χ₁ a * conj (χ₂ a) * (χ₃ a * conj (χ₄ a))
          = (χ₁ a * χ₃ a) * conj (χ₂ a) * conj (χ₄ a) := by ring
        _ = (χ₂ a * χ₄ a) * conj (χ₂ a) * conj (χ₄ a) := by rw [h13]
        _ = (χ₂ a * conj (χ₂ a)) * (χ₄ a * conj (χ₄ a)) := by ring
        _ = 1 := by rw [hunit_conj χ₂ a, hunit_conj χ₄ a, mul_one]
    change (∑ a : (ZMod q)ˣ, ψ a) = _
    rw [sum_congr rfl fun a _ => hψ1 a, sum_const, card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_one]
  · rw [if_neg heq]
    have hex_ne : ∃ a₀ : (ZMod q)ˣ, ψ a₀ ≠ 1 := by
      by_contra hall
      push_neg at hall
      apply heq
      ext a
      rw [MulChar.mul_apply, MulChar.mul_apply]
      have h1 := hall a
      dsimp [ψ] at h1
      have hc2 := hunit_conj χ₂ a
      have hc4 := hunit_conj χ₄ a
      calc χ₁ a * χ₃ a
          = (χ₁ a * χ₃ a) * (conj (χ₂ a) * χ₂ a) * (conj (χ₄ a) * χ₄ a) := by
              rw [mul_comm (conj (χ₂ a)), hc2, mul_comm (conj (χ₄ a)), hc4, mul_one, mul_one]
        _ = (χ₁ a * conj (χ₂ a) * (χ₃ a * conj (χ₄ a))) * χ₂ a * χ₄ a := by ring
        _ = 1 * χ₂ a * χ₄ a := by rw [h1]
        _ = χ₂ a * χ₄ a := by ring
    obtain ⟨a₀, ha₀⟩ := hex_ne
    change (∑ a : (ZMod q)ˣ, ψ a) = 0
    have hshift : (∑ a : (ZMod q)ˣ, ψ (a₀ * a)) = ∑ a : (ZMod q)ˣ, ψ a :=
      Fintype.sum_equiv (Equiv.mulLeft a₀) (fun a => ψ (a₀ * a)) ψ (fun _ => rfl)
    simp_rw [hψ_mul a₀] at hshift
    rw [← mul_sum] at hshift
    have hsub : (ψ a₀ - 1) * (∑ a : (ZMod q)ˣ, ψ a) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha₀)

/-- Finite commutative group Young `ℓ^{4/3} * ℓ^{4/3} → ℓ^2` convolution inequality
    (`Paper 7`, Proof of Theorem 1.5(i), line 382), proved in pure ZFC via four nested
    Cauchy-Schwarz applications (`((u ⋆ v)_{ℓ^2})^4 ≤ (∑ u^{4/3})^3 (∑ v^{4/3})^3`). -/
theorem finite_group_young_l43_l43_to_l2 {G : Type*} [Fintype G] [CommGroup G]
    (u v : G → ℝ) (hu : ∀ x : G, 0 ≤ u x) (hv : ∀ y : G, 0 ≤ v y) :
    (∑ z : G, (∑ x : G, u x * v (x⁻¹ * z)) ^ 2) ≤
      (∑ x : G, (u x) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) *
      (∑ y : G, (v y) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
  let a : G → ℝ := fun x => (u x) ^ ((4 : ℝ) / 3)
  let b : G → ℝ := fun y => (v y) ^ ((4 : ℝ) / 3)
  have ha_nn : ∀ x : G, 0 ≤ a x := fun x => Real.rpow_nonneg (hu x) _
  have hb_nn : ∀ y : G, 0 ≤ b y := fun y => Real.rpow_nonneg (hv y) _
  let F₁ : G → ℝ := fun z => ∑ x : G, a x * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)
  let F₂ : G → ℝ := fun z => ∑ x : G, (a x) ^ ((1 : ℝ) / 2) * b (x⁻¹ * z)
  have hF₁_nn : ∀ z : G, 0 ≤ F₁ z := fun z =>
    sum_nonneg fun x _ => mul_nonneg (ha_nn x) (Real.rpow_nonneg (hb_nn _) _)
  have hF₂_nn : ∀ z : G, 0 ≤ F₂ z := fun z =>
    sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (ha_nn _) _) (hb_nn _)
  -- Step 1: Pointwise Cauchy-Schwarz `(∑_x u(x) v(x⁻¹ z))^2 ≤ F₁(z) * F₂(z)`
  have hcs1 : ∀ z : G, (∑ x : G, u x * v (x⁻¹ * z)) ^ 2 ≤ F₁ z * F₂ z := by
    intro z
    have hsplit_uv : ∀ x : G,
        u x * v (x⁻¹ * z) =
          ((a x) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 4)) *
          ((a x) ^ ((1 : ℝ) / 4) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)) := by
      intro x
      have hu_eq : (a x) ^ ((1 : ℝ) / 2) * (a x) ^ ((1 : ℝ) / 4) = u x := by
        rw [← Real.rpow_add' (ha_nn x) (by norm_num)]
        dsimp [a]
        rw [← Real.rpow_mul (hu x), show ((4 : ℝ) / 3) * (1 / 2 + 1 / 4) = 1 by norm_num,
          Real.rpow_one]
      have hv_eq : (b (x⁻¹ * z)) ^ ((1 : ℝ) / 4) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) = v (x⁻¹ * z) := by
        rw [← Real.rpow_add' (hb_nn _) (by norm_num)]
        dsimp [b]
        rw [← Real.rpow_mul (hv _), show ((4 : ℝ) / 3) * (1 / 4 + 1 / 2) = 1 by norm_num,
          Real.rpow_one]
      calc u x * v (x⁻¹ * z)
          = ((a x) ^ ((1 : ℝ) / 2) * (a x) ^ ((1 : ℝ) / 4)) *
              ((b (x⁻¹ * z)) ^ ((1 : ℝ) / 4) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)) := by
              rw [hu_eq, hv_eq]
        _ = _ := by ring
    simp_rw [hsplit_uv]
    refine (Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun x => (a x) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 4))
      (fun x => (a x) ^ ((1 : ℝ) / 4) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2))).trans_eq ?_
    congr 1
    · dsimp [F₁]; refine sum_congr rfl fun x _ => ?_
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (ha_nn x),
        ← Real.rpow_mul (hb_nn _), show ((1 : ℝ) / 2) * 2 = 1 by norm_num,
        show ((1 : ℝ) / 4) * 2 = 1 / 2 by norm_num, Real.rpow_one]
    · dsimp [F₂]; refine sum_congr rfl fun x _ => ?_
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (ha_nn x),
        ← Real.rpow_mul (hb_nn _), show ((1 : ℝ) / 4) * 2 = 1 / 2 by norm_num,
        show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
  -- Group translation invariance `∑ z : G, b (x⁻¹ * z) = ∑ y : G, b y`
  have htrans_b : ∀ x : G, (∑ z : G, b (x⁻¹ * z)) = ∑ y : G, b y := fun x =>
    Fintype.sum_equiv (Equiv.mulLeft x⁻¹) (fun z => b (x⁻¹ * z)) b (fun _ => rfl)
  -- Step 2: `∑_z F₁(z)^2 ≤ (∑_x a x)^2 * (∑_y b y)`
  have hF₁_sq : (∑ z : G, (F₁ z) ^ 2) ≤ (∑ x : G, a x) ^ 2 * (∑ y : G, b y) := by
    have hpt : ∀ z : G, (F₁ z) ^ 2 ≤ (∑ x : G, a x) * ∑ x : G, a x * b (x⁻¹ * z) := by
      intro z; dsimp [F₁]
      have hrw : ∀ x : G, a x * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) =
          (a x) ^ ((1 : ℝ) / 2) * ((a x) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)) := by
        intro x
        have h1 : (a x) ^ ((1 : ℝ) / 2) * (a x) ^ ((1 : ℝ) / 2) = a x := by
          rw [← Real.rpow_add' (ha_nn x) (by norm_num), show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
            Real.rpow_one]
        calc a x * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)
            = ((a x) ^ ((1 : ℝ) / 2) * (a x) ^ ((1 : ℝ) / 2)) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) := by rw [h1]
          _ = _ := by ring
      simp_rw [hrw]
      refine (Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun x => (a x) ^ ((1 : ℝ) / 2))
        (fun x => (a x) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2))).trans_eq ?_
      congr 1
      · refine sum_congr rfl fun x _ => ?_
        rw [← Real.rpow_two, ← Real.rpow_mul (ha_nn x), show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
      · refine sum_congr rfl fun x _ => ?_
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (ha_nn x),
          ← Real.rpow_mul (hb_nn _), show ((1 : ℝ) / 2) * 2 = 1 by norm_num,
          Real.rpow_one, Real.rpow_one]
    refine (sum_le_sum fun z _ => hpt z).trans_eq ?_
    rw [← mul_sum, sum_comm]
    have hinner : (∑ x : G, ∑ z : G, a x * b (x⁻¹ * z)) = (∑ x : G, a x) * (∑ y : G, b y) := by
      calc (∑ x : G, ∑ z : G, a x * b (x⁻¹ * z))
          = ∑ x : G, a x * ∑ z : G, b (x⁻¹ * z) := sum_congr rfl fun x _ => (mul_sum _ _ _).symm
        _ = ∑ x : G, a x * ∑ y : G, b y := sum_congr rfl fun x _ => by rw [htrans_b x]
        _ = (∑ x : G, a x) * (∑ y : G, b y) := (sum_mul _ _ _).symm
    rw [hinner]; ring
  -- Step 3: `∑_z F₂(z)^2 ≤ (∑_x a x) * (∑_y b y)^2`
  have hF₂_sq : (∑ z : G, (F₂ z) ^ 2) ≤ (∑ x : G, a x) * (∑ y : G, b y) ^ 2 := by
    have hpt : ∀ z : G, (F₂ z) ^ 2 ≤ (∑ x : G, a x * b (x⁻¹ * z)) * (∑ y : G, b y) := by
      intro z; dsimp [F₂]
      have hrw : ∀ x : G, (a x) ^ ((1 : ℝ) / 2) * b (x⁻¹ * z) =
          ((a x) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) := by
        intro x
        have h1 : (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) = b (x⁻¹ * z) := by
          rw [← Real.rpow_add' (hb_nn _) (by norm_num), show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
            Real.rpow_one]
        calc (a x) ^ ((1 : ℝ) / 2) * b (x⁻¹ * z)
            = (a x) ^ ((1 : ℝ) / 2) * ((b (x⁻¹ * z)) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)) := by rw [h1]
          _ = _ := by ring
      simp_rw [hrw]
      refine (Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun x => (a x) ^ ((1 : ℝ) / 2) * (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2))
        (fun x => (b (x⁻¹ * z)) ^ ((1 : ℝ) / 2))).trans_eq ?_
      congr 1
      · refine sum_congr rfl fun x _ => ?_
        rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul (ha_nn x),
          ← Real.rpow_mul (hb_nn _), show ((1 : ℝ) / 2) * 2 = 1 by norm_num,
          Real.rpow_one, Real.rpow_one]
      · have hinv_z : (∑ x : G, ((b (x⁻¹ * z)) ^ ((1 : ℝ) / 2)) ^ 2) = ∑ x : G, b (x⁻¹ * z) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← Real.rpow_two, ← Real.rpow_mul (hb_nn _), show ((1 : ℝ) / 2) * 2 = 1 by norm_num, Real.rpow_one]
        rw [hinv_z]
        exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight z))
          (fun x => b (x⁻¹ * z)) b (fun _ => rfl)
    refine (sum_le_sum fun z _ => hpt z).trans_eq ?_
    rw [← sum_mul, sum_comm]
    have hinner : (∑ x : G, ∑ z : G, a x * b (x⁻¹ * z)) = (∑ x : G, a x) * (∑ y : G, b y) := by
      calc (∑ x : G, ∑ z : G, a x * b (x⁻¹ * z))
          = ∑ x : G, a x * ∑ z : G, b (x⁻¹ * z) := sum_congr rfl fun x _ => (mul_sum _ _ _).symm
        _ = ∑ x : G, a x * ∑ y : G, b y := sum_congr rfl fun x _ => by rw [htrans_b x]
        _ = (∑ x : G, a x) * (∑ y : G, b y) := (sum_mul _ _ _).symm
    rw [hinner]; ring
  -- Step 4: Combine via outer Cauchy-Schwarz and `Real.sqrt`
  have hA_nn : 0 ≤ ∑ x : G, a x := sum_nonneg fun x _ => ha_nn x
  have hB_nn : 0 ≤ ∑ y : G, b y := sum_nonneg fun y _ => hb_nn y
  have hsq_goal : (∑ z : G, (∑ x : G, u x * v (x⁻¹ * z)) ^ 2) ^ 2 ≤
      ((∑ x : G, a x) ^ ((3 : ℝ) / 2) * (∑ y : G, b y) ^ ((3 : ℝ) / 2)) ^ 2 := by
    have h1 : (∑ z : G, (∑ x : G, u x * v (x⁻¹ * z)) ^ 2) ≤ ∑ z : G, F₁ z * F₂ z :=
      sum_le_sum fun z _ => hcs1 z
    have h2 : (∑ z : G, (∑ x : G, u x * v (x⁻¹ * z)) ^ 2) ^ 2 ≤
        (∑ z : G, (F₁ z) ^ 2) * (∑ z : G, (F₂ z) ^ 2) :=
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq univ F₁ F₂)
    have h3 : (∑ z : G, (F₁ z) ^ 2) * (∑ z : G, (F₂ z) ^ 2) ≤
        (∑ x : G, a x) ^ 3 * (∑ y : G, b y) ^ 3 :=
      (mul_le_mul hF₁_sq hF₂_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hrhs_pow : ((∑ x : G, a x) ^ ((3 : ℝ) / 2) * (∑ y : G, b y) ^ ((3 : ℝ) / 2)) ^ 2 =
        (∑ x : G, a x) ^ 3 * (∑ y : G, b y) ^ 3 := by
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_two, ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn,
        show ((3 : ℝ) / 2) * 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    rw [hrhs_pow]
    exact h2.trans h3
  have hlhs_nn : 0 ≤ ∑ z : G, (∑ x : G, u x * v (x⁻¹ * z)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hrhs_nn : 0 ≤ (∑ x : G, a x) ^ ((3 : ℝ) / 2) * (∑ y : G, b y) ^ ((3 : ℝ) / 2) := by positivity
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq_goal

/-- Fourth-moment dyadic shell residue-class fluctuation bound via four-character orthogonality
    and finite-group `ℓ^{4/3} * ℓ^{4/3} → ℓ^2` Young convolution (`Paper 7`, Proof of Theorem 1.5(i),
    line 382). -/
theorem shell_fluctuation_fourth_moment_young_bound {q : ℕ} [NeZero q]
    (A B : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ,
      ‖∑ χ : DirichletCharacter ℂ q, A χ * χ a‖ ^ 2 *
      ‖∑ χ : DirichletCharacter ℂ q, B χ * χ a‖ ^ 2) ≤
    (q.totient : ℝ) *
      (∑ χ : DirichletCharacter ℂ q, ‖A χ‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) *
      (∑ χ : DirichletCharacter ℂ q, ‖B χ‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
  let S_A (a : (ZMod q)ˣ) : ℂ := ∑ χ : DirichletCharacter ℂ q, A χ * χ a
  let S_B (a : (ZMod q)ˣ) : ℂ := ∑ χ : DirichletCharacter ℂ q, B χ * χ a
  -- Step 1: Parseval + 4-character orthogonality reduces the `a`-sum to character convolution `A ⋆ B`
  have hortho_parseval :
      (∑ a : (ZMod q)ˣ, ‖S_A a‖ ^ 2 * ‖S_B a‖ ^ 2) =
        (q.totient : ℝ) *
          ∑ ψ : DirichletCharacter ℂ q,
            ‖∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)‖ ^ 2 := by
    have hre_lhs : (∑ a : (ZMod q)ˣ, ‖S_A a‖ ^ 2 * ‖S_B a‖ ^ 2) =
        (∑ a : (ZMod q)ˣ, (S_A a * conj (S_A a)) * (S_B a * conj (S_B a))).re := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_rhs : ((q.totient : ℝ) *
        ∑ ψ : DirichletCharacter ℂ q,
          ‖∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)‖ ^ 2) =
        ((q.totient : ℂ) *
          ∑ ψ : DirichletCharacter ℂ q,
            (∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)) *
            conj (∑ χ₂ : DirichletCharacter ℂ q, A χ₂ * B (χ₂⁻¹ * ψ))).re := by
      have h1 : ∀ ψ : DirichletCharacter ℂ q,
          (∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)) *
            conj (∑ χ₂ : DirichletCharacter ℂ q, A χ₂ * B (χ₂⁻¹ * ψ)) =
          ((‖∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)‖ ^ 2 : ℝ) : ℂ) := fun ψ => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_lhs, hre_rhs]
    congr 1
    -- Expand both complex 4-fold character sums and match via `four_dirichletCharacter_orthogonality`
    let Quad := (univ : Finset (DirichletCharacter ℂ q)) ×ˢ
      ((univ : Finset (DirichletCharacter ℂ q)) ×ˢ
        ((univ : Finset (DirichletCharacter ℂ q)) ×ˢ (univ : Finset (DirichletCharacter ℂ q))))
    have hlhs_c : (∑ a : (ZMod q)ˣ, (S_A a * conj (S_A a)) * (S_B a * conj (S_B a))) =
        (q.totient : ℂ) * ∑ w ∈ Quad.filter (fun w => w.1 * w.2.2.1 = w.2.1 * w.2.2.2),
          A w.1 * conj (A w.2.1) * B w.2.2.1 * conj (B w.2.2.2) := by
      have hexp_a : ∀ a : (ZMod q)ˣ,
          (S_A a * conj (S_A a)) * (S_B a * conj (S_B a)) =
          ∑ w ∈ Quad, (A w.1 * conj (A w.2.1) * B w.2.2.1 * conj (B w.2.2.2)) *
            (w.1 a * conj (w.2.1 a) * (w.2.2.1 a * conj (w.2.2.2 a))) := by
        intro a; dsimp only [S_A, S_B, Quad]
        rw [sum_product]
        simp_rw [sum_product]
        rw [map_sum, map_sum, sum_mul, sum_mul]
        refine sum_congr rfl fun χ₁ _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun χ₂ _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun χ₃ _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun χ₄ _ => ?_
        simp only [map_mul]
        ring
      simp_rw [hexp_a]
      rw [sum_comm]
      calc (∑ w ∈ Quad, ∑ a : (ZMod q)ˣ,
              (A w.1 * conj (A w.2.1) * B w.2.2.1 * conj (B w.2.2.2)) *
                (w.1 a * conj (w.2.1 a) * (w.2.2.1 a * conj (w.2.2.2 a))))
          = ∑ w ∈ Quad, (A w.1 * conj (A w.2.1) * B w.2.2.1 * conj (B w.2.2.2)) *
              (if w.1 * w.2.2.1 = w.2.1 * w.2.2.2 then (q.totient : ℂ) else 0) := by
            refine sum_congr rfl fun w _ => ?_
            rw [← mul_sum, four_dirichletCharacter_orthogonality]
        _ = _ := by
            rw [sum_filter, mul_sum]
            refine sum_congr rfl fun w _ => by split_ifs <;> ring
    have hrhs_c : (∑ ψ : DirichletCharacter ℂ q,
        (∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)) *
          conj (∑ χ₂ : DirichletCharacter ℂ q, A χ₂ * B (χ₂⁻¹ * ψ))) =
        ∑ w ∈ Quad.filter (fun w => w.1 * w.2.2.1 = w.2.1 * w.2.2.2),
          A w.1 * conj (A w.2.1) * B w.2.2.1 * conj (B w.2.2.2) := by
      let Tri := (univ : Finset (DirichletCharacter ℂ q)) ×ˢ
        ((univ : Finset (DirichletCharacter ℂ q)) ×ˢ (univ : Finset (DirichletCharacter ℂ q)))
      have h1 : (∑ ψ : DirichletCharacter ℂ q,
          (∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)) *
            conj (∑ χ₂ : DirichletCharacter ℂ q, A χ₂ * B (χ₂⁻¹ * ψ))) =
          ∑ t ∈ Tri, A t.2.1 * conj (A t.2.2) * B (t.2.1⁻¹ * t.1) * conj (B (t.2.2⁻¹ * t.1)) := by
        dsimp only [Tri]
        rw [sum_product]
        simp_rw [sum_product]
        refine sum_congr rfl fun ψ _ => ?_
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun χ₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun χ₂ _ => ?_
        simp only [map_mul]
        ring
      rw [h1]
      refine sum_bij'
        (fun t _ => (t.2.1, (t.2.2, (t.2.1⁻¹ * t.1, t.2.2⁻¹ * t.1))))
        (fun w _ => (w.1 * w.2.2.1, (w.1, w.2.1))) ?_ ?_ ?_ ?_ ?_
      · intro t _; dsimp only
        refine mem_filter.mpr ⟨by simp [Quad], ?_⟩
        dsimp only
        rw [mul_inv_cancel_left, mul_inv_cancel_left]
      · intro w _; dsimp only; simp [Tri]
      · rintro ⟨ψ, χ₁, χ₂⟩ _; dsimp only; rw [mul_inv_cancel_left]
      · rintro ⟨χ₁, χ₂, χ₃, χ₄⟩ hw; dsimp only
        have heq : χ₁ * χ₃ = χ₂ * χ₄ := (mem_filter.mp hw).2
        ext1; · rfl
        ext1; · rfl
        ext1
        · exact inv_mul_cancel_left χ₁ χ₃
        · rw [heq]; exact inv_mul_cancel_left χ₂ χ₄
      · intro _ _; rfl
    rw [hlhs_c, hrhs_c]
  rw [hortho_parseval, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hnorm_conv : (∑ ψ : DirichletCharacter ℂ q,
      ‖∑ χ₁ : DirichletCharacter ℂ q, A χ₁ * B (χ₁⁻¹ * ψ)‖ ^ 2) ≤
      ∑ ψ : DirichletCharacter ℂ q,
        (∑ χ₁ : DirichletCharacter ℂ q, ‖A χ₁‖ * ‖B (χ₁⁻¹ * ψ)‖) ^ 2 := by
    refine sum_le_sum fun ψ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (norm_sum_le _ _).trans (sum_le_sum fun χ₁ _ => (norm_mul _ _).le)
  exact hnorm_conv.trans (finite_group_young_l43_l43_to_l2
    (fun χ => ‖A χ‖) (fun χ => ‖B χ‖) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))

/- ### 5. Unconditional Full-Circle Uniform Exponential-Sum Cancellation of `f_R^{odd}` -/

/-- Exact CRT lattice-progression count in `(Y', s']`: for any modulus `M ≥ 1`, any reduced
    residue `b` (`Nat.Coprime b M`), and any divisor `L ≥ 1`, the number of `m' ∈ (Y', s']`
    with `m' ≡ b [MOD M]` and `L ∣ m'` differs from `((s' - Y') / M) * invCop M L` by at most `1`. -/
theorem crt_progression_div_count_approx {M b L Y' s' : ℕ}
    (hM1 : 1 ≤ M) (hL1 : 1 ≤ L) (hcb : Nat.Coprime b M) (hYs : Y' ≤ s') :
    |((((Ioc Y' s').filter (fun m' => Nat.ModEq M m' b ∧ L ∣ m')).card : ℕ) : ℝ) -
      (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) * invCop M L| ≤ 1 := by
  by_cases hcLM : Nat.Coprime L M
  · unfold invCop
    rw [if_pos hcLM]
    let crt := Nat.chineseRemainder hcLM.symm b 0
    let D : ℕ := M * L
    have hD1 : 1 ≤ D := Nat.mul_pos hM1 hL1
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
    let r₀ : ℕ := crt.val % D
    have hr₀_lt : r₀ < D := Nat.mod_lt _ hD1
    have hcrt_mod : ∀ m' : ℕ, (Nat.ModEq M m' b ∧ L ∣ m') ↔ m' % D = r₀ := by
      intro m'
      have hcrt_M : Nat.ModEq M r₀ b :=
        ((Nat.mod_modEq crt.val D).of_dvd (dvd_mul_right M L)).trans crt.prop.1
      have hcrt_L : Nat.ModEq L r₀ 0 :=
        ((Nat.mod_modEq crt.val D).of_dvd (dvd_mul_left L M)).trans crt.prop.2
      have hL_r₀ : L ∣ r₀ := Nat.dvd_of_mod_eq_zero hcrt_L
      constructor
      · rintro ⟨hmM, hmL⟩
        have h1 : Nat.ModEq M m' r₀ := hmM.trans hcrt_M.symm
        have h2 : Nat.ModEq L m' r₀ :=
          (Nat.modEq_zero_iff_dvd.mpr hmL).trans (Nat.modEq_zero_iff_dvd.mpr hL_r₀).symm
        have hML : Nat.ModEq D m' r₀ := by
          rcases le_total r₀ m' with hle | hle
          · apply Nat.ModEq.symm
            rw [Nat.modEq_iff_dvd' hle]
            exact hcLM.symm.mul_dvd_of_dvd_of_dvd
              ((Nat.modEq_iff_dvd' hle).mp h1.symm)
              ((Nat.modEq_iff_dvd' hle).mp h2.symm)
          · rw [Nat.modEq_iff_dvd' hle]
            exact hcLM.symm.mul_dvd_of_dvd_of_dvd
              ((Nat.modEq_iff_dvd' hle).mp h1)
              ((Nat.modEq_iff_dvd' hle).mp h2)
        have hr_eq : r₀ % D = r₀ := Nat.mod_eq_of_lt hr₀_lt
        exact hML.trans hr_eq
      · intro hmod
        have hML : Nat.ModEq D m' r₀ := by
          change m' % D = r₀ % D
          rw [hmod, Nat.mod_eq_of_lt hr₀_lt]
        exact ⟨(hML.of_dvd (dvd_mul_right M L)).trans hcrt_M,
          Nat.modEq_zero_iff_dvd.mp ((hML.of_dvd (dvd_mul_left L M)).trans hcrt_L)⟩
    let sh : ℕ := D - r₀
    have hsh1 : 1 ≤ sh := by dsimp [sh]; omega
    have hcard_eq : ((Ioc Y' s').filter (fun m' => Nat.ModEq M m' b ∧ L ∣ m')).card =
        (s' + sh) / D - (Y' + sh) / D := by
      have hbij : ((Ioc Y' s').filter (fun m' => Nat.ModEq M m' b ∧ L ∣ m')).card =
          (Ioc ((Y' + sh) / D) ((s' + sh) / D)).card := by
        refine Finset.card_bij (fun m' _ => (m' + sh) / D) ?_ ?_ ?_
        · intro m' hm'
          obtain ⟨hIo, hcond⟩ := mem_filter.mp hm'
          obtain ⟨hgt, hle⟩ := mem_Ioc.mp hIo
          have hmod := (hcrt_mod m').mp hcond
          have hdvd_sh : D ∣ m' + sh := by
            have hd := Nat.div_add_mod m' D
            have : m' + sh = D * (m' / D + 1) := by
              rw [mul_add, mul_one]; dsimp [sh]; omega
            exact ⟨m' / D + 1, this⟩
          obtain ⟨k, hk⟩ := hdvd_sh
          have hdiv_k : (m' + sh) / D = k := by rw [hk, Nat.mul_div_right k hD1]
          dsimp only
          rw [hdiv_k, mem_Ioc]
          refine ⟨?_, ?_⟩
          · have hlt : Y' + sh < D * k := by omega
            have h1 := Nat.div_add_mod (Y' + sh) D
            have h2 := Nat.mod_lt (Y' + sh) hD1
            by_contra hle_k
            have hk_le : D * k ≤ D * ((Y' + sh) / D) := Nat.mul_le_mul_left D (not_lt.mp hle_k)
            omega
          · rw [← hdiv_k]; exact Nat.div_le_div_right (by omega)
        · intro m₁ h₁ m₂ h₂ heq
          have hm₁ := (hcrt_mod m₁).mp (mem_filter.mp h₁).2
          have hm₂ := (hcrt_mod m₂).mp (mem_filter.mp h₂).2
          have hd₁ : D ∣ m₁ + sh := ⟨m₁ / D + 1, by
            rw [mul_add, mul_one]; have := Nat.div_add_mod m₁ D; dsimp [sh]; omega⟩
          have hd₂ : D ∣ m₂ + sh := ⟨m₂ / D + 1, by
            rw [mul_add, mul_one]; have := Nat.div_add_mod m₂ D; dsimp [sh]; omega⟩
          have hmul : (m₁ + sh) / D * D = (m₂ + sh) / D * D := congrArg (· * D) heq
          rw [Nat.div_mul_cancel hd₁, Nat.div_mul_cancel hd₂] at hmul
          omega
        · intro k hk
          obtain ⟨hk_lo, hk_hi⟩ := mem_Ioc.mp hk
          have hk1 : 1 ≤ k := (Nat.zero_le _).trans_lt hk_lo
          have hDk_gt : Y' + sh < D * k := by
            have hk_ge : D * (((Y' + sh) / D) + 1) ≤ D * k := Nat.mul_le_mul_left D hk_lo
            rw [mul_add, mul_one] at hk_ge
            have h1 := Nat.div_add_mod (Y' + sh) D
            have h2 := Nat.mod_lt (Y' + sh) hD1
            omega
          have hDk_le : D * k ≤ s' + sh := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hD1).mp hk_hi
          have hDk_split : D * k = D * (k - 1) + D := by
            conv_lhs => rw [← Nat.sub_add_cancel hk1, mul_add, mul_one]
          let m' : ℕ := D * k - sh
          refine ⟨m', mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [m']; omega, by dsimp [m']; omega⟩, ?_⟩, ?_⟩
          · rw [hcrt_mod]
            have hkm : m' = D * (k - 1) + r₀ := by dsimp [m', sh]; omega
            rw [hkm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
          · dsimp only
            have hadd : m' + sh = D * k := by dsimp [m']; omega
            rw [hadd, Nat.mul_div_right k hD1]
      rw [hbij, Nat.card_Ioc]
    rw [hcard_eq]
    have hdiv_le : (Y' + sh) / D ≤ (s' + sh) / D := Nat.div_le_div_right (by omega)
    rw [Nat.cast_sub hdiv_le]
    have h1 := Nat.div_add_mod (s' + sh) D
    have h2 := Nat.mod_lt (s' + sh) hD1
    have h3 := Nat.div_add_mod (Y' + sh) D
    have h4 := Nat.mod_lt (Y' + sh) hD1
    have hlo_nat : D * ((s' + sh) / D) + 0 ≤ (s' - Y') + D * ((Y' + sh) / D) + D := by omega
    have hhi_nat : (s' - Y') + D * ((Y' + sh) / D) ≤ D * ((s' + sh) / D) + D := by omega
    have hlo_r : (D : ℝ) * (((s' + sh) / D : ℕ) : ℝ) ≤
        ((s' - Y' : ℕ) : ℝ) + (D : ℝ) * (((Y' + sh) / D : ℕ) : ℝ) + (D : ℝ) := by exact_mod_cast hlo_nat
    have hhi_r : ((s' - Y' : ℕ) : ℝ) + (D : ℝ) * (((Y' + sh) / D : ℕ) : ℝ) ≤
        (D : ℝ) * (((s' + sh) / D : ℕ) : ℝ) + (D : ℝ) := by exact_mod_cast hhi_nat
    have hML_div : (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) * (L : ℝ)⁻¹ = ((s' - Y' : ℕ) : ℝ) / (D : ℝ) := by
      dsimp [D]; push_cast
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
      field_simp [hM_ne, hL_ne]
    rw [hML_div, abs_le]
    constructor
    · have : ((s' - Y' : ℕ) : ℝ) / (D : ℝ) ≤ (((s' + sh) / D : ℕ) : ℝ) - (((Y' + sh) / D : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hD_pos]; linarith only [hhi_r]
      linarith only [this]
    · rw [sub_le_iff_le_add]
      rw [show (1 : ℝ) + ((s' - Y' : ℕ) : ℝ) / (D : ℝ) = (((s' - Y' : ℕ) : ℝ) + (D : ℝ)) / (D : ℝ) by
        field_simp [hD_pos.ne']; ring]
      rw [le_div_iff₀ hD_pos]; linarith only [hlo_r]
  · unfold invCop
    rw [if_neg hcLM, mul_zero, sub_zero]
    have hemp : (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b ∧ L ∣ m') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro m' _ ⟨hmM, hmL⟩
      have hgcd_eq : Nat.gcd m' M = Nat.gcd b M := by
        calc Nat.gcd m' M = Nat.gcd M m' := Nat.gcd_comm m' M
          _ = Nat.gcd (m' % M) M := Nat.gcd_rec M m'
          _ = Nat.gcd (b % M) M := by rw [show m' % M = b % M from hmM]
          _ = Nat.gcd M b := (Nat.gcd_rec M b).symm
          _ = Nat.gcd b M := Nat.gcd_comm M b
      have hdvd1 : Nat.gcd L M ∣ Nat.gcd m' M :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left L M) hmL) (Nat.gcd_dvd_right L M)
      rw [hgcd_eq, hcb.gcd_eq_one] at hdvd1
      exact hcLM (Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hdvd1))
    rw [hemp, card_empty, Nat.cast_zero, abs_zero]
    exact zero_le_one

def divRho (g T : ℕ) (ρ₂ : ℕ → ℝ) (v : ℕ) : ℝ :=
  if ¬ Nat.Coprime v g then 0
  else ∑ g₀ ∈ g.divisors, if g₀ * v ≤ T then ρ₂ (g₀ * v) else 0

theorem divRho_not_squarefree {g T : ℕ} {ρ₂ : ℕ → ℝ}
    (hρ_sf : ∀ u, ¬ Squarefree u → ρ₂ u = 0) {v : ℕ} (hnsf : ¬ Squarefree v) :
    divRho g T ρ₂ v = 0 := by
  unfold divRho
  by_cases hnc : ¬ Nat.Coprime v g
  · rw [if_pos hnc]
  · rw [if_neg hnc]
    refine sum_eq_zero fun g₀ _ => ?_
    split_ifs with hle
    · exact hρ_sf _ fun hsf => hnsf (hsf.squarefree_of_dvd (dvd_mul_left v g₀))
    · rfl

theorem divRho_abs_le {g T : ℕ} {ρ₂ : ℕ → ℝ} (_hg1 : 1 ≤ g)
    (hρ_bd : ∀ u ∈ Icc 1 T, |ρ₂ u| ≤ 1) :
    ∀ v ∈ Icc 1 T, |divRho g T ρ₂ v| ≤ tau g := by
  intro v hv
  have hv1 := (mem_Icc.mp hv).1
  unfold divRho
  by_cases hnc : ¬ Nat.Coprime v g
  · rw [if_pos hnc, abs_zero]; exact tau_nonneg g
  · rw [if_neg hnc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun g₀ hg₀ => ?_).trans ?_
    · split_ifs with hle
      · exact hρ_bd _ (mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hg₀) hv1, hle⟩)
      · rw [abs_zero]; exact zero_le_one
    · rw [nsmul_eq_mul, mul_one, tau]

theorem divRho_one_eq_one {T : ℕ} (hT1 : 1 ≤ T) {ρ₂ : ℕ → ℝ} (hρ1 : ρ₂ 1 = 1) :
    divRho 1 T ρ₂ 1 = 1 := by
  unfold divRho
  rw [if_neg (not_not.mpr (Nat.coprime_one_right 1)), Nat.divisors_one, sum_singleton,
    one_mul, if_pos hT1, hρ1]

theorem presieve_sqfree_mul_eq {g T m' : ℕ} (hg1 : 1 ≤ g) (hm' : 1 ≤ m')
    (hcop : Nat.Coprime m' g) (ρ₂ : ℕ → ℝ) :
    boundedSqPresieve T ρ₂ (g * m') = boundedSqPresieve T (divRho g T ρ₂) m' := by
  unfold boundedSqPresieve
  congr 1
  have h1 : (∑ v ∈ m'.divisors.filter (fun v => v ≤ T), divRho g T ρ₂ v) =
      ∑ p ∈ (g.divisors ×ˢ m'.divisors).filter (fun p => p.1 * p.2 ≤ T), ρ₂ (p.1 * p.2) := by
    calc (∑ v ∈ m'.divisors.filter (fun v => v ≤ T), divRho g T ρ₂ v)
        = ∑ v ∈ m'.divisors, if v ≤ T then divRho g T ρ₂ v else 0 := sum_filter _ _
      _ = ∑ v ∈ m'.divisors, ∑ g₀ ∈ g.divisors, if g₀ * v ≤ T then ρ₂ (g₀ * v) else 0 := by
          refine sum_congr rfl fun v hv => ?_
          have hvc : Nat.Coprime v g := hcop.coprime_dvd_left (Nat.mem_divisors.mp hv).1
          by_cases hvT : v ≤ T
          · rw [if_pos hvT]; unfold divRho; rw [if_neg (not_not.mpr hvc)]
          · rw [if_neg hvT]; symm; refine sum_eq_zero fun g₀ hg₀ => if_neg fun hle => hvT ?_
            exact (Nat.le_mul_of_pos_left v (Nat.pos_of_mem_divisors hg₀)).trans hle
      _ = ∑ g₀ ∈ g.divisors, ∑ v ∈ m'.divisors, if g₀ * v ≤ T then ρ₂ (g₀ * v) else 0 := sum_comm
      _ = ∑ p ∈ (g.divisors ×ˢ m'.divisors).filter (fun p => p.1 * p.2 ≤ T), ρ₂ (p.1 * p.2) := by
          rw [sum_filter, sum_product]
  rw [h1]
  symm
  refine sum_bij' (fun p _ => p.1 * p.2) (fun u _ => (Nat.gcd u g, u / Nat.gcd u g)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨g₀, v⟩ hp; dsimp only
    obtain ⟨hpr, hle⟩ := mem_filter.mp hp
    obtain ⟨hg₀, hv⟩ := mem_product.mp hpr
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hg₀).1 (Nat.mem_divisors.mp hv).1, (Nat.mul_pos hg1 hm').ne'⟩, hle⟩
  · intro u hu; dsimp only
    obtain ⟨hdu, huT⟩ := mem_filter.mp hu
    have hdvd_gm := (Nat.mem_divisors.mp hdu).1
    let g₀ := Nat.gcd u g
    have hg₀_u : g₀ ∣ u := Nat.gcd_dvd_left u g
    have hg₀_g : g₀ ∣ g := Nat.gcd_dvd_right u g
    have hg₀_pos : 0 < g₀ := Nat.pos_of_dvd_of_pos hg₀_g hg1
    have hmul_u : g₀ * (u / g₀) = u := Nat.mul_div_cancel' hg₀_u
    have hcop_ug : Nat.Coprime (u / g₀) (g / g₀) := by
      have hgcd1 : Nat.gcd (g₀ * (u / g₀)) (g₀ * (g / g₀)) = g₀ := by
        rw [hmul_u, Nat.mul_div_cancel' hg₀_g]
      rw [Nat.gcd_mul_left] at hgcd1
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg₀_pos (hgcd1.trans (mul_one g₀).symm))
    have hdvd_m' : u / g₀ ∣ m' := by
      have h1 : (g₀ * (u / g₀)) ∣ g₀ * ((g / g₀) * m') := by
        rwa [hmul_u, ← mul_assoc, Nat.mul_div_cancel' hg₀_g]
      exact hcop_ug.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg₀_pos).mp h1)
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg₀_g, (show g ≠ 0 by omega)⟩,
       Nat.mem_divisors.mpr ⟨hdvd_m', (show m' ≠ 0 by omega)⟩⟩,
      hmul_u.symm ▸ huT⟩
  · rintro ⟨g₀, v⟩ hp; dsimp only
    obtain ⟨hg₀, hv⟩ := mem_product.mp (mem_filter.mp hp).1
    have hg₀_dvd := (Nat.mem_divisors.mp hg₀).1
    have hg₀_pos := Nat.pos_of_mem_divisors hg₀
    have hvc : Nat.Coprime v (g / g₀) :=
      (hcop.coprime_dvd_left (Nat.mem_divisors.mp hv).1).coprime_dvd_right
        ⟨g₀, (Nat.mul_div_cancel' hg₀_dvd).symm |> fun h => by rw [mul_comm]; exact h⟩
    have hgcd_eq : Nat.gcd (g₀ * v) g = g₀ := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hg₀_dvd]
      rw [Nat.gcd_mul_left, hvc.gcd_eq_one, mul_one]
    ext1
    · exact hgcd_eq
    · rw [hgcd_eq, Nat.mul_div_right v hg₀_pos]
  · intro u _; dsimp only; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left u g)
  · intro _ _; rfl

theorem low_sqfree_mul_split {g Y m' : ℕ} (hg1 : 1 ≤ g) (_hm' : 1 ≤ m')
    (hcop : Nat.Coprime m' g) :
    WeightedPan.low (g * m') Y =
      (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * WeightedPan.low m' (Y / g₁)) -
      (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
        ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) := by
  have hlow_ext : ∀ n W : ℕ, WeightedPan.low n W = ∑ d ∈ Icc 1 W, if d ∣ n then weight d else 0 := by
    intro n W; unfold WeightedPan.low
    apply sum_subset (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    intro d hd hnot; rw [mem_Icc] at hd hnot
    rw [show d = 1 by omega, weight_one, if_pos (one_dvd n)]
  rw [hlow_ext (g * m') Y]
  simp_rw [hlow_ext m']
  let P_dom := (g.divisors ×ˢ Icc 1 Y).filter (fun p => p.1 * p.2 ≤ Y ∧ p.2 ∣ m')
  have hbij : (∑ d₀ ∈ Icc 1 Y, if d₀ ∣ g * m' then weight d₀ else 0) =
      ∑ p ∈ P_dom, weight (p.1 * p.2) := by
    rw [← sum_filter]
    refine sum_bij' (fun d₀ _ => (Nat.gcd d₀ g, d₀ / Nat.gcd d₀ g)) (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
    · intro d₀ hd₀; dsimp only
      obtain ⟨hdI, hdvd⟩ := mem_filter.mp hd₀
      obtain ⟨hd1, hdY⟩ := mem_Icc.mp hdI
      let g₁ := Nat.gcd d₀ g
      have hg₁_d : g₁ ∣ d₀ := Nat.gcd_dvd_left d₀ g
      have hg₁_g : g₁ ∣ g := Nat.gcd_dvd_right d₀ g
      have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁_g hg1
      have hmul : g₁ * (d₀ / g₁) = d₀ := Nat.mul_div_cancel' hg₁_d
      have hcop_dg : Nat.Coprime (d₀ / g₁) (g / g₁) := by
        have h1 : Nat.gcd (g₁ * (d₀ / g₁)) (g₁ * (g / g₁)) = g₁ := by
          rw [hmul, Nat.mul_div_cancel' hg₁_g]
        rw [Nat.gcd_mul_left] at h1
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg₁_pos (h1.trans (mul_one g₁).symm))
      have hd₁_m' : d₀ / g₁ ∣ m' := by
        have h1 : g₁ * (d₀ / g₁) ∣ g₁ * ((g / g₁) * m') := by
          rwa [hmul, ← mul_assoc, Nat.mul_div_cancel' hg₁_g]
        exact hcop_dg.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg₁_pos).mp h1)
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hg₁_g, (show g ≠ 0 by omega)⟩,
         mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hg₁_d) hg₁_pos, (Nat.div_le_self d₀ g₁).trans hdY⟩⟩,
        hmul.symm ▸ hdY, hd₁_m'⟩
    · rintro ⟨g₁, d₁⟩ hp; dsimp only
      obtain ⟨hpr, hleY, hd₁_m'⟩ := mem_filter.mp hp
      obtain ⟨hg₁, hd₁I⟩ := mem_product.mp hpr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hg₁) (mem_Icc.mp hd₁I).1, hleY⟩,
        Nat.mul_dvd_mul (Nat.mem_divisors.mp hg₁).1 hd₁_m'⟩
    · intro d₀ _; dsimp only; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ g)
    · rintro ⟨g₁, d₁⟩ hp; dsimp only
      obtain ⟨hpr, _, hd₁_m'⟩ := mem_filter.mp hp
      obtain ⟨hg₁, _⟩ := mem_product.mp hpr
      have hg₁_dvd := (Nat.mem_divisors.mp hg₁).1
      have hg₁_pos := Nat.pos_of_mem_divisors hg₁
      have hdc : Nat.Coprime d₁ (g / g₁) :=
        (hcop.coprime_dvd_left hd₁_m').coprime_dvd_right
          ⟨g₁, by rw [mul_comm]; exact (Nat.mul_div_cancel' hg₁_dvd).symm⟩
      have hgcd_eq : Nat.gcd (g₁ * d₁) g = g₁ := by
        conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hg₁_dvd]
        rw [Nat.gcd_mul_left, hdc.gcd_eq_one, mul_one]
      ext1; · exact hgcd_eq
      · rw [hgcd_eq, Nat.mul_div_right d₁ hg₁_pos]
    · intro d₀ _; dsimp only; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₀ g)]
  rw [hbij, ← sum_sub_distrib]
  have hfib2 : (∑ p ∈ P_dom, weight (p.1 * p.2)) =
      ∑ g₁ ∈ g.divisors, ∑ d₁ ∈ Icc 1 (Y / g₁),
        if d₁ ∣ m' then weight (g₁ * d₁) else 0 := by
    dsimp [P_dom]; rw [sum_filter, sum_product]
    refine sum_congr rfl fun g₁ hg₁ => ?_
    have hg₁_pos := Nat.pos_of_mem_divisors hg₁
    have hsub_sum : (∑ d₁ ∈ Icc 1 Y, if g₁ * d₁ ≤ Y ∧ d₁ ∣ m' then weight (g₁ * d₁) else 0) =
        ∑ d₁ ∈ Icc 1 (Y / g₁), if g₁ * d₁ ≤ Y ∧ d₁ ∣ m' then weight (g₁ * d₁) else 0 := by
      symm; apply sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self Y g₁))
      intro d₁ hd₁ hnot; rw [mem_Icc] at hd₁ hnot
      have hgt : ¬ (g₁ * d₁ ≤ Y) := fun hle =>
        hnot ⟨hd₁.1, (Nat.le_div_iff_mul_le hg₁_pos).mpr (by rwa [mul_comm])⟩
      exact if_neg fun h => hgt h.1
    rw [hsub_sum]
    refine sum_congr rfl fun d₁ hd₁ => ?_
    have hle : g₁ * d₁ ≤ Y := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg₁_pos).mp (mem_Icc.mp hd₁).2
    by_cases hdm : d₁ ∣ m' <;> simp [hle, hdm]
  rw [hfib2]
  refine sum_congr rfl fun g₁ hg₁ => ?_
  have hg₁_pos := Nat.pos_of_mem_divisors hg₁
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d₁ hd₁ => ?_
  have hd₁_pos := (mem_Icc.mp hd₁).1
  by_cases hdm : d₁ ∣ m'
  · rw [if_pos hdm, if_pos hdm, if_pos hdm]
    have hcg : Nat.Coprime g₁ d₁ :=
      (hcop.coprime_dvd_left hdm).symm.coprime_dvd_left (Nat.mem_divisors.mp hg₁).1
    unfold weight
    rw [isMultiplicative_moebius.map_mul_of_coprime hcg, Int.cast_mul, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hg₁_pos.ne') (by exact_mod_cast (show d₁ ≠ 0 by omega))]
    ring
  · simp [hdm]

theorem muTypeI_sqfree_mul_split {g U V m' : ℕ} (hg1 : 1 ≤ g) (hsfg : Squarefree g)
    (hm' : 1 ≤ m') (hcop : Nat.Coprime m' g) :
    muTypeI U V (g * m') =
      ∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
        (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m' := by
  rw [muTypeI_eq_neg_rect_sum U V (Nat.mul_pos hg1 hm')]
  simp_rw [muTypeI_eq_neg_rect_sum _ _ hm', mul_neg, sum_neg_distrib]
  congr 1
  -- Restrict LHS to `Squarefree w.1 ∧ Squarefree w.2` (where `moebius ≠ 0`)
  let L_sf := ((Icc 1 U ×ˢ Icc 1 V).filter (fun w => w.1 * w.2 ∣ g * m')).filter
    (fun w => Squarefree w.1 ∧ Squarefree w.2)
  have hlhs_sf : (∑ w ∈ (Icc 1 U ×ˢ Icc 1 V).filter (fun w => w.1 * w.2 ∣ g * m'),
      (moebius w.1 : ℝ) * (moebius w.2 : ℝ)) =
      ∑ w ∈ L_sf, (moebius w.1 : ℝ) * (moebius w.2 : ℝ) := by
    symm; apply sum_subset (filter_subset _ _)
    rintro ⟨a, b⟩ _ hnot; rw [mem_filter] at hnot
    by_cases hsa : Squarefree a
    · have hsb : ¬ Squarefree b := fun h => hnot ⟨by assumption, hsa, h⟩
      rw [moebius_eq_zero_of_not_squarefree hsb, Int.cast_zero, mul_zero]
    · rw [moebius_eq_zero_of_not_squarefree hsa, Int.cast_zero, zero_mul]
  let G_pairs := (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2)
  let R_sf := G_pairs.sigma (fun z =>
    ((Icc 1 (U / z.1) ×ˢ Icc 1 (V / z.2)).filter (fun w' => w'.1 * w'.2 ∣ m')).filter
      (fun w' => Squarefree w'.1 ∧ Squarefree w'.2))
  have hrhs_sf : (∑ z ∈ G_pairs,
      (moebius z.1 : ℝ) * (moebius z.2 : ℝ) *
        ∑ w' ∈ (Icc 1 (U / z.1) ×ˢ Icc 1 (V / z.2)).filter (fun w' => w'.1 * w'.2 ∣ m'),
          (moebius w'.1 : ℝ) * (moebius w'.2 : ℝ)) =
      ∑ q ∈ R_sf, (moebius q.1.1 : ℝ) * (moebius q.1.2 : ℝ) *
        ((moebius q.2.1 : ℝ) * (moebius q.2.2 : ℝ)) := by
    dsimp [R_sf]; rw [sum_sigma]
    refine sum_congr rfl fun z _ => ?_
    dsimp only
    rw [← mul_sum]; congr 1
    symm; apply sum_subset (filter_subset _ _)
    rintro ⟨a', b'⟩ _ hnot; rw [mem_filter] at hnot
    by_cases hsa : Squarefree a'
    · have hsb : ¬ Squarefree b' := fun h => hnot ⟨by assumption, hsa, h⟩
      rw [moebius_eq_zero_of_not_squarefree hsb, Int.cast_zero, mul_zero]
    · rw [moebius_eq_zero_of_not_squarefree hsa, Int.cast_zero, zero_mul]
  rw [hlhs_sf]
  change _ = ∑ z ∈ G_pairs, _
  rw [hrhs_sf]
  refine sum_bij'
    (fun w _ => ⟨(Nat.gcd w.1 g, Nat.gcd w.2 g), (w.1 / Nat.gcd w.1 g, w.2 / Nat.gcd w.2 g)⟩)
    (fun q _ => (q.1.1 * q.2.1, q.1.2 * q.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hw; dsimp only
    obtain ⟨hw1, hsa, hsb⟩ := mem_filter.mp hw
    dsimp only at hw1 hsa hsb
    obtain ⟨hpr, hdvd_ab⟩ := mem_filter.mp hw1
    obtain ⟨haI, hbI⟩ := mem_product.mp hpr
    obtain ⟨ha1, haU⟩ := mem_Icc.mp haI
    obtain ⟨hb1, hbV⟩ := mem_Icc.mp hbI
    let g₁ := Nat.gcd a g
    let g₂ := Nat.gcd b g
    have hg₁_g : g₁ ∣ g := Nat.gcd_dvd_right a g
    have hg₂_g : g₂ ∣ g := Nat.gcd_dvd_right b g
    have hg₁_pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁_g hg1
    have hg₂_pos : 0 < g₂ := Nat.pos_of_dvd_of_pos hg₂_g hg1
    have hcop_g12 : Nat.Coprime g₁ g₂ := by
      by_contra hnc
      obtain ⟨p, hp, hp1, hp2⟩ := BadModulus.common_prime hnc
      have hp2_ab : p ^ 2 ∣ a * b := by
        rw [sq]; exact Nat.mul_dvd_mul (dvd_trans hp1 (Nat.gcd_dvd_left a g))
          (dvd_trans hp2 (Nat.gcd_dvd_left b g))
      have hp2_gm : p ^ 2 ∣ g * m' := dvd_trans hp2_ab hdvd_ab
      have hcp2_m : Nat.Coprime (p ^ 2) m' :=
        (hcop.coprime_dvd_right (dvd_trans hp1 hg₁_g)).symm.pow_left 2
      have hp2_g : p ^ 2 ∣ g := hcp2_m.dvd_of_dvd_mul_right hp2_gm
      exact hp.ne_one (Nat.isUnit_iff.mp (hsfg p (by rwa [← sq])))
    have hm1 : g₁ * (a / g₁) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a g)
    have hm2 : g₂ * (b / g₂) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b g)
    have hca'_g : Nat.Coprime (a / g₁) g := by
      have hc1 : Nat.Coprime (a / g₁) (g / g₁) := by
        have h := Nat.gcd_mul_left g₁ (a / g₁) (g / g₁)
        rw [hm1, Nat.mul_div_cancel' hg₁_g] at h
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg₁_pos (h.symm.trans (mul_one g₁).symm))
      have hc2 : Nat.Coprime (a / g₁) g₁ :=
        (Nat.coprime_of_squarefree_mul (by rw [hm1]; exact hsa)).symm
      rw [← Nat.mul_div_cancel' hg₁_g]
      exact Nat.coprime_mul_iff_right.mpr ⟨hc2, hc1⟩
    have hcb'_g : Nat.Coprime (b / g₂) g := by
      have hc1 : Nat.Coprime (b / g₂) (g / g₂) := by
        have h := Nat.gcd_mul_left g₂ (b / g₂) (g / g₂)
        rw [hm2, Nat.mul_div_cancel' hg₂_g] at h
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg₂_pos (h.symm.trans (mul_one g₂).symm))
      have hc2 : Nat.Coprime (b / g₂) g₂ :=
        (Nat.coprime_of_squarefree_mul (by rw [hm2]; exact hsb)).symm
      rw [← Nat.mul_div_cancel' hg₂_g]
      exact Nat.coprime_mul_iff_right.mpr ⟨hc2, hc1⟩
    have hab_eq : a * b = ((a / g₁) * (b / g₂)) * (g₁ * g₂) := by
      calc a * b = (g₁ * (a / g₁)) * (g₂ * (b / g₂)) := by rw [hm1, hm2]
        _ = ((a / g₁) * (b / g₂)) * (g₁ * g₂) := by ring
    have hdvd_m' : (a / g₁) * (b / g₂) ∣ m' :=
      (Nat.coprime_mul_iff_left.mpr ⟨hca'_g, hcb'_g⟩).dvd_of_dvd_mul_left
        (dvd_trans ⟨g₁ * g₂, hab_eq⟩ hdvd_ab)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg₁_g, (show g ≠ 0 by omega)⟩,
       Nat.mem_divisors.mpr ⟨hg₂_g, (show g ≠ 0 by omega)⟩⟩, hcop_g12⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a g)) hg₁_pos, Nat.div_le_div_right haU⟩,
         mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_left b g)) hg₂_pos, Nat.div_le_div_right hbV⟩⟩,
        hdvd_m'⟩,
        hsa.squarefree_of_dvd ⟨g₁, by rw [mul_comm]; exact hm1.symm⟩,
        hsb.squarefree_of_dvd ⟨g₂, by rw [mul_comm]; exact hm2.symm⟩⟩⟩
  · rintro ⟨⟨g₁, g₂⟩, ⟨a', b'⟩⟩ hq; dsimp only
    obtain ⟨hz, hw'⟩ := mem_sigma.mp hq
    obtain ⟨hg12, hcop12⟩ := mem_filter.mp hz
    obtain ⟨hg₁, hg₂⟩ := mem_product.mp hg12
    obtain ⟨hw1, hsa', hsb'⟩ := mem_filter.mp hw'
    obtain ⟨hpr', hdvd_m'⟩ := mem_filter.mp hw1
    obtain ⟨ha'I, hb'I⟩ := mem_product.mp hpr'
    obtain ⟨ha'1, ha'U⟩ := mem_Icc.mp ha'I
    obtain ⟨hb'1, hb'V⟩ := mem_Icc.mp hb'I
    have hg₁_g := (Nat.mem_divisors.mp hg₁).1
    have hg₂_g := (Nat.mem_divisors.mp hg₂).1
    have hg₁_pos := Nat.pos_of_mem_divisors hg₁
    have hg₂_pos := Nat.pos_of_mem_divisors hg₂
    have hg12_dvd_g : g₁ * g₂ ∣ g := hcop12.mul_dvd_of_dvd_of_dvd hg₁_g hg₂_g
    have hca'_g : Nat.Coprime a' g := hcop.coprime_dvd_left (dvd_trans (dvd_mul_right a' b') hdvd_m')
    have hcb'_g : Nat.Coprime b' g := hcop.coprime_dvd_left (dvd_trans (dvd_mul_left b' a') hdvd_m')
    have hdvd_gm : (g₁ * a') * (g₂ * b') ∣ g * m' := by
      rw [show (g₁ * a') * (g₂ * b') = (g₁ * g₂) * (a' * b') by ring]
      exact Nat.mul_dvd_mul hg12_dvd_g hdvd_m'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.mul_pos hg₁_pos ha'1, (Nat.mul_le_mul_left g₁ ha'U).trans (Nat.mul_div_le U g₁)⟩,
       mem_Icc.mpr ⟨Nat.mul_pos hg₂_pos hb'1, (Nat.mul_le_mul_left g₂ hb'V).trans (Nat.mul_div_le V g₂)⟩⟩,
      hdvd_gm⟩,
      (Nat.squarefree_mul (hca'_g.coprime_dvd_right hg₁_g).symm).mpr ⟨hsfg.squarefree_of_dvd hg₁_g, hsa'⟩,
      (Nat.squarefree_mul (hcb'_g.coprime_dvd_right hg₂_g).symm).mpr ⟨hsfg.squarefree_of_dvd hg₂_g, hsb'⟩⟩
  · rintro ⟨a, b⟩ _; dsimp only
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a g), Nat.mul_div_cancel' (Nat.gcd_dvd_left b g)]
  · rintro ⟨⟨g₁, g₂⟩, ⟨a', b'⟩⟩ hq; dsimp only
    obtain ⟨hz, hw'⟩ := mem_sigma.mp hq
    obtain ⟨hg₁, hg₂⟩ := mem_product.mp (mem_filter.mp hz).1
    have hdvd_m' := (mem_filter.mp (mem_filter.mp hw').1).2
    have hg₁_g := (Nat.mem_divisors.mp hg₁).1
    have hg₂_g := (Nat.mem_divisors.mp hg₂).1
    have hg₁_pos := Nat.pos_of_mem_divisors hg₁
    have hg₂_pos := Nat.pos_of_mem_divisors hg₂
    have hca'_g : Nat.Coprime a' (g / g₁) :=
      (hcop.coprime_dvd_left (dvd_trans (dvd_mul_right a' b') hdvd_m')).coprime_dvd_right
        ⟨g₁, by rw [mul_comm]; exact (Nat.mul_div_cancel' hg₁_g).symm⟩
    have hcb'_g : Nat.Coprime b' (g / g₂) :=
      (hcop.coprime_dvd_left (dvd_trans (dvd_mul_left b' a') hdvd_m')).coprime_dvd_right
        ⟨g₂, by rw [mul_comm]; exact (Nat.mul_div_cancel' hg₂_g).symm⟩
    have hgcd1 : Nat.gcd (g₁ * a') g = g₁ := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hg₁_g]
      rw [Nat.gcd_mul_left, hca'_g.gcd_eq_one, mul_one]
    have hgcd2 : Nat.gcd (g₂ * b') g = g₂ := by
      conv_lhs => arg 2; rw [← Nat.mul_div_cancel' hg₂_g]
      rw [Nat.gcd_mul_left, hcb'_g.gcd_eq_one, mul_one]
    rw [hgcd1, hgcd2, Nat.mul_div_right a' hg₁_pos, Nat.mul_div_right b' hg₂_pos]
  · rintro ⟨a, b⟩ hw; dsimp only
    obtain ⟨hw1, hsa, hsb⟩ := mem_filter.mp hw
    dsimp only at hsa hsb
    have hm1 : Nat.gcd a g * (a / Nat.gcd a g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a g)
    have hm2 : Nat.gcd b g * (b / Nat.gcd b g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b g)
    have hc1 : Nat.Coprime (Nat.gcd a g) (a / Nat.gcd a g) :=
      Nat.coprime_of_squarefree_mul (by rw [hm1]; exact hsa)
    have hc2 : Nat.Coprime (Nat.gcd b g) (b / Nat.gcd b g) :=
      Nat.coprime_of_squarefree_mul (by rw [hm2]; exact hsb)
    conv_lhs => rw [← hm1, ← hm2]
    rw [isMultiplicative_moebius.map_mul_of_coprime hc1,
      isMultiplicative_moebius.map_mul_of_coprime hc2, Int.cast_mul, Int.cast_mul]
    ring

theorem reduced_class_sieved_low_approx
    {X M b T Z₀ W Y' s' : ℕ} {B_ρ ε_log ε_plain : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hM1 : 1 ≤ M) (hcb : Nat.Coprime b M)
    (hT1 : 1 ≤ T) (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X)
    (hWX : W ≤ X) (hWTZ : 1 ≤ W / (T * T * Z₀)) (hYs : Y' ≤ s')
    (ρ' : ℕ → ℝ) (hB_ρ : 0 ≤ B_ρ)
    (hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0)
    (hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ B_ρ)
    (hε_log : 0 ≤ ε_log) (hε_plain : 0 ≤ ε_plain)
    (hlogInv : |logInv M W - (M : ℝ) / (M.totient : ℝ)| ≤ ε_log)
    (hplain_W : ∀ R ∈ Icc 2 (T * T * Z₀), ∀ u ∈ Icc (W / R) W, |plainInv (R * M) u| ≤ ε_plain) :
    |(∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' W) -
      (ρ' 1) ^ 2 * (((s' - Y' : ℕ) : ℝ) / (M.totient : ℝ))| ≤
      B_ρ ^ 2 * (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) *
        (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) +
      16 * B_ρ ^ 2 * ((T * T * Z₀ * W : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
  have _ := hε_log
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
  have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
  have hρ'1_sq : (ρ' 1) ^ 2 ≤ B_ρ ^ 2 := by
    have h1 : |ρ' 1| ≤ B_ρ := hρ'_bd 1 (mem_Icc.mpr ⟨le_rfl, hT1⟩)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
      16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
    (tau_pow_sum 2 (T * T)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) ((hmono hTT_X).trans hHX) 4)
        (Nat.cast_nonneg _)).trans_eq (by ring))
  have hr_inv3 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))).trans
      ((tau_pow_inv_sum 3 X).trans ((pow_le_pow_left₀ (hpos X) hHX 8).trans_eq (mul_pow 2 _ 8)))
  have ha_inv1 : (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
      (fun _ _ _ => mul_nonneg (tau_nonneg _) (by positivity))).trans
      (by simpa using ((tau_pow_inv_sum 1 X).trans
        ((pow_le_pow_left₀ (hpos X) hHX 2).trans_eq (mul_pow 2 _ 2))))
  let dens : ℝ := ((s' - Y' : ℕ) : ℝ) / (M : ℝ)
  have hdens_nn : 0 ≤ dens := by dsimp [dens]; positivity
  have hfub : (∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' * WeightedPan.low m' W) =
      ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ *
            ((((Ioc Y' s').filter
              (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) := by
    have hpt : ∀ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' W =
        ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₀ ∈ Icc 2 W,
          if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then
            selbergLambda T ρ' r * ((moebius a₀ : ℝ) * weight d₀)
          else 0 := by
      intro m' hm'
      have hm0 : 0 < m' := lt_of_le_of_lt (Nat.zero_le Y') (mem_Ioc.mp (mem_filter.mp hm').1).1
      rw [presieve_divisor_expansion hm0 ρ']
      have hset_r : m'.divisors.filter (fun r => r ≤ T * T) =
          (Icc 1 (T * T)).filter (fun r => r ∣ m') := by
        ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
               fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
      rw [hset_r, sum_filter]; unfold WeightedPan.low
      rw [mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases hr : r ∣ m' <;> by_cases ha : a₀ ^ 2 ∣ m' <;> by_cases hd₀ : d₀ ∣ m' <;>
        simp [hr, ha, hd₀]
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
    rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
    have hcard_eq : ((((Ioc Y' s').filter
        (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) =
        ∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
          if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then (1 : ℝ) else 0 := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun m' _ => by split_ifs <;> ring
  rw [hfub]
  let Main : ℝ := dens * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
    ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
      ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))
  have hrem : |(∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₀ ∈ Icc 2 W, weight d₀ *
          ((((Ioc Y' s').filter
            (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ)) - Main| ≤
      16 * B_ρ ^ 2 * ((T * T * Z₀ * W : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
    dsimp [Main]
    have hrew : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ *
            ((((Ioc Y' s').filter
              (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ)) -
        dens * (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
        ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ *
              (((((Ioc Y' s').filter
                (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) -
                dens * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₀ _ => by ring
    rw [hrew]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_r : ∀ r ∈ Icc 1 (T * T),
        |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ *
            (((((Ioc Y' s').filter
              (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) -
              dens * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
        B_ρ ^ 2 * (tau r) ^ 2 * ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ))) := by
      intro r hr
      have hr1 := (mem_Icc.mp hr).1
      have hlam := selbergLambda_abs_le_tau_sq T ρ' hB_ρ hρ'_bd hr1
      rw [abs_mul]; refine mul_le_mul hlam ?_ (abs_nonneg _) (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ ((W : ℝ) * Real.log (X : ℝ)) fun a₀ ha₀ => ?_).trans ?_
      · have ha₀1 := (mem_Icc.mp ha₀).1
        have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ)) fun d₀ hd₀ => ?_).trans ?_
        · obtain ⟨hd₀2, hd₀W⟩ := mem_Icc.mp hd₀
          have hL1 : 1 ≤ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
            Nat.lcm_pos (by omega) (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
          have hlat := crt_progression_div_count_approx hM1 hL1 hcb hYs
          rw [abs_mul]
          exact (mul_le_mul (BadModulus.weight_bound (by omega) (hd₀W.trans hWX))
            hlat (abs_nonneg _) hlog_pos.le).trans_eq (mul_one _)
        · rw [nsmul_eq_mul, Nat.card_Icc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show W + 1 - 2 ≤ W by omega)) hlog_pos.le
      · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ r ∈ Icc 1 (T * T), _)
        ≤ B_ρ ^ 2 * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) * ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ))) := by
          refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
      _ ≤ B_ρ ^ 2 * (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
            ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tau2 (sq_nonneg B_ρ)) (by positivity)
      _ = 16 * B_ρ ^ 2 * ((T * T * Z₀ * W : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 5 := by push_cast; ring
  have hmain : |Main - (ρ' 1) ^ 2 * (((s' - Y' : ℕ) : ℝ) / (M.totient : ℝ))| ≤
      B_ρ ^ 2 * dens * (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) := by
    let P_box := Icc 1 (T * T) ×ˢ Icc 1 Z₀
    have h11_mem : (1, 1) ∈ P_box :=
      mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.mul_pos hT1 hT1⟩, mem_Icc.mpr ⟨le_rfl, hZ1⟩⟩
    have hbox_eq : Main =
        dens * ((ρ' 1) ^ 2 * logInv M W) +
        dens * ∑ z ∈ P_box.erase (1, 1),
          selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2))) := by
      dsimp only [Main]
      have hprod : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
          ∑ z ∈ P_box, selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2))) := by
        dsimp only [P_box]; rw [sum_product]
        exact sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have hterm11 : selbergLambda T ρ' (1, 1).1 * (moebius (1, 1).2 : ℝ) *
          (∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm (1, 1).1 ((1, 1).2 ^ 2)))) =
          (ρ' 1) ^ 2 * logInv M W := by
        dsimp only
        rw [selbergLambda_one_sq hT1 ρ', moebius_apply_one, Int.cast_one, mul_one]
        have hlcm1 : ∀ d₀, Nat.lcm d₀ (Nat.lcm 1 (1 ^ 2)) = d₀ := fun d₀ => by simp
        simp_rw [hlcm1]; rw [invCop_low_r1]
      rw [hprod, ← add_sum_erase _ _ h11_mem, hterm11]; ring
    rw [hbox_eq]
    have hdens_id : (ρ' 1) ^ 2 * (((s' - Y' : ℕ) : ℝ) / (M.totient : ℝ)) =
        dens * ((ρ' 1) ^ 2 * ((M : ℝ) / (M.totient : ℝ))) := by
      dsimp [dens]
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      have hMt_ne : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      field_simp [hM_ne, hMt_ne]; ring
    rw [hdens_id]
    have hcomb : (dens * ((ρ' 1) ^ 2 * logInv M W) +
        dens * ∑ z ∈ P_box.erase (1, 1),
          selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))) -
        dens * ((ρ' 1) ^ 2 * ((M : ℝ) / (M.totient : ℝ))) =
        dens * ((ρ' 1) ^ 2 * (logInv M W - (M : ℝ) / (M.totient : ℝ))) +
        dens * ∑ z ∈ P_box.erase (1, 1),
          selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2))) := by ring
    rw [hcomb]
    have hgt1 : |∑ z ∈ P_box.erase (1, 1),
        selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))| ≤
        3 * B_ρ ^ 2 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hper_z : ∀ z ∈ P_box.erase (1, 1),
          |selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))| ≤
          (3 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
            (((tau z.1) ^ 3 * (z.1 : ℝ)⁻¹) * (tau z.2 * (z.2 : ℝ)⁻¹)) := by
        intro z hz
        obtain ⟨hne11, hz_mem⟩ := mem_erase.mp hz
        obtain ⟨hr, ha₀⟩ := mem_product.mp hz_mem
        obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
        obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
        have hrhs_nn : 0 ≤ (3 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
            (((tau z.1) ^ 3 * (z.1 : ℝ)⁻¹) * (tau z.2 * (z.2 : ℝ)⁻¹)) :=
          mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))
              (mul_nonneg (tau_nonneg _) (by positivity)))
        by_cases hsfr : Squarefree z.1
        · by_cases hsfa : Squarefree z.2
          · let R := Nat.lcm z.1 z.2
            have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
            have hR2 : 2 ≤ R := by
              by_contra hlt2; have hR_eq1 : R = 1 := by omega
              exact hne11 (Prod.ext (Nat.eq_one_of_dvd_one (hR_eq1 ▸ Nat.dvd_lcm_left z.1 z.2))
                (Nat.eq_one_of_dvd_one (hR_eq1 ▸ Nat.dvd_lcm_right z.1 z.2)))
            have hR_le : R ≤ T * T * Z₀ := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
            have hann := invCop_low_gt1_annihilation (M := M) hsfr hsfa hR2
              (hR_le.trans hTTZ_X) hWX (hWTZ.trans (Nat.div_le_div_left hR_le hR1))
              (hplain_W R (mem_Icc.mpr ⟨hR2, hR_le⟩))
            have hlam := selbergLambda_abs_le_tau_sq T ρ' hB_ρ hρ'_bd hr1
            have hmu : |(moebius z.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            have htauR : tau R ≤ tau z.1 * tau z.2 := by
              have hdiv_sub : R.divisors ⊆ (z.1 * z.2).divisors := fun u hu => by
                rw [Nat.mem_divisors] at hu ⊢
                exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul z.1 z.2), (Nat.mul_pos hr1 ha₀1).ne'⟩
              exact (show tau R ≤ tau (z.1 * z.2) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                (VaughanDivisors.submul z.1 z.2)
            have hr_le_R : (z.1 : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hR1 (Nat.dvd_lcm_left z.1 z.2)
            have hinvR : ((R : ℝ) * (z.2 : ℝ))⁻¹ ≤ ((z.1 : ℝ) * (z.2 : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hr_le_R (Nat.cast_nonneg z.2))
            rw [div_eq_mul_inv] at hann
            rw [abs_mul, abs_mul]
            calc |selbergLambda T ρ' z.1| * |(moebius z.2 : ℝ)| * _
                ≤ (B_ρ ^ 2 * (tau z.1) ^ 2) * 1 *
                    (3 * ε_plain * Real.log (X : ℝ) * (tau z.1 * tau z.2) *
                      ((z.1 : ℝ) * (z.2 : ℝ))⁻¹) := by
                  refine mul_le_mul (mul_le_mul hlam hmu (abs_nonneg _) (by positivity)) ?_
                    (abs_nonneg _) (by positivity)
                  exact hann.trans (mul_le_mul (mul_le_mul_of_nonneg_left htauR (by positivity)) hinvR
                    (by positivity) (mul_nonneg (by positivity) (mul_nonneg (tau_nonneg _) (tau_nonneg _))))
              _ = _ := by rw [mul_inv]; ring
          · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, mul_zero, zero_mul, abs_zero]
            exact hrhs_nn
        · rw [selbergLambda_zero_of_not_squarefree T ρ' hρ'_sf hsfr, zero_mul, zero_mul, abs_zero]
          exact hrhs_nn
      calc (∑ z ∈ P_box.erase (1, 1), _)
          ≤ ∑ z ∈ P_box, (3 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
              (((tau z.1) ^ 3 * (z.1 : ℝ)⁻¹) * (tau z.2 * (z.2 : ℝ)⁻¹)) :=
            (sum_le_sum hper_z).trans
              (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun z _ _ =>
                mul_nonneg (by positivity)
                  (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))
                    (mul_nonneg (tau_nonneg _) (by positivity))))
        _ = (3 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
              (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) *
              (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
            dsimp only [P_box]
            rw [← mul_sum, sum_product]
            have hprod_ra : (∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀,
                ((tau r) ^ 3 * (r : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹)) =
                (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) *
                  (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
              rw [sum_mul]
              exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
            rw [hprod_ra]; ring
        _ ≤ (3 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
              ((2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8) * ((2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_inv3 (by positivity)) ha_inv1
              (sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _) (by positivity)) (by positivity)
        _ = 3 * B_ρ ^ 2 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11 := by ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hdens_nn, abs_of_nonneg (sq_nonneg (ρ' 1))]
    have h1 : dens * ((ρ' 1) ^ 2 * |logInv M W - (M : ℝ) / (M.totient : ℝ)|) ≤
        dens * (B_ρ ^ 2 * ε_log) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hρ'1_sq hlogInv (abs_nonneg _) (sq_nonneg B_ρ)) hdens_nn
    have h2 := mul_le_mul_of_nonneg_left hgt1 hdens_nn
    linarith
  have htri := abs_sub_le
    (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₀ ∈ Icc 2 W, weight d₀ *
          ((((Ioc Y' s').filter
            (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ))
    Main ((ρ' 1) ^ 2 * (((s' - Y' : ℕ) : ℝ) / (M.totient : ℝ)))
  dsimp [dens] at hmain
  linarith [htri, hrem, hmain]

theorem reduced_class_sieved_moebius_bound
    {X M b T Z₀ W Y' s' : ℕ} {B_ρ ε_plain : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hM1 : 1 ≤ M) (hcb : Nat.Coprime b M)
    (hT1 : 1 ≤ T) (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X) (hYs : Y' ≤ s')
    (ρ' : ℕ → ℝ) (hB_ρ : 0 ≤ B_ρ)
    (hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0)
    (hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ B_ρ)
    (hε_plain : 0 ≤ ε_plain)
    (hplain_W : ∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₁ ∈ R.divisors, |plainInv (R * M) (W / R₁)| ≤ ε_plain) :
    |∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' *
        (∑ d₁ ∈ Icc 1 W, if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)| ≤
      B_ρ ^ 2 * (2 : ℝ) ^ 10 * (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) * ε_plain * (Real.log (X : ℝ)) ^ 10 +
      16 * B_ρ ^ 2 * ((T * T * Z₀ * W : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
  have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
  have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
      16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
    (tau_pow_sum 2 (T * T)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) ((hmono hTT_X).trans hHX) 4)
        (Nat.cast_nonneg _)).trans_eq (by ring))
  have hr_inv3 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))).trans
      ((tau_pow_inv_sum 3 X).trans ((pow_le_pow_left₀ (hpos X) hHX 8).trans_eq (mul_pow 2 _ 8)))
  have ha_inv1 : (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
      (fun _ _ _ => mul_nonneg (tau_nonneg _) (by positivity))).trans
      (by simpa using ((tau_pow_inv_sum 1 X).trans
        ((pow_le_pow_left₀ (hpos X) hHX 2).trans_eq (mul_pow 2 _ 2))))
  let dens : ℝ := ((s' - Y' : ℕ) : ℝ) / (M : ℝ)
  have hdens_nn : 0 ≤ dens := by dsimp [dens]; positivity
  have hfub : (∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' *
        (∑ d₁ ∈ Icc 1 W, if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)) =
      ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
            ((((Ioc Y' s').filter
              (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) := by
    have hpt : ∀ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' *
          (∑ d₁ ∈ Icc 1 W, if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) =
        ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₁ ∈ Icc 1 W,
          if Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m' then
            selbergLambda T ρ' r * ((moebius a₀ : ℝ) * (moebius d₁ : ℝ))
          else 0 := by
      intro m' hm'
      have hm0 : 0 < m' := lt_of_le_of_lt (Nat.zero_le Y') (mem_Ioc.mp (mem_filter.mp hm').1).1
      rw [presieve_divisor_expansion hm0 ρ']
      have hset_r : m'.divisors.filter (fun r => r ≤ T * T) =
          (Icc 1 (T * T)).filter (fun r => r ∣ m') := by
        ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
               fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
      rw [hset_r, sum_filter, mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₁ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases hr : r ∣ m' <;> by_cases ha : a₀ ^ 2 ∣ m' <;> by_cases hd₁ : d₁ ∣ m' <;>
        simp [hr, ha, hd₁]
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
    rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₁ _ => ?_
    have hcard_eq : ((((Ioc Y' s').filter
        (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) =
        ∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
          if Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m' then (1 : ℝ) else 0 := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun m' _ => by split_ifs <;> ring
  rw [hfub]
  let Main : ℝ := dens * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
    ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
      ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))
  have hrem : |(∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
          ((((Ioc Y' s').filter
            (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ)) - Main| ≤
      16 * B_ρ ^ 2 * ((T * T * Z₀ * W : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    dsimp [Main]
    have hrew : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
            ((((Ioc Y' s').filter
              (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ)) -
        dens * (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))) =
        ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
              (((((Ioc Y' s').filter
                (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) -
                dens * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))) := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₁ _ => by ring
    rw [hrew]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_r : ∀ r ∈ Icc 1 (T * T),
        |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
            (((((Ioc Y' s').filter
              (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) -
              dens * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))))| ≤
        B_ρ ^ 2 * (tau r) ^ 2 * ((Z₀ : ℝ) * (W : ℝ)) := by
      intro r hr
      have hr1 := (mem_Icc.mp hr).1
      have hlam := selbergLambda_abs_le_tau_sq T ρ' hB_ρ hρ'_bd hr1
      rw [abs_mul]; refine mul_le_mul hlam ?_ (abs_nonneg _) (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (W : ℝ) fun a₀ ha₀ => ?_).trans ?_
      · have ha₀1 := (mem_Icc.mp ha₀).1
        have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ (1 : ℝ) fun d₁ hd₁ => ?_).trans ?_
        · have hd₁1 := (mem_Icc.mp hd₁).1
          have hL1 : 1 ≤ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) :=
            Nat.lcm_pos hd₁1 (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
          have hlat := crt_progression_div_count_approx hM1 hL1 hcb hYs
          have hmu1 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          rw [abs_mul]; exact (mul_le_mul hmu1 hlat (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
      · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ r ∈ Icc 1 (T * T), _)
        ≤ B_ρ ^ 2 * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) * ((Z₀ : ℝ) * (W : ℝ)) := by
          refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
      _ ≤ B_ρ ^ 2 * (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) * ((Z₀ : ℝ) * (W : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tau2 (sq_nonneg B_ρ)) (by positivity)
      _ = 16 * B_ρ ^ 2 * ((T * T * Z₀ * W : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 := by push_cast; ring
  have hmain : |Main| ≤ B_ρ ^ 2 * (2 : ℝ) ^ 10 * dens * ε_plain * (Real.log (X : ℝ)) ^ 10 := by
    dsimp [Main]; rw [abs_mul, abs_of_nonneg hdens_nn]
    have hsum : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
        B_ρ ^ 2 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 10 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hsum_a_nn : 0 ≤ ∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹ :=
        sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _) (by positivity)
      have hper_r : ∀ r ∈ Icc 1 (T * T),
          |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
          (B_ρ ^ 2 * ε_plain) * ((tau r) ^ 3 * (r : ℝ)⁻¹) *
            (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
        intro r hr
        obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
        by_cases hsfr : Squarefree r
        · have hlam := selbergLambda_abs_le_tau_sq T ρ' hB_ρ hρ'_bd hr1
          rw [abs_mul]
          have ha_bd : |∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
              (ε_plain * tau r * (r : ℝ)⁻¹) * ∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹ := by
            rw [mul_sum]
            refine (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum (g := fun a₀ => (ε_plain * tau r * (r : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹))
                fun a₀ ha₀ => ?_)
            obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
            have hra_nn : 0 ≤ (ε_plain * tau r * (r : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹) :=
              mul_nonneg (mul_nonneg (mul_nonneg hε_plain (tau_nonneg r)) (by positivity))
                (mul_nonneg (tau_nonneg a₀) (by positivity))
            by_cases hsfa : Squarefree a₀
            · let R := Nat.lcm r a₀
              have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
              have hR_le : R ≤ T * T * Z₀ := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
              have hb := invCop_moebius_sum_bound (M := M) (W := W) hr1 ha₀1 hsfr hsfa hε_plain
                (hplain_W R (mem_Icc.mpr ⟨hR1, hR_le⟩))
              have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have htauR : tau R ≤ tau r * tau a₀ := by
                have hdiv_sub : R.divisors ⊆ (r * a₀).divisors := fun u hu => by
                  rw [Nat.mem_divisors] at hu ⊢
                  exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 ha₀1).ne'⟩
                exact (show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                  (VaughanDivisors.submul r a₀)
              have hr_le_R : (r : ℝ) ≤ (R : ℝ) := by
                exact_mod_cast Nat.le_of_dvd hR1 (Nat.dvd_lcm_left r a₀)
              have hinvR : ((R : ℝ) * (a₀ : ℝ))⁻¹ ≤ ((r : ℝ) * (a₀ : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hr_le_R (Nat.cast_nonneg a₀))
              rw [div_eq_mul_inv] at hb; rw [abs_mul]
              calc |(moebius a₀ : ℝ)| * _
                  ≤ 1 * (ε_plain * (tau r * tau a₀) * ((r : ℝ) * (a₀ : ℝ))⁻¹) :=
                    mul_le_mul hmu (hb.trans (mul_le_mul
                      (mul_le_mul_of_nonneg_left htauR hε_plain) hinvR
                      (by positivity) (mul_nonneg hε_plain (mul_nonneg (tau_nonneg r) (tau_nonneg a₀)))))
                      (abs_nonneg _) zero_le_one
                _ = _ := by rw [mul_inv]; ring
            · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, abs_zero]
              exact hra_nn
          calc |selbergLambda T ρ' r| * _
              ≤ (B_ρ ^ 2 * (tau r) ^ 2) * ((ε_plain * tau r * (r : ℝ)⁻¹) * ∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) :=
                mul_le_mul hlam ha_bd (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · rw [selbergLambda_zero_of_not_squarefree T ρ' hρ'_sf hsfr, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity)))
            hsum_a_nn
      calc (∑ r ∈ Icc 1 (T * T), _)
          ≤ (B_ρ ^ 2 * ε_plain) * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) *
              (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
            refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
        _ ≤ (B_ρ ^ 2 * ε_plain) * ((2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8) *
              ((2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_inv3 (by positivity)) ha_inv1
              hsum_a_nn (by positivity)
        _ = B_ρ ^ 2 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 10 := by ring
    exact (mul_le_mul_of_nonneg_left hsum hdens_nn).trans_eq (by ring)
  have htri := abs_sub_le
    (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
          ((((Ioc Y' s').filter
            (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ))
    Main 0
  rw [sub_zero, sub_zero] at htri
  dsimp [dens] at hmain
  linarith [htri, hrem, hmain]

theorem reduced_class_sieved_muTypeI_bound
    {X M b T U' V' Y Z₀ g Y' s' : ℕ} {B_ρ ε_plain : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hM1 : 1 ≤ M) (hcb : Nat.Coprime b M)
    (hT1 : 1 ≤ T) (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X)
    (hU'X : U' ≤ X) (hV'X : V' ≤ X) (hYX : Y ≤ X) (hUV'_Y : U' * V' ≤ Y)
    (hg1 : 1 ≤ g) (hgX : g ≤ X)
    (hY'1 : 1 ≤ Y') (hYs : Y' ≤ s') (hs'X : s' ≤ X)
    (ρ' : ℕ → ℝ) (hB_ρ : 0 ≤ B_ρ)
    (hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0)
    (hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ B_ρ)
    (hε_plain : 0 ≤ ε_plain)
    (hV'_plain : ∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₂ ∈ R.divisors, |plainInv (R * M) (V' / R₂)| ≤ ε_plain) :
    |∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' * muTypeI U' V' m' *
          (Real.log (g : ℝ) + Real.log (m' : ℝ))| ≤
      6 * B_ρ ^ 2 * (2 : ℝ) ^ 20 * (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) * ε_plain * (Real.log (X : ℝ)) ^ 22 +
      192 * B_ρ ^ 2 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 7 := by
  by_cases hUV0 : U' = 0 ∨ V' = 0
  · have hzero : ∀ m' : ℕ, muTypeI U' V' m' = 0 := by
      intro m'; unfold muTypeI
      have h0 : ∀ d ∈ m'.divisors.filter (fun d => d ≤ U' * V'), gammaUV U' V' d = 0 := by
        intro d hd; exfalso
        have hmul0 : U' * V' = 0 := by rcases hUV0 with rfl | rfl <;> simp
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (hmul0 ▸ (mem_filter.mp hd).2)
        exact (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne' hd0
      rw [sum_eq_zero h0, neg_zero]
    simp_rw [hzero]
    simp only [mul_zero, zero_mul, sum_const_zero, abs_zero]
    positivity
  · have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
    have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
    have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
    have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
        16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
      (tau_pow_sum 2 (T * T)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) ((hmono hTT_X).trans hHX) 4)
          (Nat.cast_nonneg _)).trans_eq (by ring))
    have hr_inv4 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r : ℝ)⁻¹) ≤
        (2 : ℝ) ^ 16 * (Real.log (X : ℝ)) ^ 16 :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
        (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 4) (by positivity))).trans
        ((tau_pow_inv_sum 4 X).trans ((pow_le_pow_left₀ (hpos X) hHX 16).trans_eq (mul_pow 2 _ 16)))
    have ha_inv2 : (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) ≤
        (2 : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 4 :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
        (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 2) (by positivity))).trans
        ((tau_pow_inv_sum 2 X).trans ((pow_le_pow_left₀ (hpos X) hHX 4).trans_eq (mul_pow 2 _ 4)))
    let c_I (m' : ℕ) : ℝ :=
      if Nat.ModEq M m' b then
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * muTypeI U' V' m'
      else 0
    let E₀ : ℝ := 2 * B_ρ ^ 2 * (2 : ℝ) ^ 20 * (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) *
        ε_plain * (Real.log (X : ℝ)) ^ 21 +
      64 * B_ρ ^ 2 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 6
    have hE₀_nn : 0 ≤ E₀ := by dsimp [E₀]; positivity
    have hpref : ∀ u ∈ Icc Y' s', |∑ m' ∈ Ioc Y' u, c_I m'| ≤ E₀ := by
      intro u hu
      obtain ⟨hY'u, hus'⟩ := mem_Icc.mp hu
      let dens_u : ℝ := ((u - Y' : ℕ) : ℝ) / (M : ℝ)
      have hdens_u_nn : 0 ≤ dens_u := by dsimp [dens_u]; positivity
      have hdens_u_le : dens_u ≤ ((s' - Y' : ℕ) : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hus' Y') (Nat.cast_nonneg M)
      have hfub_u : (∑ m' ∈ Ioc Y' u, c_I m') =
          -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                ((((Ioc Y' u).filter
                  (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) := by
        have hdom_u : (∑ m' ∈ Ioc Y' u, c_I m') =
            -∑ m' ∈ (Ioc Y' u).filter (fun m' => Nat.ModEq M m' b),
              (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
                boundedSqPresieve T ρ' m' * (-muTypeI U' V' m') := by
          dsimp [c_I]; rw [sum_filter, ← sum_neg_distrib]
          exact sum_congr rfl fun m' _ => by split_ifs <;> ring
        rw [hdom_u]; congr 1
        have hpt_m : ∀ m' ∈ (Ioc Y' u).filter (fun m' => Nat.ModEq M m' b),
            (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
              boundedSqPresieve T ρ' m' * (-muTypeI U' V' m') =
            ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₀ ∈ Icc 1 (U' * V'),
              if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then
                selbergLambda T ρ' r * ((moebius a₀ : ℝ) * gammaUV U' V' d₀)
              else 0 := by
          intro m' hm'
          have hm0 : 0 < m' := lt_of_le_of_lt (Nat.zero_le Y') (mem_Ioc.mp (mem_filter.mp hm').1).1
          rw [presieve_divisor_expansion hm0 ρ']
          have hset_r : m'.divisors.filter (fun r => r ≤ T * T) =
              (Icc 1 (T * T)).filter (fun r => r ∣ m') := by
            ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
          have hset_d : m'.divisors.filter (fun d₀ => d₀ ≤ U' * V') =
              (Icc 1 (U' * V')).filter (fun d₀ => d₀ ∣ m') := by
            ext d₀; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
          unfold muTypeI
          rw [neg_neg, hset_r, hset_d, sum_filter, sum_filter, mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
          simp only [Nat.lcm_dvd_iff]
          by_cases hr : r ∣ m' <;> by_cases ha : a₀ ^ 2 ∣ m' <;> by_cases hd₀ : d₀ ∣ m' <;>
            simp [hr, ha, hd₀]
        rw [sum_congr rfl hpt_m, sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
        rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
        have hcard_eq : ((((Ioc Y' u).filter
            (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) =
            ∑ m' ∈ (Ioc Y' u).filter (fun m' => Nat.ModEq M m' b),
              if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then (1 : ℝ) else 0 := by
          rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [hcard_eq, mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun m' _ => by split_ifs <;> ring
      rw [hfub_u]
      let Main_u : ℝ := -dens_u * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
            invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))
      have hrem_u : |(-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
              ((((Ioc Y' u).filter
                (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ)) - Main_u| ≤
          64 * B_ρ ^ 2 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
        dsimp [Main_u]
        have hrew : (-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                ((((Ioc Y' u).filter
                  (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ)) -
            (-dens_u * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
              ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                  invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
            -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
              ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                  (((((Ioc Y' u).filter
                    (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) -
                    dens_u * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) := by
          simp only [neg_mul, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₀ _ => by ring
        rw [hrew, abs_neg]
        have hd_sum : (∑ d₀ ∈ Icc 1 (U' * V'), tau d₀) ≤
            4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hH_UV : H (U' * V') ≤ 2 * Real.log (X : ℝ) := (hmono (hUV'_Y.trans hYX)).trans hHX
          have hc := tau_pow_sum 1 (U' * V')
          simp only [pow_one] at hc
          calc (∑ d₀ ∈ Icc 1 (U' * V'), tau d₀)
              ≤ ((U' * V' : ℕ) : ℝ) * (H (U' * V')) ^ 2 := hc
            _ ≤ (Y : ℝ) * (2 * Real.log (X : ℝ)) ^ 2 :=
                mul_le_mul (by exact_mod_cast hUV'_Y) (pow_le_pow_left₀ (hpos _) hH_UV 2)
                  (pow_nonneg (hpos _) 2) (Nat.cast_nonneg Y)
            _ = 4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hper_r : ∀ r ∈ Icc 1 (T * T),
            |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                (((((Ioc Y' u).filter
                  (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ) -
                  dens_u * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
            B_ρ ^ 2 * (tau r) ^ 2 * ((Z₀ : ℝ) * (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
          intro r hr
          have hr1 := (mem_Icc.mp hr).1
          have hlam := selbergLambda_abs_le_tau_sq T ρ' hB_ρ hρ'_bd hr1
          rw [abs_mul]; refine mul_le_mul hlam ?_ (abs_nonneg _) (by positivity)
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) fun a₀ ha₀ => ?_).trans ?_
          · have ha₀1 := (mem_Icc.mp ha₀).1
            have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
            refine (abs_sum_le_sum_abs _ _).trans ?_
            refine (sum_le_sum fun d₀ hd₀ => ?_).trans hd_sum
            have hd₀1 := (mem_Icc.mp hd₀).1
            have hL1 : 1 ≤ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
              Nat.lcm_pos hd₀1 (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
            have hlat := crt_progression_div_count_approx hM1 hL1 hcb hY'u
            rw [abs_mul]
            exact (mul_le_mul (gammaUV_abs_le_tau U' V' d₀) hlat (abs_nonneg _) (tau_nonneg d₀)).trans_eq (mul_one _)
          · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        calc (∑ r ∈ Icc 1 (T * T), _)
            ≤ B_ρ ^ 2 * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) *
                ((Z₀ : ℝ) * (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
              refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
          _ ≤ B_ρ ^ 2 * (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
                ((Z₀ : ℝ) * (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tau2 (sq_nonneg B_ρ)) (by positivity)
          _ = 64 * B_ρ ^ 2 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 6 := by push_cast; ring
      have hmain_u : |Main_u| ≤
          2 * B_ρ ^ 2 * (2 : ℝ) ^ 20 * (((s' - Y' : ℕ) : ℝ) / (M : ℝ)) * ε_plain * (Real.log (X : ℝ)) ^ 21 := by
        dsimp [Main_u]; rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hdens_u_nn]
        have hsum : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
            2 * B_ρ ^ 2 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21 := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          have hsum_a2_nn : 0 ≤ ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹ :=
            sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)
          have hper_r : ∀ r ∈ Icc 1 (T * T),
              |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                  invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
              (2 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
                ((tau r) ^ 4 * (r : ℝ)⁻¹) * (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by
            intro r hr
            obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
            by_cases hsfr : Squarefree r
            · have hlam := selbergLambda_abs_le_tau_sq T ρ' hB_ρ hρ'_bd hr1
              rw [abs_mul]
              have ha_bd : |∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                  ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
                    invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
                  (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                    ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹ := by
                rw [mul_sum]
                refine (abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum (g := fun a₀ =>
                    (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                      ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹)) fun a₀ ha₀ => ?_)
                obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
                have hra_nn : 0 ≤ (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                    ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by positivity
                by_cases hsfa : Squarefree a₀
                · let R := Nat.lcm r a₀
                  have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
                  have hR_le : R ≤ T * T * Z₀ := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
                  have hg := invCop_gammaUV_bound (M := M) (U := U') (V := V')
                    hl hU'X hV'X hr1 ha₀1 hsfr hsfa hε_plain
                    (Or.inl (hV'_plain R (mem_Icc.mpr ⟨hR1, hR_le⟩)))
                  have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                  have htauR2 : (tau R) ^ 2 ≤ (tau r) ^ 2 * (tau a₀) ^ 2 := by
                    have hdiv_sub : R.divisors ⊆ (r * a₀).divisors := fun x hx => by
                      rw [Nat.mem_divisors] at hx ⊢
                      exact ⟨dvd_trans hx.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 ha₀1).ne'⟩
                    have h1 : tau R ≤ tau r * tau a₀ :=
                      (show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                        (VaughanDivisors.submul r a₀)
                    exact (pow_le_pow_left₀ (tau_nonneg R) h1 2).trans_eq (mul_pow _ _ 2)
                  rw [div_eq_mul_inv] at hg; rw [abs_mul]
                  calc |(moebius a₀ : ℝ)| * _
                      ≤ 1 * (2 * ε_plain * Real.log (X : ℝ) *
                          ((tau r) ^ 2 * (tau a₀) ^ 2) * ((r : ℝ) * (a₀ : ℝ))⁻¹) :=
                        mul_le_mul hmu (hg.trans (mul_le_mul
                          (mul_le_mul_of_nonneg_left htauR2 (by positivity)) le_rfl
                          (by positivity) (by positivity)))
                          (abs_nonneg _) zero_le_one
                    _ = (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                          ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by rw [mul_inv]; ring
                · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, abs_zero]
                  exact hra_nn
              calc |selbergLambda T ρ' r| * _
                  ≤ (B_ρ ^ 2 * (tau r) ^ 2) *
                      ((2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                        ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) :=
                    mul_le_mul hlam ha_bd (abs_nonneg _) (by positivity)
                _ = _ := by ring
            · rw [selbergLambda_zero_of_not_squarefree T ρ' hρ'_sf hsfr, zero_mul, abs_zero]
              exact mul_nonneg
                (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (tau_nonneg r) 4) (by positivity)))
                hsum_a2_nn
          calc (∑ r ∈ Icc 1 (T * T), _)
              ≤ (2 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
                  (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r : ℝ)⁻¹) *
                  (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by
                refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
            _ ≤ (2 * B_ρ ^ 2 * ε_plain * Real.log (X : ℝ)) *
                  ((2 : ℝ) ^ 16 * (Real.log (X : ℝ)) ^ 16) *
                  ((2 : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr_inv4 (by positivity)) ha_inv2
                  hsum_a2_nn (by positivity)
            _ = 2 * B_ρ ^ 2 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21 := by ring
        exact (mul_le_mul hdens_u_le hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htri := abs_sub_le
        (-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 1 (U' * V'), gammaUV U' V' d₀ *
              ((((Ioc Y' u).filter
                (fun m' => Nat.ModEq M m' b ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℕ) : ℝ))
        Main_u 0
      rw [sub_zero, sub_zero] at htri
      dsimp [E₀]; linarith [htri, hrem_u, hmain_u]
    have hsplit_log :
        (∑ m' ∈ (Ioc Y' s').filter (fun m' => Nat.ModEq M m' b),
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' * muTypeI U' V' m' *
              (Real.log (g : ℝ) + Real.log (m' : ℝ))) =
        Real.log (g : ℝ) * (∑ m' ∈ Ioc Y' s', c_I m') +
          ∑ m' ∈ Ioc Y' s', c_I m' * Real.log (m' : ℝ) := by
      dsimp [c_I]; rw [sum_filter, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun m' _ => by split_ifs <;> ring
    rw [hsplit_log]
    have hlogg_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg1)
    have hlogg_le : Real.log (g : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hg1) (by exact_mod_cast hgX)
    have hb1 : |Real.log (g : ℝ) * ∑ m' ∈ Ioc Y' s', c_I m'| ≤ E₀ * Real.log (X : ℝ) := by
      rw [abs_mul, abs_of_nonneg hlogg_nn]
      exact (mul_le_mul hlogg_le (hpref s' (mem_Icc.mpr ⟨hYs, le_rfl⟩))
        (abs_nonneg _) hlog_pos.le).trans_eq (mul_comm _ _)
    have hb2 : |∑ m' ∈ Ioc Y' s', c_I m' * Real.log (m' : ℝ)| ≤ 2 * E₀ * Real.log (X : ℝ) :=
      abel_direct_log_Ioc hY'1 hYs hs'X c_I hE₀_nn hpref
    refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
    dsimp [E₀]; linarith

theorem abel_direct_log_Ioc_complex {X Y' s' : ℕ} {E : ℝ}
    (hY'1 : 1 ≤ Y') (hYs : Y' ≤ s') (hsX : s' ≤ X)
    (c : ℕ → ℂ) (hE : 0 ≤ E)
    (hpref : ∀ u ∈ Icc Y' s', ‖∑ m ∈ Ioc Y' u, c m‖ ≤ E) :
    ‖∑ m ∈ Ioc Y' s', ((Real.log (m : ℝ) : ℝ) : ℂ) * c m‖ ≤
      4 * E * Real.log (X : ℝ) := by
  have hre_pref : ∀ u ∈ Icc Y' s', |∑ m ∈ Ioc Y' u, (c m).re| ≤ E := fun u hu => by
    rw [← Complex.re_sum]
    exact ((Complex.abs_re_le_abs _).trans_eq (Complex.norm_eq_abs _).symm).trans (hpref u hu)
  have him_pref : ∀ u ∈ Icc Y' s', |∑ m ∈ Ioc Y' u, (c m).im| ≤ E := fun u hu => by
    rw [← Complex.im_sum]
    exact ((Complex.abs_im_le_abs _).trans_eq (Complex.norm_eq_abs _).symm).trans (hpref u hu)
  have hre_bd : |(∑ m ∈ Ioc Y' s', ((Real.log (m : ℝ) : ℝ) : ℂ) * c m).re| ≤
      2 * E * Real.log (X : ℝ) := by
    have h1 : (∑ m ∈ Ioc Y' s', ((Real.log (m : ℝ) : ℝ) : ℂ) * c m).re =
        ∑ m ∈ Ioc Y' s', (c m).re * Real.log (m : ℝ) := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rw [h1]
    exact abel_direct_log_Ioc hY'1 hYs hsX (fun m => (c m).re) hE hre_pref
  have him_bd : |(∑ m ∈ Ioc Y' s', ((Real.log (m : ℝ) : ℝ) : ℂ) * c m).im| ≤
      2 * E * Real.log (X : ℝ) := by
    have h1 : (∑ m ∈ Ioc Y' s', ((Real.log (m : ℝ) : ℝ) : ℂ) * c m).im =
        ∑ m ∈ Ioc Y' s', (c m).im * Real.log (m : ℝ) := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm]
    rw [h1]
    exact abel_direct_log_Ioc hY'1 hYs hsX (fun m => (c m).im) hE him_pref
  rw [Complex.norm_eq_abs]
  exact (Complex.abs_le_abs_re_add_abs_im _).trans ((add_le_add hre_bd him_bd).trans_eq (by ring))

theorem minor_dyadic_divisor_phase_bound
    {M D_max q Q t : ℕ} {a : ℤ} {α B_c : ℝ}
    (hM : 3 ≤ M) (hD1 : 1 ≤ D_max) (hDM : D_max ≤ M) (htM : t ≤ M)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQM : Q ≤ M) (hDQ : 4 * D_max ≤ Q)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q))
    (hBc : 0 ≤ B_c) (C_div : ℕ → ℝ)
    (hC_bd : ∀ d ∈ Icc 1 D_max, |C_div d| ≤ B_c * (tau d) ^ 5) :
    ‖∑ d ∈ Icc 1 D_max, ((C_div d : ℝ) : ℂ) *
      ∑ k ∈ Icc 1 (t / d), phase (((k * d : ℕ) : ℝ) * α)‖ ≤
      B_c * (Nat.log 2 D_max + 1 : ℝ) *
        Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
          (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))) := by
  have _ := hD1
  have hQ1 : 1 ≤ Q := hq.trans hqQ
  have hqM : q ≤ M := hqQ.trans hQM
  have hHM1 : 1 ≤ H M := by unfold H; linarith [Real.log_natCast_nonneg M]
  have hHq_le : 1 + Real.log q ≤ H M := hmono hqM
  have hsum_le : ‖∑ d ∈ Icc 1 D_max, ((C_div d : ℝ) : ℂ) *
      ∑ k ∈ Icc 1 (t / d), phase (((k * d : ℕ) : ℝ) * α)‖ ≤
      B_c * ∑ d ∈ Icc 1 D_max, (tau d) ^ 5 * geomBound ((M : ℝ) / d) ((d : ℝ) * α) := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hph_eq : (∑ k ∈ Icc 1 (t / d), phase (((k * d : ℕ) : ℝ) * α)) =
        ∑ k ∈ Icc 1 (t / d), phase ((k : ℝ) * ((d : ℝ) * α)) :=
      sum_congr rfl fun k _ => by push_cast; rw [mul_assoc]
    rw [hph_eq]
    have hlen : (((t / d + 1 - 1 : ℕ) : ℝ)) ≤ (M : ℝ) / d := by
      rw [Nat.add_sub_cancel]
      exact (by exact_mod_cast Nat.div_le_div_right htM : ((t / d : ℕ) : ℝ) ≤ ((M / d : ℕ) : ℝ)).trans
        Nat.cast_div_le
    exact (mul_le_mul (hC_bd d hd) (geom_phase_Icc_bound hlen ((d : ℝ) * α))
      (norm_nonneg _) (mul_nonneg hBc (pow_nonneg (tau_nonneg d) 5))).trans_eq (mul_assoc _ _ _)
  refine hsum_le.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hBc
  have hmaps_dyad : ∀ d ∈ Icc 1 D_max, Nat.log 2 d ∈ range (Nat.log 2 D_max + 1) := fun d hd =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hd).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_dyad]
  let B_val : ℝ := Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
    (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ)))
  have hB_nn : 0 ≤ B_val := Real.sqrt_nonneg _
  refine (sum_le_card_nsmul _ _ B_val ?_).trans ?_
  · intro j _
    let S_j := (Icc 1 D_max).filter (fun d => Nat.log 2 d = j)
    by_cases hem : S_j = ∅
    · change (∑ d ∈ S_j, _) ≤ B_val
      rw [hem, sum_empty]; exact hB_nn
    · obtain ⟨d_wit, hd_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      obtain ⟨hdwI, hdw_log⟩ := mem_filter.mp hd_wit
      obtain ⟨hdw1, hdwD⟩ := mem_Icc.mp hdwI
      let D₀ : ℕ := 2 ^ j
      have hD₀_pos : 0 < D₀ := pow_pos zero_lt_two j
      have hD₀_Rpos : (0 : ℝ) < D₀ := by exact_mod_cast hD₀_pos
      have hD₀_le_D : D₀ ≤ D_max := by
        have h1 : 2 ^ (Nat.log 2 d_wit) ≤ d_wit := Nat.pow_log_le_self 2 (by omega)
        rw [hdw_log] at h1; exact h1.trans hdwD
      have hD₀_le_M : D₀ ≤ M := hD₀_le_D.trans hDM
      let L₀ : ℝ := (M : ℝ) / D₀
      have hL₀_nn : 0 ≤ L₀ := by unfold L₀; positivity
      have hSj_props : ∀ d ∈ S_j, D₀ ≤ d ∧ d ≤ 2 * D₀ := by
        intro d hd
        obtain ⟨hdI, hd_log⟩ := mem_filter.mp hd
        have hd1 := (mem_Icc.mp hdI).1
        have hlo : 2 ^ (Nat.log 2 d) ≤ d := Nat.pow_log_le_self 2 (by omega)
        have hhi : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
        rw [hd_log] at hlo
        have hhi' : d < 2 * D₀ := by simpa only [D₀, hd_log, Nat.succ_eq_add_one, pow_succ'] using hhi
        exact ⟨hlo, hhi'.le⟩
      have hSj_sub : S_j ⊆ Icc 1 (2 * D₀) := fun d hd =>
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (hSj_props d hd).2⟩
      have hmono_L : (∑ d ∈ S_j, (tau d) ^ 5 * geomBound ((M : ℝ) / d) ((d : ℝ) * α)) ≤
          ∑ d ∈ S_j, (tau d) ^ 5 * geomBound L₀ ((d : ℝ) * α) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
          (Paper7FullDavenport.geomBound_mono_left ?_ _) (pow_nonneg (tau_nonneg d) 5)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hD₀_Rpos
          (by exact_mod_cast (hSj_props d hd).1)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_j (fun d => (tau d) ^ 5)
        (fun d => geomBound L₀ ((d : ℝ) * α))
      have htau_sq : (∑ d ∈ S_j, ((tau d) ^ 5) ^ 2) ≤
          (2 * (D₀ : ℝ)) * ((2 : ℝ) ^ 1024 * (H M) ^ 1024) := by
        have heq10 : (∑ d ∈ S_j, ((tau d) ^ 5) ^ 2) = ∑ d ∈ S_j, (tau d) ^ 10 :=
          sum_congr rfl fun _ _ => by ring
        rw [heq10]
        have h1 : (∑ d ∈ S_j, (tau d) ^ 10) ≤ ∑ d ∈ Icc 1 (2 * D₀), (tau d) ^ 10 :=
          sum_le_sum_of_subset_of_nonneg hSj_sub fun _ _ _ => pow_nonneg (tau_nonneg _) 10
        have h2 := tau_pow_sum 10 (2 * D₀)
        rw [show 2 ^ 10 = 1024 by norm_num] at h2
        have hH2D : H (2 * D₀) ≤ 2 * H M := by
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc H (2 * D₀) ≤ H (2 * M) := hmono (Nat.mul_le_mul_left 2 hD₀_le_M)
            _ = 1 + Real.log ((2 * M : ℕ) : ℝ) := rfl
            _ = 1 + (Real.log 2 + Real.log (M : ℝ)) := by
                rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero (by exact_mod_cast (show M ≠ 0 by omega))]
            _ ≤ 2 * H M := by unfold H; linarith [Real.log_natCast_nonneg M]
        have hH_pow : (H (2 * D₀)) ^ 1024 ≤ (2 : ℝ) ^ 1024 * (H M) ^ 1024 :=
          (pow_le_pow_left₀ (hpos _) hH2D 1024).trans_eq (mul_pow 2 (H M) 1024)
        refine h1.trans (h2.trans ?_)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hH_pow (by positivity)
      have h2D_Q : 2 * (2 * D₀) ≤ Q := by omega
      have hv_sq : (∑ d ∈ S_j, (geomBound L₀ ((d : ℝ) * α)) ^ 2) ≤
          (2 * (D₀ : ℝ)) * L₀ ^ 2 / q + 2 * L₀ * (2 * (D₀ : ℝ) + q) * H M := by
        have h1 : (∑ d ∈ S_j, (geomBound L₀ ((d : ℝ) * α)) ^ 2) ≤
            ∑ d ∈ Icc 1 (2 * D₀), (geomBound L₀ ((d : ℝ) * α)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hSj_sub fun _ _ _ => sq_nonneg _
        refine h1.trans ((vinogradov_sq hq hQ1 h2D_Q hL₀_nn hcop happrox).trans ?_)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hHq_le (by positivity))
      have hprod_le : (∑ d ∈ S_j, (tau d) ^ 5 * geomBound L₀ ((d : ℝ) * α)) ^ 2 ≤ B_val ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        refine hcs.trans ((mul_le_mul htau_sq hv_sq (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)).trans ?_)
        have halg : ((2 * (D₀ : ℝ)) * ((2 : ℝ) ^ 1024 * (H M) ^ 1024)) *
            ((2 * (D₀ : ℝ)) * L₀ ^ 2 / q + 2 * L₀ * (2 * (D₀ : ℝ) + q) * H M) =
            (2 : ℝ) ^ 1025 * (H M) ^ 1024 * (2 * (M : ℝ) ^ 2 / q +
              H M * (4 * (D₀ : ℝ) * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ))) := by
          have hqR_ne : (q : ℝ) ≠ 0 := by positivity
          unfold L₀
          field_simp [hD₀_Rpos.ne', hqR_ne]
          ring
        rw [halg]
        have hD_DR : (D₀ : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hD₀_le_D
        have h1 : 2 * (M : ℝ) ^ 2 / q + H M * (4 * (D₀ : ℝ) * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ)) ≤
            H M * (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ)) := by
          have hM2_nn : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg (M : ℝ)
          have h4M2 : 2 * (M : ℝ) ^ 2 / q ≤ H M * (4 * (M : ℝ) ^ 2 / q) :=
            (show 2 * (M : ℝ) ^ 2 / q ≤ 4 * (M : ℝ) ^ 2 / q by
              apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hM2_nn]).trans
              (le_mul_of_one_le_left (by positivity) hHM1)
          have hDU : 4 * (D₀ : ℝ) * (M : ℝ) ≤ 8 * (D_max : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hD_DR, hD₀_Rpos]) (Nat.cast_nonneg M)
          have hqM_nn : 0 ≤ (q : ℝ) * (M : ℝ) := by positivity
          have hHM_nn : 0 ≤ H M := hpos M
          have hDU_H := mul_le_mul_of_nonneg_left hDU hHM_nn
          have hqM_H : H M * (2 * (q : ℝ) * (M : ℝ)) ≤ H M * (4 * (q : ℝ) * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hqM_nn]) hHM_nn
          linarith only [h4M2, hDU_H, hqM_H]
        have hpow_2 : (2 : ℝ) ^ 1025 ≤ (2 : ℝ) ^ 1028 := by norm_num
        calc (2 : ℝ) ^ 1025 * (H M) ^ 1024 *
              (2 * (M : ℝ) ^ 2 / q + H M * (4 * (D₀ : ℝ) * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ)))
            ≤ (2 : ℝ) ^ 1028 * (H M) ^ 1024 *
              (H M * (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right hpow_2 (pow_nonneg (hpos M) 1024)) h1
                (by positivity) (by positivity)
          _ = _ := by ring
      have hnn_sum : 0 ≤ ∑ d ∈ S_j, (tau d) ^ 5 * geomBound L₀ ((d : ℝ) * α) :=
        sum_nonneg fun d _ => mul_nonneg (pow_nonneg (tau_nonneg d) 5) (geomBound_nonneg hL₀_nn _)
      refine hmono_L.trans ?_
      rw [← Real.sqrt_sq hnn_sum, ← Real.sqrt_sq hB_nn]
      exact Real.sqrt_le_sqrt hprod_le
  · rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem minor_typeII_vonMangoldt_Icc_bound
    {M U₀ q Q t : ℕ} {a : ℤ} {α : ℝ}
    (_hM : 3 ≤ M) (hU : 1 ≤ U₀) (htM : t ≤ M)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQM : Q ≤ M) (hWU_Q : 4 * (M / U₀ + 1) ≤ Q)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    ‖∑ n ∈ Icc 1 t, (((longMu U₀ * longLambda U₀) n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
      Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) *
        Real.sqrt (32 * (M : ℝ) * (H M) ^ 4 *
          (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
            8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) := by
  have hQ1 : 1 ≤ Q := hq.trans hqQ
  have hqM : q ≤ M := hqQ.trans hQM
  have hHM1 : 1 ≤ H M := by unfold H; linarith [Real.log_natCast_nonneg M]
  have hHq_le : 1 + Real.log q ≤ H M := hmono hqM
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
  have hbilin : (∑ n ∈ Icc 1 t, (((longMu U₀ * longLambda U₀) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
      ∑ m ∈ Icc (U₀ + 1) (M / U₀), ((vonMangoldt m : ℝ) : ℂ) *
        ∑ w ∈ Icc (U₀ + 1) (t / m), ((longMu U₀ w : ℝ) : ℂ) *
          phase (((m * w : ℕ) : ℝ) * α) := by
    rw [_root_.mul_comm (longMu U₀) (longLambda U₀)]
    let P_left := (Icc 1 t).sigma (fun n =>
      n.divisorsAntidiagonal.filter (fun p => U₀ < p.1 ∧ U₀ < p.2))
    let P_right := (Icc (U₀ + 1) (M / U₀)).sigma (fun m => Icc (U₀ + 1) (t / m))
    have hL_eq : (∑ n ∈ Icc 1 t, (((longLambda U₀ * longMu U₀) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
        ∑ z ∈ P_left, ((vonMangoldt z.2.1 : ℝ) : ℂ) * ((longMu U₀ z.2.2 : ℝ) : ℂ) *
          phase ((z.1 : ℝ) * α) := by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      refine (sum_subset (filter_subset (fun p : ℕ × ℕ => U₀ < p.1 ∧ U₀ < p.2) n.divisorsAntidiagonal) ?_).symm.trans ?_
      · intro p hp hnot; rw [mem_filter] at hnot
        have hmul_p := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp2_pos : 1 ≤ p.2 := by by_contra h0; simp [show p.2 = 0 by omega] at hmul_p; omega
        by_cases hmU : U₀ < p.1
        · have hw_le : p.2 ≤ U₀ := not_lt.mp fun hwU => hnot ⟨hp, hmU, hwU⟩
          rw [VaughanIdentity.long_support hw_le]; simp
        · unfold longLambda; rw [VaughanIdentity.high_apply, if_neg hmU]; simp
      · refine sum_congr rfl fun p hp => ?_; dsimp only
        obtain ⟨_, hmU, _⟩ := mem_filter.mp hp
        unfold longLambda; rw [VaughanIdentity.high_apply, if_pos hmU]
        push_cast; ring
    have hR_eq : (∑ m ∈ Icc (U₀ + 1) (M / U₀), ((vonMangoldt m : ℝ) : ℂ) *
        ∑ w ∈ Icc (U₀ + 1) (t / m), ((longMu U₀ w : ℝ) : ℂ) * phase (((m * w : ℕ) : ℝ) * α)) =
        ∑ y ∈ P_right, ((vonMangoldt y.1 : ℝ) : ℂ) * ((longMu U₀ y.2 : ℝ) : ℂ) *
          phase (((y.1 * y.2 : ℕ) : ℝ) * α) := by
      simp_rw [mul_sum, ← mul_assoc]
      exact (Finset.sum_sigma (Icc (U₀ + 1) (M / U₀)) (fun m => Icc (U₀ + 1) (t / m))
        (fun y => ((vonMangoldt y.1 : ℝ) : ℂ) * ((longMu U₀ y.2 : ℝ) : ℂ) *
          phase (((y.1 * y.2 : ℕ) : ℝ) * α))).symm
    rw [hL_eq, hR_eq]
    refine sum_bij' (fun z _ => ⟨z.2.1, z.2.2⟩) (fun y _ => ⟨y.1 * y.2, (y.1, y.2)⟩) ?_ ?_ ?_ ?_ ?_
    · intro z hz; dsimp only
      obtain ⟨hzI, hzp⟩ := mem_sigma.mp hz
      obtain ⟨_, hnt⟩ := mem_Icc.mp hzI
      obtain ⟨hanti, hmU, hwU⟩ := mem_filter.mp hzp
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hanti).1
      have hm_le : z.2.1 ≤ M / U₀ :=
        (Nat.le_div_iff_mul_le hU).mpr ((Nat.mul_le_mul_left z.2.1 hwU.le).trans (hmul.symm ▸ (hnt.trans htM)))
      have hw_le : z.2.2 ≤ t / z.2.1 :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; exact hnt)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmU, hm_le⟩, mem_Icc.mpr ⟨hwU, hw_le⟩⟩
    · intro y hy; dsimp only
      obtain ⟨hmI, hwI⟩ := mem_sigma.mp hy
      obtain ⟨hm1, _⟩ := mem_Icc.mp hmI
      obtain ⟨hw1, hwt⟩ := mem_Icc.mp hwI
      have hmw_le : y.1 * y.2 ≤ t := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hwt
      have hmw_pos : 1 ≤ y.1 * y.2 := Nat.mul_pos (by omega) (by omega)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmw_pos, hmw_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hmw_pos⟩, hm1, hw1⟩⟩
    · intro z hz
      have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
      rcases z with ⟨n, ⟨m, w⟩⟩; dsimp only at hmul ⊢; subst hmul; rfl
    · intro y _; rcases y with ⟨m, w⟩; rfl
    · intro z hz
      have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
      dsimp only; rw [hmul]
  rw [hbilin]
  have hmaps_m : ∀ m ∈ Icc (U₀ + 1) (M / U₀), Nat.log 2 m ∈ range (Nat.log 2 M + 1) := fun m hm =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_Icc.mp hm).2.trans (Nat.div_le_self M U₀))))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
  let B_II : ℝ := Real.log (M : ℝ) * Real.sqrt (32 * (M : ℝ) * (H M) ^ 4 *
    (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q + 8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ)))
  have hBII_nn : 0 ≤ B_II := mul_nonneg hlogM_nn (Real.sqrt_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B_II ?_).trans ?_)
  · intro j _
    let I_j := (Icc (U₀ + 1) (M / U₀)).filter (fun m => Nat.log 2 m = j)
    by_cases hem : I_j = ∅
    · change ‖∑ m ∈ I_j, _‖ ≤ B_II; rw [hem, sum_empty, norm_zero]; exact hBII_nn
    · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      obtain ⟨hm₀I, hm₀_log⟩ := mem_filter.mp hm₀
      obtain ⟨hm₀_lo, hm₀_hi⟩ := mem_Icc.mp hm₀I
      let D_j : ℕ := 2 ^ j
      have hDj_pos : 0 < D_j := pow_pos zero_lt_two j
      have hDj_le_MU : D_j ≤ M / U₀ := by
        have h1 : 2 ^ (Nat.log 2 m₀) ≤ m₀ := Nat.pow_log_le_self 2 (by omega)
        rw [hm₀_log] at h1; exact h1.trans hm₀_hi
      have hU_lt_2Dj : U₀ < 2 * D_j := by
        have h1 : m₀ < 2 ^ (Nat.log 2 m₀ + 1) := Nat.lt_pow_succ_log_self (by decide) m₀
        have h1' : m₀ < 2 * D_j := by simpa only [D_j, hm₀_log, Nat.succ_eq_add_one, pow_succ'] using h1
        omega
      let W_max : ℕ := M / D_j
      have hW_le_2MU : W_max ≤ 2 * (M / U₀ + 1) := by
        have h1 : M / D_j = (2 * M) / (2 * D_j) := (Nat.mul_div_mul_left M D_j zero_lt_two).symm
        have h2 : (2 * M) / (2 * D_j) ≤ (2 * M) / U₀ := Nat.div_le_div_left hU_lt_2Dj.le hU
        have h3 : (2 * M) / U₀ ≤ 2 * (M / U₀ + 1) := by
          have hd := Nat.div_add_mod M U₀; have hm := Nat.mod_lt M hU
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hU).mpr (by nlinarith only [hd, hm, hU]))
        omega
      let A_j : ℕ := max (U₀ + 1) D_j
      let B_j : ℕ := min (M / U₀) (2 * D_j - 1)
      have hIj_eq : I_j = Icc A_j B_j := by
        ext m; simp only [I_j, A_j, B_j, mem_filter, mem_Icc, max_le_iff, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hlog⟩
          have hlo : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
          have hhi : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
          rw [hlog] at hlo
          have hhi' : m < 2 * D_j := by simpa only [D_j, hlog, Nat.succ_eq_add_one, pow_succ'] using hhi
          exact ⟨⟨h1, hlo⟩, ⟨h2, by omega⟩⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          exact ⟨⟨h1, h3⟩, (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨h2, by rw [pow_succ']; omega⟩⟩
      have hIj_card : (I_j.card : ℝ) ≤ 2 * (D_j : ℝ) := by
        have hsub : I_j ⊆ Icc 1 (2 * D_j) := by
          rw [hIj_eq]; intro m hm
          obtain ⟨h1, h2⟩ := mem_Icc.mp hm
          have : U₀ + 1 ≤ A_j := le_max_left _ _; have : B_j ≤ 2 * D_j - 1 := min_le_right _ _
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        exact_mod_cast (card_le_card hsub).trans (by simp [Nat.card_Icc])
      let G_m : ℕ → ℂ := fun m =>
        ∑ w ∈ Icc (U₀ + 1) (t / m), ((longMu U₀ w : ℝ) : ℂ) * phase (((m * w : ℕ) : ℝ) * α)
      have htri_cs : ‖∑ m ∈ I_j, ((vonMangoldt m : ℝ) : ℂ) * G_m m‖ ^ 2 ≤
          (Real.log (M : ℝ)) ^ 2 * ((2 * (D_j : ℝ)) * ∑ m ∈ I_j, ‖G_m m‖ ^ 2) := by
        have h1 : ‖∑ m ∈ I_j, ((vonMangoldt m : ℝ) : ℂ) * G_m m‖ ≤
            Real.log (M : ℝ) * ∑ m ∈ I_j, 1 * ‖G_m m‖ := by
          rw [mul_sum]
          refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
          rw [norm_mul, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          have hmI := (mem_filter.mp hm).1
          have hm1 : 1 ≤ m := by have := (mem_Icc.mp hmI).1; omega
          have hmM : m ≤ M := (mem_Icc.mp hmI).2.trans (Nat.div_le_self M U₀)
          exact mul_le_mul_of_nonneg_right
            (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmM)))
            (norm_nonneg _)
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_j (fun _ => (1 : ℝ)) (fun m => ‖G_m m‖)
        have hones : (∑ _m ∈ I_j, (1 : ℝ) ^ 2) = (I_j.card : ℝ) := by simp
        rw [hones] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hIj_card (sum_nonneg fun _ _ => sq_nonneg _))
      let S_W := Icc (U₀ + 1) W_max
      have hGm_eq : ∀ m ∈ I_j, G_m m =
          ∑ w ∈ S_W, if m ≤ t / w then ((longMu U₀ w : ℝ) : ℂ) * phase (((m * w : ℕ) : ℝ) * α) else 0 := by
        intro m hm; rw [hIj_eq] at hm
        have hDj_m : D_j ≤ m := (le_max_right _ _).trans (mem_Icc.mp hm).1
        have hm_pos : 0 < m := lt_of_lt_of_le hDj_pos hDj_m
        unfold G_m; rw [← sum_filter]; congr 1; ext w
        simp only [S_W, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          have hw_pos : 0 < w := by omega
          have hmw : m * w ≤ t := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm_pos).mp h2
          exact ⟨⟨h1, h2.trans ((Nat.div_le_div_right htM).trans (Nat.div_le_div_left hDj_m hDj_pos))⟩,
            (Nat.le_div_iff_mul_le hw_pos).mpr hmw⟩
        · rintro ⟨⟨h1, _⟩, hmw_div⟩
          have hw_pos : 0 < w := by omega
          have hmw : w * m ≤ t := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hw_pos).mp hmw_div
          exact ⟨h1, (Nat.le_div_iff_mul_le hm_pos).mpr hmw⟩
      have hexpand_sq : (∑ m ∈ I_j, ‖G_m m‖ ^ 2) ≤
          ∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, |longMu U₀ w₁| * |longMu U₀ w₂| *
            geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α) := by
        have hre_id : (∑ m ∈ I_j, ‖G_m m‖ ^ 2) =
            (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, ((longMu U₀ w₁ : ℝ) : ℂ) * ((longMu U₀ w₂ : ℝ) : ℂ) *
              ∑ m ∈ Icc A_j (min B_j (min (t / w₁) (t / w₂))),
                phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α))).re := by
          have hpt_m : ∀ m ∈ I_j, (‖G_m m‖ ^ 2 : ℝ) =
              (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W,
                (if m ≤ t / w₁ ∧ m ≤ t / w₂ then
                  ((longMu U₀ w₁ : ℝ) : ℂ) * ((longMu U₀ w₂ : ℝ) : ℂ) *
                    phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α))
                else 0)).re := by
            intro m hm
            have h2 : (‖G_m m‖ ^ 2 : ℝ) = (G_m m * conj (G_m m)).re := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [h2, hGm_eq m hm, map_sum, sum_mul]; congr 1
            refine sum_congr rfl fun w₁ _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun w₂ _ => ?_
            by_cases hc1 : m ≤ t / w₁ <;> by_cases hc2 : m ≤ t / w₂
            · simp only [hc1, hc2, and_self, if_true, map_mul, Complex.conj_ofReal, ReflectionWave.neg]
              have hph : phase (((m * w₁ : ℕ) : ℝ) * α) * phase (-(((m * w₂ : ℕ) : ℝ) * α)) =
                  phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α)) := by
                rw [ReflectionWave.add]; push_cast; ring_nf
              calc (((longMu U₀ w₁ : ℝ) : ℂ) * phase (((m * w₁ : ℕ) : ℝ) * α)) *
                    (((longMu U₀ w₂ : ℝ) : ℂ) * phase (-(((m * w₂ : ℕ) : ℝ) * α)))
                  = ((longMu U₀ w₁ : ℝ) : ℂ) * ((longMu U₀ w₂ : ℝ) : ℂ) *
                      (phase (((m * w₁ : ℕ) : ℝ) * α) * phase (-(((m * w₂ : ℕ) : ℝ) * α))) := by ring
                _ = _ := by rw [hph]
            · simp [hc1, hc2]
            · simp [hc1]
            · simp [hc1]
          rw [sum_congr rfl hpt_m, ← Complex.re_sum]; congr 1
          rw [sum_comm]; refine sum_congr rfl fun w₁ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun w₂ _ => ?_
          rw [mul_sum, ← sum_filter]; congr 1; rw [hIj_eq]; ext m
          simp only [mem_filter, mem_Icc, le_min_iff, and_assoc]
        rw [hre_id]
        refine (Complex.re_le_abs _).trans ?_
        rw [← Complex.norm_eq_abs]
        refine (norm_sum_le _ _).trans (sum_le_sum fun w₁ _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun w₂ _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlen_m : (((min B_j (min (t / w₁) (t / w₂)) + 1 - A_j : ℕ) : ℝ)) ≤ 2 * (D_j : ℝ) := by
          have hB_le : min B_j (min (t / w₁) (t / w₂)) ≤ 2 * D_j - 1 :=
            (min_le_left _ _).trans (min_le_right _ _)
          have hA_ge : 1 ≤ A_j := (show 1 ≤ U₀ + 1 by omega).trans (le_max_left _ _)
          exact_mod_cast (show min B_j (min (t / w₁) (t / w₂)) + 1 - A_j ≤ 2 * D_j by omega)
        exact geom_phase_Icc_bound hlen_m (((w₁ : ℝ) - (w₂ : ℝ)) * α)
      have hW_le_M : W_max ≤ M := Nat.div_le_self M D_j
      have hSW_sq : (∑ w ∈ S_W, |longMu U₀ w| ^ 2) ≤ (W_max : ℝ) * (H M) ^ 3 := by
        have hsub : S_W ⊆ Icc 1 W_max := Icc_subset_Icc_left (by omega)
        have h1 : (∑ w ∈ S_W, |longMu U₀ w| ^ 2) ≤ ∑ w ∈ Icc 1 W_max, (tau w) ^ 2 := by
          refine (sum_le_sum fun w _ =>
            pow_le_pow_left₀ (abs_nonneg _) (VaughanDivisors.long_le U₀ w) 2).trans ?_
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        exact h1.trans ((VaughanDivisors.square W_max).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) (hmono hW_le_M) 3) (Nat.cast_nonneg W_max)))
      have hdouble_w : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, |longMu U₀ w₁| * |longMu U₀ w₂| *
          geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) ≤
          ((W_max : ℝ) * (H M) ^ 3) *
            (2 * (D_j : ℝ) + 2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) := by
        have hsplit3 : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, |longMu U₀ w₁| * |longMu U₀ w₂| *
            geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
            (∑ w ∈ S_W, |longMu U₀ w| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) +
            2 * ∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
              |longMu U₀ w₁| * |longMu U₀ w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α) := by
          have hpair_eq : ∀ w₁ ∈ S_W,
              (∑ w₂ ∈ S_W, |longMu U₀ w₁| * |longMu U₀ w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
              (|longMu U₀ w₁| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) +
              (∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
                |longMu U₀ w₁| * |longMu U₀ w₂| *
                  geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) +
              (∑ w₂ ∈ S_W.filter (fun w₂ => w₁ < w₂),
                |longMu U₀ w₁| * |longMu U₀ w₂| *
                  geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) := by
            intro w₁ hw₁; simp only [sum_filter, ← sum_add_distrib]
            have heq_diag : |longMu U₀ w₁| ^ 2 * geomBound (2 * (D_j : ℝ)) 0 =
                ∑ w₂ ∈ S_W, if w₂ = w₁ then |longMu U₀ w₁| * |longMu U₀ w₂| *
                  geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α) else 0 := by
              rw [sum_ite_eq', if_pos hw₁, sub_self, zero_mul, sq]
            rw [heq_diag, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun w₂ _ => ?_
            rcases lt_trichotomy w₂ w₁ with hlt | rfl | hgt
            · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
            · simp
            · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
          rw [sum_congr rfl hpair_eq, sum_add_distrib, sum_add_distrib]
          have hsym : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₁ < w₂),
              |longMu U₀ w₁| * |longMu U₀ w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
              ∑ w₂ ∈ S_W, ∑ w₁ ∈ S_W.filter (fun w₁ => w₁ < w₂),
                |longMu U₀ w₂| * |longMu U₀ w₁| *
                  geomBound (2 * (D_j : ℝ)) (((w₂ : ℝ) - (w₁ : ℝ)) * α) := by
            simp_rw [sum_filter]; rw [sum_comm]
            refine sum_congr rfl fun w₂ _ => sum_congr rfl fun w₁ _ => ?_
            split_ifs with hlt
            · rw [show ((w₁ : ℝ) - (w₂ : ℝ)) * α = -(((w₂ : ℝ) - (w₁ : ℝ)) * α) by ring,
                Paper7FullDavenport.geomBound_neg]; ring
            · rfl
          rw [hsym]; ring
        rw [hsplit3]
        have hdiag_le : (∑ w ∈ S_W, |longMu U₀ w| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) ≤
            ((W_max : ℝ) * (H M) ^ 3) * (2 * (D_j : ℝ)) := by
          refine ((sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (geomBound_le_left 0) (sq_nonneg _)).trans_eq
            (sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right hSW_sq (by positivity))
        have hoff_le : 2 * (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
            |longMu U₀ w₁| * |longMu U₀ w₂| *
              geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) ≤
            ((W_max : ℝ) * (H M) ^ 3) *
              (2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) := by
          let T_pairs := S_W.sigma (fun w₁ => S_W.filter (fun w₂ => w₂ < w₁))
          have hmaps_d : ∀ p ∈ T_pairs, p.1 - p.2 ∈ Icc 1 W_max := fun p hp => by
            obtain ⟨hw₁, hw₂f⟩ := mem_sigma.mp hp
            have := (mem_filter.mp hw₂f).2; have := (mem_Icc.mp hw₁).2
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have hsig_eq : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
              |longMu U₀ w₁| * |longMu U₀ w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
              ∑ p ∈ T_pairs, |longMu U₀ p.1| * |longMu U₀ p.2| *
                geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α) :=
            (Finset.sum_sigma S_W (fun w₁ => S_W.filter (fun w₂ => w₂ < w₁))
              (fun p => |longMu U₀ p.1| * |longMu U₀ p.2| *
                geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α))).symm
          rw [hsig_eq, ← Finset.sum_fiberwise_of_maps_to hmaps_d, mul_sum, mul_sum, mul_sum]
          refine sum_le_sum fun d _ => ?_
          have hd_nn : 0 ≤ geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) := geomBound_nonneg (by positivity) _
          have hconst_d : ∀ p ∈ T_pairs.filter (fun p => p.1 - p.2 = d),
              |longMu U₀ p.1| * |longMu U₀ p.2| *
                geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α) =
              (|longMu U₀ p.1| * |longMu U₀ p.2|) * geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) := by
            intro p hp
            obtain ⟨hpT, hpd⟩ := mem_filter.mp hp
            have hlt := (mem_filter.mp (mem_sigma.mp hpT).2).2
            rw [← hpd, ← Nat.cast_sub hlt.le]
          rw [sum_congr rfl hconst_d, ← sum_mul, ← mul_assoc, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hd_nn
          rw [mul_sum]
          have h2ab : ∀ p ∈ T_pairs.filter (fun p => p.1 - p.2 = d),
              2 * (|longMu U₀ p.1| * |longMu U₀ p.2|) ≤ |longMu U₀ p.1| ^ 2 + |longMu U₀ p.2| ^ 2 :=
            fun p _ => by nlinarith only [sq_nonneg (|longMu U₀ p.1| - |longMu U₀ p.2|)]
          refine (sum_le_sum h2ab).trans ?_
          rw [sum_add_distrib]
          let F_d := T_pairs.filter (fun p => p.1 - p.2 = d)
          have hinj_fst : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1) F_d := by
            intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
            obtain ⟨hp₁T, hd₁⟩ := mem_filter.mp hp₁; obtain ⟨hp₂T, hd₂⟩ := mem_filter.mp hp₂
            have := (mem_filter.mp (mem_sigma.mp hp₁T).2).2; have := (mem_filter.mp (mem_sigma.mp hp₂T).2).2
            have heq2 : p₁.2 = p₂.2 := by omega
            rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp only at heq heq2; subst heq heq2; rfl
          have hinj_snd : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.2) F_d := by
            intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
            obtain ⟨hp₁T, hd₁⟩ := mem_filter.mp hp₁; obtain ⟨hp₂T, hd₂⟩ := mem_filter.mp hp₂
            have := (mem_filter.mp (mem_sigma.mp hp₁T).2).2; have := (mem_filter.mp (mem_sigma.mp hp₂T).2).2
            have heq1 : p₁.1 = p₂.1 := by omega
            rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp only at heq heq1; subst heq heq1; rfl
          have hs1 : (∑ p ∈ F_d, |longMu U₀ p.1| ^ 2) ≤ (W_max : ℝ) * (H M) ^ 3 := by
            rw [← sum_image (f := fun w => |longMu U₀ w| ^ 2) hinj_fst]
            exact (sum_le_sum_of_subset_of_nonneg
              (fun w hw => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hw; exact (mem_sigma.mp (mem_filter.mp hp).1).1)
              (fun _ _ _ => sq_nonneg _)).trans hSW_sq
          have hs2 : (∑ p ∈ F_d, |longMu U₀ p.2| ^ 2) ≤ (W_max : ℝ) * (H M) ^ 3 := by
            rw [← sum_image (f := fun w => |longMu U₀ w| ^ 2) hinj_snd]
            exact (sum_le_sum_of_subset_of_nonneg
              (fun w hw => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hw; exact (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).2).1)
              (fun _ _ _ => sq_nonneg _)).trans hSW_sq
          change (∑ p ∈ F_d, _) + (∑ p ∈ F_d, _) ≤ _
          linarith
        linarith
      have h2W_Q : 2 * W_max ≤ Q := by omega
      have hv_lin := vinogradov_linear hq hQ1 h2W_Q (by positivity : 0 ≤ 2 * (D_j : ℝ)) hcop happrox
      have hDW_le : (D_j : ℝ) * (W_max : ℝ) ≤ (M : ℝ) := by
        unfold W_max; rw [mul_comm]; exact_mod_cast Nat.div_mul_le_self M D_j
      have hsq_final : ‖∑ m ∈ I_j, ((vonMangoldt m : ℝ) : ℂ) * G_m m‖ ^ 2 ≤ B_II ^ 2 := by
        dsimp [B_II]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        refine htri_cs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        refine (mul_le_mul_of_nonneg_left (hexpand_sq.trans hdouble_w) (by positivity)).trans ?_
        have hv2 : 2 * (∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) ≤
            H M * (4 * (W_max : ℝ) * (D_j : ℝ) / q + 4 * (W_max : ℝ) + 4 * (q : ℝ)) := by
          have h1 : 2 * (∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) ≤
              4 * (W_max : ℝ) * (D_j : ℝ) / q + 4 * ((W_max : ℝ) + q) * (1 + Real.log q) :=
            (mul_le_mul_of_nonneg_left hv_lin zero_le_two).trans_eq (by ring)
          have hA : 4 * (W_max : ℝ) * (D_j : ℝ) / q ≤ H M * (4 * (W_max : ℝ) * (D_j : ℝ) / q) :=
            le_mul_of_one_le_left (by positivity) hHM1
          have hB : 4 * ((W_max : ℝ) + q) * (1 + Real.log q) ≤ 4 * ((W_max : ℝ) + q) * H M :=
            mul_le_mul_of_nonneg_left hHq_le (by positivity)
          linarith only [h1, hA, hB]
        have hWD_M : 4 * (W_max : ℝ) * (D_j : ℝ) / q ≤ 4 * (M : ℝ) / q :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hW_R : (W_max : ℝ) ≤ 2 * ((M / U₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hW_le_2MU
        have hDj_R : (D_j : ℝ) ≤ ((M / U₀ : ℕ) : ℝ) := by exact_mod_cast hDj_le_MU
        have hinner_le : 2 * (D_j : ℝ) +
            2 * (∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) ≤
            H M * (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
              8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) := by
          have hD_HM : 2 * (D_j : ℝ) ≤ H M * (2 * ((M / U₀ : ℕ) : ℝ)) :=
            (mul_le_mul_of_nonneg_left hDj_R zero_le_two).trans (le_mul_of_one_le_left (by positivity) hHM1)
          have hHM_nn : 0 ≤ H M := hpos M
          have hW_HM : H M * (4 * (W_max : ℝ)) ≤ H M * (8 * ((M / U₀ + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hW_R]) hHM_nn
          have hWD_HM : H M * (4 * (W_max : ℝ) * (D_j : ℝ) / q) ≤ H M * (4 * (M : ℝ) / q) :=
            mul_le_mul_of_nonneg_left hWD_M hHM_nn
          linarith only [hv2, hD_HM, hW_HM, hWD_HM]
        have houter_le : (2 * (D_j : ℝ)) * ((W_max : ℝ) * (H M) ^ 3) ≤ 2 * (M : ℝ) * (H M) ^ 3 := by
          calc (2 * (D_j : ℝ)) * ((W_max : ℝ) * (H M) ^ 3)
              = (2 * ((D_j : ℝ) * (W_max : ℝ))) * (H M) ^ 3 := by ring
            _ ≤ (2 * (M : ℝ)) * (H M) ^ 3 :=
                mul_le_mul_of_nonneg_right (by linarith only [hDW_le]) (pow_nonneg (hpos M) 3)
        have hinner_nn : 0 ≤ 2 * (D_j : ℝ) +
            2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) :=
          add_nonneg (by positivity)
            (mul_nonneg zero_le_two (sum_nonneg fun _ _ => geomBound_nonneg (by positivity) _))
        calc (2 * (D_j : ℝ)) * (((W_max : ℝ) * (H M) ^ 3) *
              (2 * (D_j : ℝ) + 2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)))
            = ((2 * (D_j : ℝ)) * ((W_max : ℝ) * (H M) ^ 3)) *
                (2 * (D_j : ℝ) + 2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) := by ring
          _ ≤ (2 * (M : ℝ) * (H M) ^ 3) *
                (H M * (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) :=
              mul_le_mul houter_le hinner_le hinner_nn (by positivity)
          _ ≤ 32 * (M : ℝ) * (H M) ^ 4 *
                (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) := by
              have hnn_rhs : 0 ≤ (M : ℝ) * (H M) ^ 4 *
                  (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                    8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (hpos M) 4)) (by positivity)
              have hrw2 : (2 * (M : ℝ) * (H M) ^ 3) *
                  (H M * (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                    8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) =
                  2 * ((M : ℝ) * (H M) ^ 4 *
                    (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                      8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) := by ring
              rw [hrw2]; linarith only [hnn_rhs]
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hBII_nn]
      exact Real.sqrt_le_sqrt hsq_final
  · rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; exact le_of_eq (by dsimp [B_II]; ring)

end

#print axioms unconditional_subdyadic_fejer_supremum
#print axioms unconditional_subdyadic_S21_short_variance
#print axioms block_coin_prime_deletion_existence
#print axioms periodic_tube_double_integral_eq
#print axioms minor_arc_tube_quadratic_floor
#print axioms four_dirichletCharacter_orthogonality
#print axioms finite_group_young_l43_l43_to_l2
#print axioms shell_fluctuation_fourth_moment_young_bound
#print axioms crt_progression_div_count_approx
#print axioms presieve_sqfree_mul_eq
#print axioms low_sqfree_mul_split
#print axioms muTypeI_sqfree_mul_split
#print axioms reduced_class_sieved_low_approx
#print axioms reduced_class_sieved_moebius_bound
#print axioms reduced_class_sieved_muTypeI_bound
#print axioms minor_dyadic_divisor_phase_bound
#print axioms minor_typeII_vonMangoldt_Icc_bound

end GoldbachZfcReduction.Paper7ShortIntervalTails
