import Paper7PresievedKernel
import GoldbachZfcReduction.ProjectiveCrossRatioTransfer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals

/- Paper 7, Theorem 1.4 (`thm:presieved`), Clauses (iv)(b)-(d), (v), (vi), (vii):
   1. Exact above-cutoff decomposition `K_UVY_gt_Y_eq`, strict negativity of `K_UVY`
      across all `U`-rough semiprime sub-bands, bilateral rough-semiprime positivity,
      and ultra-skew semiprime positivity directly on `Paper7PresievedKernel.K_UVY`.
   2. Complete unconditional ZFC proof of Theorem 1.4(iv)(b) (`squareful_K_UVY_unconditional`):
      the signed squareful branch `¬ Squarefree (X - n)` vanishes to `O_A(X / (log X)^A)`
      across all `0 < δ < 1/4` and `0 < α_U < 1/2 - 2δ`, upgrading `composite_only_RX_unconditional`
      to strictly squarefree coprime `ω(X - n) ≥ 2` composites
      (`squarefree_coprime_composite_RX_unconditional`).
   3. Vaughan prime Type-I/II divisor envelope `|lambdaTypeII U₁ V₁ n| ≤ 3 * tau n * log X`,
      unconditional ZFC projective Gram diagonal bound
      `(Q_2 * Tr G^II)^{1/2} log X ≪ X P^{-1/2} (log X)^3 ≤ X^{7/8} (log X)^3`
      (`projective_gram_diagonal_X78_zfc`), and cross-ratio phase derivative nonvanishing
      (`Theorem 1.4(vi)`).
   4. Continuous `C^1([0, 1])` strict Heisenberg uncertainty inequality
      `1 / 4 < E(P) * I_skew(P)` (`continuous_heisenberg_uncertainty_strict`), continuous
      power-profile integral identities, bilateral HM-AM degree-equalization convexity,
      left pre-sieve prime-power invariance, and complete algebraic reductions for
      `eq:bilateral-typeI-kill` (`Theorem 1.4(v)`) and `eq:bilateral-pure-composite`
      (`Theorem 1.4(vii)`). -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace GoldbachZfcReduction.Paper7BilateralComposite
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales SquareCoordinates SquareMain LogMoment WeightedMoment
open KernelSupport KernelMass KernelTransfer ExceptionalCount OrdinaryRange
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open OddProgressions Paper7VaughanMu Paper7PartICop PresievedFormula Paper7Square
open Paper7PresievedKernel
open scoped ArithmeticFunction Classical

/- ### 1. Exact Above-Cutoff Decomposition and Semiprime Sign Laws of `K_UVY` -/

theorem muSmall_eq_zero_of_gt {U V m : ℕ} (hU : U < m) (hV : V < m) :
    muSmall U V m = 0 := by
  unfold muSmall smallMu
  rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply,
    if_neg (not_le.mpr hU), if_neg (not_le.mpr hV)]
  simp

/-- Exact pointwise decomposition of `K_UVY` above `Y` (`Paper 7`, Proof of Theorem 1.4(v) & (vii)):
    for `U ≤ Y`, `V ≤ Y`, and `Y < m`,
    `K_UVY U V Y m = Λ(m) - low(m, Y) + μ_I^{(U, V)}(m) * log m`. -/
theorem K_UVY_gt_Y_eq {U V Y m : ℕ} (hUY : U ≤ Y) (hVY : V ≤ Y) (hYm : Y < m) :
    K_UVY U V Y m =
      vonMangoldt m - WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ) := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hYm
  have hsm : muSmall U V m = 0 := muSmall_eq_zero_of_gt (hUY.trans_lt hYm) (hVY.trans_lt hYm)
  have hv := vaughan_mu_identity U V m
  rw [hsm, zero_add] at hv
  have hmuII : -muTypeII U V m * Real.log (m : ℝ) =
      weight m + muTypeI U V m * Real.log (m : ℝ) := by
    unfold weight
    have h1 : muTypeII U V m = (moebius m : ℝ) - muTypeI U V m := by linarith
    rw [h1]; ring
  unfold K_UVY
  rw [hmuII]
  have hcell1 : weight m = Paper7Cut.cell m 1 Y := by
    unfold Paper7Cut.cell
    rw [if_pos (one_dvd m), Nat.div_one, if_pos hYm]
  have he_merge : weight m + (∑ e ∈ Icc 2 m, Paper7Cut.cell m e Y) =
      ∑ e ∈ Icc 1 m, Paper7Cut.cell m e Y := by
    have hI : Icc 1 m = insert 1 (Icc 2 m) := by
      ext e; simp only [mem_Icc, mem_insert]; omega
    rw [hI, sum_insert (by simp), ← hcell1]
  have hrow : (∑ e ∈ Icc 1 m, Paper7Cut.cell m e Y) = vonMangoldt m - WeightedPan.low m Y := by
    rw [Paper7Cut.swap m m Y hm0]
    have h0 : Paper7Cut.row m m 0 = vonMangoldt m := by
      rw [Paper7Cut.row, ← Paper7Cut.kernel m]
      refine sum_congr rfl fun d hd => ?_
      have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm0
      rw [if_pos (Nat.div_le_self m d), if_pos hp]
    have hdf := Paper7Cut.row_diff m m Y hm0
    have hset : (Icc 2 Y).filter (fun d => d ∣ m ∧ m ≤ d * m) =
        (Icc 2 Y).filter (fun d => d ∣ m) := by
      ext d; simp only [mem_filter, mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.1⟩,
        fun h => ⟨h.1, h.2, Nat.le_mul_of_pos_left m (by omega)⟩⟩
    rw [h0, hset, sum_filter] at hdf
    unfold WeightedPan.low
    linarith
  linarith [he_merge, hrow]

/-- Divisor upper bound on `|K_UVY U V Y m|` across all `1 ≤ m ≤ X`. -/
theorem K_UVY_abs_le_tau_sq {U V Y X m : ℕ} (_hl : 1 ≤ Real.log X)
    (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    |K_UVY U V Y m| ≤ 5 * (tau m) ^ 2 * Real.log X := by
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hlog_le : Real.log (m : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX)
  have htau1 : (1 : ℝ) ≤ tau m := by
    unfold tau
    have h1mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1mem⟩
  have hsq1 : (1 : ℝ) ≤ (tau m) ^ 2 := by nlinarith
  have hv := vaughan_mu_identity U V m
  have hII : -muTypeII U V m = -(moebius m : ℝ) + muSmall U V m + muTypeI U V m := by linarith
  have hmu : |-(moebius m : ℝ)| ≤ 1 := by rw [abs_neg]; exact_mod_cast abs_moebius_le_one
  have hsm : |muSmall U V m| ≤ 2 := by
    unfold muSmall smallMu
    refine (abs_add_le _ _).trans ?_
    have h1 : |VaughanIdentity.low U (μ : AF) m| ≤ 1 := VaughanReduction.smallmu_le U m
    have h2 : |VaughanIdentity.low V (μ : AF) m| ≤ 1 := VaughanReduction.smallmu_le V m
    linarith
  have hI : |muTypeI U V m| ≤ (tau m) ^ 2 := by
    unfold muTypeI
    rw [abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ d ∈ m.divisors.filter (fun d => d ≤ U * V), |gammaUV U V d|)
        ≤ ∑ _d ∈ m.divisors, tau m := by
          refine (sum_le_sum fun d hd => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => tau_nonneg m))
          have hd_div := (mem_filter.mp hd).1
          refine (gammaUV_abs_le_tau U V d).trans ?_
          unfold tau
          refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
          rw [Nat.mem_divisors] at hx hd_div ⊢
          exact ⟨dvd_trans hx.1 hd_div.1, hd_div.2⟩
      _ = (tau m) ^ 2 := by rw [sum_const, nsmul_eq_mul, tau]; ring
  have hII_bd : |-muTypeII U V m * Real.log (m : ℝ)| ≤ 4 * (tau m) ^ 2 * Real.log X := by
    rw [hII, abs_mul, abs_of_nonneg hlog_nn]
    have habs3 : |-(moebius m : ℝ) + muSmall U V m + muTypeI U V m| ≤ 4 * (tau m) ^ 2 := by
      have h3 := (abs_add_le (-(moebius m : ℝ) + muSmall U V m) (muTypeI U V m)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    calc |-(moebius m : ℝ) + muSmall U V m + muTypeI U V m| * Real.log (m : ℝ)
        ≤ (4 * (tau m) ^ 2) * Real.log X := mul_le_mul habs3 hlog_le hlog_nn (by positivity)
      _ = 4 * (tau m) ^ 2 * Real.log X := by ring
  have hcell_bd : |∑ e ∈ Icc 2 m, Paper7Cut.cell m e Y| ≤ (tau m) ^ 2 * Real.log X := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsub : (Icc 2 m).filter (fun e => e ∣ m) ⊆ m.divisors := by
      intro e he
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, by omega⟩
    have heq : (∑ e ∈ Icc 2 m, |Paper7Cut.cell m e Y|) =
        ∑ e ∈ (Icc 2 m).filter (fun e => e ∣ m), |Paper7Cut.cell m e Y| := by
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases hd : e ∣ m
      · rw [if_pos hd]
      · rw [if_neg hd]; simp [Paper7Cut.cell, hd]
    rw [heq]
    calc (∑ e ∈ (Icc 2 m).filter (fun e => e ∣ m), |Paper7Cut.cell m e Y|)
        ≤ ∑ _e ∈ (Icc 2 m).filter (fun e => e ∣ m), Real.log X := by
          refine sum_le_sum fun e he => ?_
          unfold Paper7Cut.cell
          rw [if_pos (mem_filter.mp he).2]
          split_ifs with hY
          · exact BadModulus.weight_bound
              (Nat.div_pos (Nat.le_of_dvd hm1 (mem_filter.mp he).2)
                (by have := (mem_Icc.mp (mem_filter.mp he).1).1; omega))
              ((Nat.div_le_self m e).trans hmX)
          · rw [abs_zero]; exact le_trans hlog_nn hlog_le
      _ ≤ tau m * Real.log X := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (le_trans hlog_nn hlog_le)
          rw [tau]; exact_mod_cast card_le_card hsub
      _ ≤ (tau m) ^ 2 * Real.log X := by
          refine mul_le_mul_of_nonneg_right ?_ (le_trans hlog_nn hlog_le)
          nlinarith
  unfold K_UVY
  exact (abs_add_le _ _).trans ((add_le_add hII_bd hcell_bd).trans_eq (by ring))

/-- Across every `U`-rough semiprime `U < p < q` with `V < q` (`1 ≤ U ≤ V ≤ Y`),
    `K_UVY U V Y (p * q) ≤ -log p < 0` (`Paper 7`, Theorem 1.4(iv)(c) & (vii)). -/
theorem K_UVY_rough_semiprime_neg {U V Y p q : ℕ}
    (hU1 : 1 ≤ U) (hUV : U ≤ V) (hVY : V ≤ Y)
    (hp : p.Prime) (hq : q.Prime) (hUp : U < p) (hpq : p < q) (hVq : V < q) :
    K_UVY U V Y (p * q) ≤ -Real.log (p : ℝ) ∧ K_UVY U V Y (p * q) < 0 := by
  have hV1 : 1 ≤ V := hU1.trans hUV
  rw [K_UVY_semiprime hU1 hV1 hp hq hpq]
  have hUq : U < q := hUp.trans hpq
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hlog_mul : Real.log ((p * q : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
  rw [hlog_mul, if_pos ⟨hUp, hVq⟩]
  have hle :
      -((1 : ℝ) + if U < q ∧ V < p then 1 else 0) * (Real.log (p : ℝ) + Real.log (q : ℝ)) +
        (if Y < p then Real.log (p : ℝ) else 0) + (if Y < q then Real.log (q : ℝ) else 0) ≤
        -Real.log (p : ℝ) := by
    by_cases hVp : V < p
    · rw [if_pos ⟨hUq, hVp⟩]
      by_cases hYp : Y < p
      · rw [if_pos hYp, if_pos (hYp.trans hpq)]; linarith
      · rw [if_neg hYp]
        by_cases hYq : Y < q <;> [rw [if_pos hYq]; rw [if_neg hYq]] <;> linarith
    · rw [if_neg (fun h => hVp h.2), if_neg (show ¬ Y < p by omega)]
      by_cases hYq : Y < q <;> [rw [if_pos hYq]; rw [if_neg hYq]] <;> linarith
  exact ⟨hle, by linarith⟩

/-- Every bilateral `U`-rough semiprime pair `(p₁ * q₁, p₂ * q₂)` (`U_L < p₁ < q₁`, `V_L < q₁`,
    `U < p₂ < q₂`, `V < q₂`) contributes strictly positively to the bilateral pure-composite
    Goldbach kernel (`Paper 7`, Theorem 1.4(vii), line 202). -/
theorem K_UVY_bilateral_rough_semiprime_pos
    {U_L V_L Y_L U V Y p₁ q₁ p₂ q₂ : ℕ}
    (hUL1 : 1 ≤ U_L) (hULV : U_L ≤ V_L) (hVLY : V_L ≤ Y_L)
    (hU1 : 1 ≤ U) (hUV : U ≤ V) (hVY : V ≤ Y)
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hUp₁ : U_L < p₁) (hpq₁ : p₁ < q₁) (hVq₁ : V_L < q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hUp₂ : U < p₂) (hpq₂ : p₂ < q₂) (hVq₂ : V < q₂) :
    Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) ≤
      K_UVY U_L V_L Y_L (p₁ * q₁) * K_UVY U V Y (p₂ * q₂) ∧
    0 < K_UVY U_L V_L Y_L (p₁ * q₁) * K_UVY U V Y (p₂ * q₂) := by
  have h1 := (K_UVY_rough_semiprime_neg hUL1 hULV hVLY hp₁ hq₁ hUp₁ hpq₁ hVq₁).1
  have h2 := (K_UVY_rough_semiprime_neg hU1 hUV hVY hp₂ hq₂ hUp₂ hpq₂ hVq₂).1
  have hlp₁ : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hp₁.one_lt)
  have hlp₂ : 0 < Real.log (p₂ : ℝ) := Real.log_pos (by exact_mod_cast hp₂.one_lt)
  have hneg1 : Real.log (p₁ : ℝ) ≤ -K_UVY U_L V_L Y_L (p₁ * q₁) := by linarith
  have hneg2 : Real.log (p₂ : ℝ) ≤ -K_UVY U V Y (p₂ * q₂) := by linarith
  have hprod : Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) ≤
      (-K_UVY U_L V_L Y_L (p₁ * q₁)) * (-K_UVY U V Y (p₂ * q₂)) :=
    mul_le_mul hneg1 hneg2 hlp₂.le (by linarith)
  rw [neg_mul_neg] at hprod
  exact ⟨hprod, lt_of_lt_of_le (mul_pos hlp₁ hlp₂) hprod⟩

/-- Ultra-skew semiprimes `p ≤ U ≤ V ≤ Y < q` satisfy `K_UVY U V Y (p * q) = +log q > 0`
    (`Paper 7`, Theorem 1.4(vii), line 202). -/
theorem K_UVY_ultra_skew_semiprime {U V Y p q : ℕ}
    (hU1 : 1 ≤ U) (hUV : U ≤ V) (hVY : V ≤ Y)
    (hp : p.Prime) (hq : q.Prime) (hpU : p ≤ U) (hYq : Y < q) :
    K_UVY U V Y (p * q) = Real.log (q : ℝ) ∧ 0 < K_UVY U V Y (p * q) := by
  have hpq : p < q := (hpU.trans (hUV.trans hVY)).trans_lt hYq
  rw [K_UVY_semiprime hU1 (hU1.trans hUV) hp hq hpq]
  have hn1 : ¬ (U < p ∧ V < q) := fun h => not_lt_of_ge hpU h.1
  have hn2 : ¬ (U < q ∧ V < p) := fun h => not_lt_of_ge (hpU.trans hUV) h.2
  have hn3 : ¬ (Y < p) := not_lt_of_ge (hpU.trans (hUV.trans hVY))
  rw [if_neg hn1, if_neg hn2, if_neg hn3, if_pos hYq]
  refine ⟨by ring, ?_⟩
  linarith [Real.log_pos (show (1 : ℝ) < (q : ℝ) by exact_mod_cast hq.one_lt)]

/- ### 2. Unconditional ZFC Proof of Theorem 1.4(iv)(b): Squareful Branch Annihilation -/

theorem lcm_sq_of_squarefree_dvd {M a₀ : ℕ} (hM : Squarefree M) (hdvd : a₀ ∣ M) :
    Nat.lcm M (a₀ ^ 2) = M * a₀ := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM.ne_zero
  have ha₀_pos : 0 < a₀ := Nat.pos_of_dvd_of_pos hdvd hM_pos
  obtain ⟨m', hm'⟩ := hdvd
  have hsf_prod : Squarefree (a₀ * m') := hm' ▸ hM
  have hcop : Nat.Coprime a₀ m' := Nat.coprime_of_squarefree_mul hsf_prod
  have hgcd : Nat.gcd M (a₀ ^ 2) = a₀ := by
    rw [hm', sq, mul_comm a₀ m', Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
  apply Nat.eq_of_mul_eq_mul_left ha₀_pos
  have hm := Nat.gcd_mul_lcm M (a₀ ^ 2)
  rw [hgcd] at hm
  rw [hm, sq]; ring

theorem localFactor_lcm_sq_squarefree {X d r a₀ : ℕ}
    (hd : Squarefree d) (hr : Squarefree r) (ha₀ : Squarefree a₀) :
    localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) =
      (a₀ : ℝ)⁻¹ * localFactor X (Nat.lcm d (Nat.lcm r a₀)) := by
  let R := Nat.lcm r a₀
  have hsfR : Squarefree R := squarefree_lcm_of_squarefree hr ha₀
  let M := Nat.lcm d R
  have hsfM : Squarefree M := squarefree_lcm_of_squarefree hd hsfR
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hsfM.ne_zero
  have ha₀_pos : 0 < a₀ := Nat.pos_of_ne_zero ha₀.ne_zero
  have ha₀_dvd_M : a₀ ∣ M := dvd_trans (Nat.dvd_lcm_right r a₀) (Nat.dvd_lcm_right d R)
  have hlcm_eq : Nat.lcm (Nat.lcm d r) (a₀ ^ 2) = Nat.lcm M (a₀ ^ 2) := by
    have h1 : Nat.lcm R (a₀ ^ 2) = Nat.lcm r (a₀ ^ 2) := by
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd
          (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
            (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
          (Nat.dvd_lcm_right r (a₀ ^ 2))
      · exact Nat.lcm_dvd
          (dvd_trans (Nat.dvd_lcm_left r a₀) (Nat.dvd_lcm_left R (a₀ ^ 2)))
          (Nat.dvd_lcm_right R (a₀ ^ 2))
    dsimp only [M]
    rw [Nat.lcm_assoc, ← h1, ← Nat.lcm_assoc]
  rw [hlcm_eq, lcm_sq_of_squarefree_dvd hsfM ha₀_dvd_M]
  have htot : ((M * a₀).totient : ℝ) = (M.totient : ℝ) * (a₀ : ℝ) := by
    have hrel := Paper7VaughanMu.totient_mul_gcd_eq hM_pos ha₀_pos
    rw [Nat.gcd_eq_right ha₀_dvd_M] at hrel
    have hgt : (0 : ℝ) < a₀.totient := by exact_mod_cast Nat.totient_pos.mpr ha₀_pos
    exact mul_right_cancel₀ hgt.ne' (by linarith)
  unfold localFactor
  have hcop_iff : Nat.Coprime (M * a₀) X ↔ Nat.Coprime M X :=
    ⟨fun h => (Nat.coprime_mul_iff_left.mp h).1,
     fun h => Nat.coprime_mul_iff_left.mpr ⟨h, h.of_dvd_left ha₀_dvd_M⟩⟩
  by_cases hc : Nat.Coprime M X
  · rw [if_pos (hcop_iff.mpr hc), if_pos hc, htot]
    field_simp
    dsimp only [M, R]; ring
  · rw [if_neg (fun h => hc (hcop_iff.mp h)), if_neg hc, mul_zero]

theorem localFactor_quad_sq_squarefree {X R R₁ R₂ a₀ a' b' : ℕ}
    (hsfR : Squarefree R) (ha₀_dvd : a₀ ∣ R)
    (hR₁ : R₁ ∈ R.divisors) (hR₂ : R₂ ∈ R.divisors)
    (ha' : a'.Coprime R) (hb' : b'.Coprime R) :
    localFactor X (Nat.lcm ((a' * R₁) * (b' * R₂)) (Nat.lcm R (a₀ ^ 2))) =
      ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) *
        localFactor X (R * Nat.gcd R₁ R₂ * (a' * b')) := by
  have hR_pos : 0 < R := Nat.pos_of_ne_zero hsfR.ne_zero
  have ha₀_pos : 0 < a₀ := Nat.pos_of_dvd_of_pos ha₀_dvd hR_pos
  let g₁₂ := Nat.gcd R₁ R₂
  have hg₁₂_dvd : g₁₂ ∣ R := dvd_trans (Nat.gcd_dvd_left R₁ R₂) (Nat.mem_divisors.mp hR₁).1
  have hg₁₂_pos : 0 < g₁₂ := Nat.pos_of_dvd_of_pos hg₁₂_dvd hR_pos
  let g₀ := Nat.gcd g₁₂ a₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left a₀ hg₁₂_pos
  have hg₀_dvd_a : g₀ ∣ a₀ := Nat.gcd_dvd_right g₁₂ a₀
  have hg₀_dvd_g : g₀ ∣ g₁₂ := Nat.gcd_dvd_left g₁₂ a₀
  let M := R * g₁₂ * (a' * b')
  have hlcm1 : Nat.lcm ((a' * R₁) * (b' * R₂)) (Nat.lcm R (a₀ ^ 2)) = Nat.lcm M (a₀ ^ 2) := by
    rw [← Nat.lcm_assoc, lcm_quad_squarefree hsfR hR₁ hR₂ ha' hb']
  rw [hlcm1]
  obtain ⟨R', hR'⟩ := ha₀_dvd
  have hcop_aR' : Nat.Coprime a₀ R' := Nat.coprime_of_squarefree_mul (hR' ▸ hsfR)
  have ⟨g', hg'⟩ := hg₀_dvd_g
  have hcop_ga : Nat.Coprime g' (a₀ / g₀) := by
    have hc := Nat.coprime_div_gcd_div_gcd hg₀_pos
    rwa [show g₁₂ / g₀ = g' from Nat.eq_of_mul_eq_mul_left hg₀_pos
      (by rw [Nat.mul_div_cancel' hg₀_dvd_g, ← hg'])] at hc
  have hcop_g'_a₀ : Nat.Coprime g' a₀ := by
    have hdvd_R : g₀ * g' ∣ a₀ * R' := by rw [← hg', ← hR']; exact hg₁₂_dvd
    have hdvd_div : g' ∣ (a₀ / g₀) * R' := by
      apply Nat.dvd_of_mul_dvd_mul_left hg₀_pos
      rw [← mul_assoc, Nat.mul_div_cancel' hg₀_dvd_a]
      exact hdvd_R
    have hg'_dvd_R' : g' ∣ R' := hcop_ga.dvd_of_dvd_mul_left hdvd_div
    exact (hcop_aR'.of_dvd_right hg'_dvd_R').symm
  have hab_cop_a₀ : Nat.Coprime (a' * b') a₀ :=
    (Nat.coprime_mul_iff_left.mpr ⟨ha', hb'⟩).of_dvd_right ⟨R', hR'⟩
  have hU_cop : Nat.Coprime (R' * g' * (a' * b')) (a₀ ^ 2) :=
    (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop_aR'.symm, hcop_g'_a₀⟩, hab_cop_a₀⟩).pow_right 2
  have hM_eq : M = (R' * g' * (a' * b')) * (a₀ * g₀) := by
    dsimp only [M]; rw [hR', hg']; ring
  have hgcd_M : Nat.gcd M (a₀ ^ 2) = a₀ * g₀ := by
    rw [hM_eq, hU_cop.gcd_mul_left_cancel, sq, Nat.gcd_mul_left, Nat.gcd_eq_left hg₀_dvd_a]
  let k := a₀ / g₀
  have hk_mul : g₀ * k = a₀ := Nat.mul_div_cancel' hg₀_dvd_a
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk_mul.symm ▸ ha₀_pos)
  have hlcm_M : Nat.lcm M (a₀ ^ 2) = M * k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha₀_pos hg₀_pos)
    have hm := Nat.gcd_mul_lcm M (a₀ ^ 2)
    rw [hgcd_M] at hm
    rw [hm, sq]
    calc M * (a₀ * a₀) = M * (a₀ * (g₀ * k)) := by rw [hk_mul]
      _ = a₀ * g₀ * (M * k) := by ring
  rw [hlcm_M]
  by_cases hM0 : M = 0
  · dsimp only [M, g₁₂] at hM0 ⊢; simp [hM0, localFactor]
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
  have hk_dvd_M : k ∣ M := by
    have hk_a₀ : k ∣ a₀ := ⟨g₀, by rw [mul_comm, hk_mul]⟩
    have ha₀_M : a₀ ∣ M := by
      dsimp only [M]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨R', hR'⟩ g₁₂) _
    exact dvd_trans hk_a₀ ha₀_M
  have htot : ((M * k).totient : ℝ) = (M.totient : ℝ) * (k : ℝ) := by
    have hrel := Paper7VaughanMu.totient_mul_gcd_eq hM_pos hk_pos
    rw [Nat.gcd_eq_right hk_dvd_M] at hrel
    have hgt : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk_pos
    exact mul_right_cancel₀ hgt.ne' (by linarith)
  have hk_real : (k : ℝ) = (a₀ : ℝ) / (g₀ : ℝ) := by
    have hc : (g₀ : ℝ) * (k : ℝ) = (a₀ : ℝ) := by exact_mod_cast hk_mul
    have hg0_ne : (g₀ : ℝ) ≠ 0 := by exact_mod_cast hg₀_pos.ne'
    field_simp [hg0_ne]; linarith
  unfold localFactor
  have hcop_iff : Nat.Coprime (M * k) X ↔ Nat.Coprime M X :=
    ⟨fun h => (Nat.coprime_mul_iff_left.mp h).1,
     fun h => Nat.coprime_mul_iff_left.mpr ⟨h, h.of_dvd_left hk_dvd_M⟩⟩
  by_cases hc : Nat.Coprime M X
  · rw [if_pos (hcop_iff.mpr hc), if_pos hc, htot, hk_real]
    have ha0_ne : (a₀ : ℝ) ≠ 0 := by exact_mod_cast ha₀_pos.ne'
    have hg0_ne : (g₀ : ℝ) ≠ 0 := by exact_mod_cast hg₀_pos.ne'
    have hMt_ne : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM_pos).ne'
    field_simp [ha0_ne, hg0_ne, hMt_ne]
    dsimp only [M, g₁₂, g₀]; ring
  · rw [if_neg (fun h => hc (hcop_iff.mp h)), if_neg hc, mul_zero]

theorem presieved_gammaUV_sq_local_identity {X U V r a₀ : ℕ}
    (hr1 : 1 ≤ r) (ha₀1 : 1 ≤ a₀) (hsfr : Squarefree r) (hsfa : Squarefree a₀) :
    (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) =
      let R := Nat.lcm r a₀
      localFactor X R * ∑ R₁ ∈ R.divisors, ∑ R₂ ∈ R.divisors,
        (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
          ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
          ∑ g ∈ (Icc 1 (min (U / R₁) (V / R₂))).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
            ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
              plain (g * (R * X)) ((U / R₁) / g) * plain (g * (R * X)) ((V / R₂) / g) := by
  let R := Nat.lcm r a₀
  have hsfR : Squarefree R := squarefree_lcm_of_squarefree hsfr hsfa
  have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
  have ha₀_dvd : a₀ ∣ R := Nat.dvd_lcm_right r a₀
  have hlcm_R : ∀ m : ℕ, Nat.lcm (Nat.lcm m r) (a₀ ^ 2) = Nat.lcm m (Nat.lcm R (a₀ ^ 2)) := by
    intro m
    have h1 : Nat.lcm R (a₀ ^ 2) = Nat.lcm r (a₀ ^ 2) := by
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd
          (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
            (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
          (Nat.dvd_lcm_right r (a₀ ^ 2))
      · exact Nat.lcm_dvd
          (dvd_trans (Nat.dvd_lcm_left r a₀) (Nat.dvd_lcm_left R (a₀ ^ 2)))
          (Nat.dvd_lcm_right R (a₀ ^ 2))
    rw [Nat.lcm_assoc, h1]
  have hstep1 : (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) =
      ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V,
        smallMu U a * smallMu V b * localFactor X (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2))) := by
    simp_rw [hlcm_R]
    calc (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d (Nat.lcm R (a₀ ^ 2))))
        = ∑ z ∈ (Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal,
            smallMu U z.2.1 * smallMu V z.2.2 * localFactor X (Nat.lcm z.1 (Nat.lcm R (a₀ ^ 2))) := by
          simp_rw [gammaUV_apply, sum_mul]
          exact (sum_sigma (s := Icc 1 (U * V)) (t := Nat.divisorsAntidiagonal)
            (f := fun z => smallMu U z.2.1 * smallMu V z.2.2 *
              localFactor X (Nat.lcm z.1 (Nat.lcm R (a₀ ^ 2))))).symm
      _ = ∑ z ∈ ((Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal).filter
            (fun z => z.2.1 ≤ U ∧ z.2.2 ≤ V),
            smallMu U z.2.1 * smallMu V z.2.2 * localFactor X (Nat.lcm z.1 (Nat.lcm R (a₀ ^ 2))) := by
          symm
          apply sum_subset (filter_subset _ _)
          intro z _ hnot
          rw [mem_filter] at hnot
          unfold smallMu
          rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply]
          by_cases h1 : z.2.1 ≤ U
          · have h2 : ¬ z.2.2 ≤ V := fun h2 => hnot ⟨by assumption, h1, h2⟩
            simp [h1, h2]
          · simp [h1]
      _ = ∑ p ∈ Icc 1 U ×ˢ Icc 1 V,
            smallMu U p.1 * smallMu V p.2 * localFactor X (Nat.lcm (p.1 * p.2) (Nat.lcm R (a₀ ^ 2))) := by
          refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
          · intro z hz
            obtain ⟨hzD, h1, h2⟩ := mem_filter.mp hz
            obtain ⟨_, hanti⟩ := mem_sigma.mp hzD
            obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
            exact mem_product.mpr
              ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.pos_of_ne_zero hne), h1⟩,
               mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ Nat.pos_of_ne_zero hne), h2⟩⟩
          · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ (h : p₁ = p₂)
            have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
            have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₂).1).2).1
            dsimp at hm₁ hm₂; subst p₂; rw [← hm₁, ← hm₂]
          · intro p hp
            obtain ⟨haI, hbI⟩ := mem_product.mp hp
            obtain ⟨ha1, haU⟩ := mem_Icc.mp haI
            obtain ⟨hb1, hbV⟩ := mem_Icc.mp hbI
            have hpos := Nat.mul_pos ha1 hb1
            exact ⟨⟨p.1 * p.2, p⟩, mem_filter.mpr ⟨mem_sigma.mpr
              ⟨mem_Icc.mpr ⟨hpos, Nat.mul_le_mul haU hbV⟩,
               Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, haU, hbV⟩, rfl⟩
          · intro z hz
            have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp hz).1).2).1
            rw [hmul]
      _ = _ := by rw [sum_product]
  have hre_one : ∀ (W₀ : ℕ) (g : ℕ → ℝ),
      (∑ x ∈ Icc 1 W₀, smallMu W₀ x * g x) =
        ∑ R₀ ∈ R.divisors, (moebius R₀ : ℝ) *
          ∑ x' ∈ (Icc 1 (W₀ / R₀)).filter (fun x' => x'.Coprime R),
            smallMu (W₀ / R₀) x' * g (x' * R₀) := by
    intro W₀ g
    have h1 : (∑ x ∈ Icc 1 W₀, smallMu W₀ x * g x) =
        ∑ x ∈ (Icc 1 W₀).filter Squarefree, (moebius x : ℝ) * g x := by
      rw [sum_filter]
      refine sum_congr rfl fun x hx => ?_
      have hxW := (mem_Icc.mp hx).2
      unfold smallMu; rw [VaughanIdentity.low_apply, if_pos hxW, intCoe_apply]
      by_cases hs : Squarefree x
      · rw [if_pos hs]
      · rw [if_neg hs, moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul]
    have h2 : (∑ x ∈ (Icc 1 W₀).filter Squarefree, (moebius x : ℝ) * g x) =
        ∑ z ∈ (indexes R W₀).filter (fun z => Squarefree (z.2 * z.1)),
          (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
      refine sum_bij' (fun x _ => splitD R x) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hm, hs⟩ := mem_filter.mp hx
        obtain ⟨hi, he⟩ := split_mem hR1 hm hs
        exact mem_filter.mpr ⟨hi, by rw [he]; exact hs⟩
      · intro z hz
        obtain ⟨hi, hs⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(merge hi).1, hs⟩
      · exact fun x hx => (split_mem hR1 (mem_filter.mp hx).1 (mem_filter.mp hx).2).2
      · exact fun _ h => (merge (mem_filter.mp h).1).2.1
      · intro x hx
        rw [(split_mem hR1 (mem_filter.mp hx).1 (mem_filter.mp hx).2).2]
    have h3 : (∑ z ∈ (indexes R W₀).filter (fun z => Squarefree (z.2 * z.1)),
        (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1)) =
        ∑ z ∈ indexes R W₀, (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
      apply sum_subset (filter_subset _ _)
      intro z _ hn
      have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hn (mem_filter.mpr ⟨by assumption, hs⟩)
      simp [moebius_eq_zero_of_not_squarefree hns]
    rw [h1, h2, h3, sum_rows R W₀ (fun R₀ x' => (moebius (x' * R₀) : ℝ) * g (x' * R₀))]
    refine sum_congr rfl fun R₀ hR₀ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x' hx' => ?_
    obtain ⟨hx'I, hx'cop⟩ := mem_filter.mp hx'
    have hx'W := (mem_Icc.mp hx'I).2
    have hcop₀ : x'.Coprime R₀ := hx'cop.of_dvd_right (Nat.mem_divisors.mp hR₀).1
    unfold smallMu
    rw [VaughanIdentity.low_apply, if_pos hx'W, intCoe_apply,
      isMultiplicative_moebius.map_mul_of_coprime hcop₀, Int.cast_mul]
    ring
  rw [hstep1]
  have hre_a := hre_one U (fun a => ∑ b ∈ Icc 1 V,
    smallMu V b * localFactor X (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2))))
  calc (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V,
          smallMu U a * smallMu V b * localFactor X (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2))))
      = ∑ a ∈ Icc 1 U, smallMu U a *
          (∑ b ∈ Icc 1 V, smallMu V b * localFactor X (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2)))) := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = ∑ R₁ ∈ R.divisors, (moebius R₁ : ℝ) *
          ∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
            smallMu (U / R₁) a' *
              (∑ b ∈ Icc 1 V, smallMu V b *
                localFactor X (Nat.lcm ((a' * R₁) * b) (Nat.lcm R (a₀ ^ 2)))) := hre_a
    _ = localFactor X R * ∑ R₁ ∈ R.divisors, ∑ R₂ ∈ R.divisors,
          (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
            ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
            ∑ d ∈ Icc 1 ((U / R₁) * (V / R₂)),
              gammaUV (U / R₁) (V / R₂) d * localFactor (R * X) d := by
        rw [mul_sum]
        refine sum_congr rfl fun R₁ hR₁ => ?_
        have hinner_b : ∀ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
            (∑ b ∈ Icc 1 V, smallMu V b *
              localFactor X (Nat.lcm ((a' * R₁) * b) (Nat.lcm R (a₀ ^ 2)))) =
              ∑ R₂ ∈ R.divisors, (moebius R₂ : ℝ) *
                ∑ b' ∈ (Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R),
                  smallMu (V / R₂) b' *
                    (localFactor X R * ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) *
                      (Nat.gcd R₁ R₂ : ℝ)⁻¹ * localFactor (R * X) (a' * b')) := by
          intro a' ha'
          have ha'cop := (mem_filter.mp ha').2
          rw [hre_one V (fun b => localFactor X (Nat.lcm ((a' * R₁) * b) (Nat.lcm R (a₀ ^ 2))))]
          refine sum_congr rfl fun R₂ hR₂ => ?_
          congr 1; refine sum_congr rfl fun b' hb' => ?_
          have hb'cop := (mem_filter.mp hb').2
          rw [localFactor_quad_sq_squarefree hsfR ha₀_dvd hR₁ hR₂ ha'cop hb'cop,
            localFactor_quad_squarefree hR₁ hR₂ ha'cop hb'cop]
          ring
        calc (moebius R₁ : ℝ) * ∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
                smallMu (U / R₁) a' *
                  (∑ b ∈ Icc 1 V, smallMu V b *
                    localFactor X (Nat.lcm ((a' * R₁) * b) (Nat.lcm R (a₀ ^ 2))))
            = (moebius R₁ : ℝ) * ∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
                ∑ R₂ ∈ R.divisors,
                  (moebius R₂ : ℝ) * localFactor X R *
                    ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
                    ∑ b' ∈ (Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R),
                      smallMu (U / R₁) a' * smallMu (V / R₂) b' * localFactor (R * X) (a' * b') := by
              congr 1; refine sum_congr rfl fun a' ha' => ?_
              rw [hinner_b a' ha', mul_sum]
              refine sum_congr rfl fun R₂ _ => ?_
              simp only [mul_sum]
              exact sum_congr rfl fun _ _ => by ring
          _ = localFactor X R * ∑ R₂ ∈ R.divisors,
                (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
                  ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
                  ∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
                    ∑ b' ∈ (Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R),
                      smallMu (U / R₁) a' * smallMu (V / R₂) b' * localFactor (R * X) (a' * b') := by
              rw [sum_comm, mul_sum, mul_sum]
              refine sum_congr rfl fun R₂ _ => ?_
              simp only [← mul_sum]; ring
          _ = localFactor X R * ∑ R₂ ∈ R.divisors,
                (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
                  ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
                  ∑ d ∈ Icc 1 ((U / R₁) * (V / R₂)),
                    gammaUV (U / R₁) (V / R₂) d * localFactor (R * X) d := by
              congr 1; refine sum_congr rfl fun R₂ _ => ?_
              congr 1
              have hdrop : (∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
                  ∑ b' ∈ (Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R),
                    smallMu (U / R₁) a' * smallMu (V / R₂) b' * localFactor (R * X) (a' * b')) =
                  ∑ a' ∈ Icc 1 (U / R₁), ∑ b' ∈ Icc 1 (V / R₂),
                    smallMu (U / R₁) a' * smallMu (V / R₂) b' * localFactor (R * X) (a' * b') := by
                simp only [sum_filter]
                refine sum_congr rfl fun a' _ => ?_
                by_cases ha'c : a'.Coprime R
                · rw [if_pos ha'c]
                  refine sum_congr rfl fun b' _ => ?_
                  by_cases hb'c : b'.Coprime R
                  · rw [if_pos hb'c]
                  · rw [if_neg hb'c]
                    have hnc : ¬ Nat.Coprime (a' * b') (R * X) := fun h =>
                      hb'c ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp h).1).2)
                    unfold localFactor; rw [if_neg hnc, mul_zero]
                · rw [if_neg ha'c]
                  symm; refine sum_eq_zero fun b' _ => ?_
                  have hnc : ¬ Nat.Coprime (a' * b') (R * X) := fun h =>
                    ha'c ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_right.mp h).1).1)
                  unfold localFactor; rw [if_neg hnc, mul_zero]
              rw [hdrop, ← sum_product']
              symm
              calc (∑ d ∈ Icc 1 ((U / R₁) * (V / R₂)),
                      gammaUV (U / R₁) (V / R₂) d * localFactor (R * X) d)
                  = ∑ z ∈ (Icc 1 ((U / R₁) * (V / R₂))).sigma Nat.divisorsAntidiagonal,
                      smallMu (U / R₁) z.2.1 * smallMu (V / R₂) z.2.2 * localFactor (R * X) z.1 := by
                    simp_rw [gammaUV_apply, sum_mul]
                    exact (sum_sigma (s := Icc 1 ((U / R₁) * (V / R₂))) (t := Nat.divisorsAntidiagonal)
                      (f := fun z => smallMu (U / R₁) z.2.1 * smallMu (V / R₂) z.2.2 *
                        localFactor (R * X) z.1)).symm
                _ = ∑ z ∈ ((Icc 1 ((U / R₁) * (V / R₂))).sigma Nat.divisorsAntidiagonal).filter
                      (fun z => z.2.1 ≤ U / R₁ ∧ z.2.2 ≤ V / R₂),
                      smallMu (U / R₁) z.2.1 * smallMu (V / R₂) z.2.2 * localFactor (R * X) z.1 := by
                    symm; apply sum_subset (filter_subset _ _)
                    intro z _ hnot; rw [mem_filter] at hnot
                    unfold smallMu; rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply]
                    by_cases h1 : z.2.1 ≤ U / R₁
                    · have h2 : ¬ z.2.2 ≤ V / R₂ := fun h2 => hnot ⟨by assumption, h1, h2⟩
                      simp [h1, h2]
                    · simp [h1]
                _ = ∑ p ∈ Icc 1 (U / R₁) ×ˢ Icc 1 (V / R₂),
                      smallMu (U / R₁) p.1 * smallMu (V / R₂) p.2 * localFactor (R * X) (p.1 * p.2) := by
                    refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
                    · intro z hz
                      obtain ⟨hzD, h1, h2⟩ := mem_filter.mp hz
                      obtain ⟨_, hanti⟩ := mem_sigma.mp hzD
                      obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
                      exact mem_product.mpr
                        ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.pos_of_ne_zero hne), h1⟩,
                         mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ Nat.pos_of_ne_zero hne), h2⟩⟩
                    · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ (h : p₁ = p₂)
                      have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
                      have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₂).1).2).1
                      dsimp at hm₁ hm₂; subst p₂; rw [← hm₁, ← hm₂]
                    · intro p hp
                      obtain ⟨haI, hbI⟩ := mem_product.mp hp
                      obtain ⟨ha1, haU⟩ := mem_Icc.mp haI
                      obtain ⟨hb1, hbV⟩ := mem_Icc.mp hbI
                      have hpos := Nat.mul_pos ha1 hb1
                      exact ⟨⟨p.1 * p.2, p⟩, mem_filter.mpr ⟨mem_sigma.mpr
                        ⟨mem_Icc.mpr ⟨hpos, Nat.mul_le_mul haU hbV⟩,
                         Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, haU, hbV⟩, rfl⟩
                    · intro z hz
                      have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp hz).1).2).1
                      rw [hmul]
    _ = _ := by
        dsimp only []
        congr 1; refine sum_congr rfl fun R₁ _ => sum_congr rfl fun R₂ _ => ?_
        rw [Paper7VaughanMu.gammaUV_main_identity (R * X) (U / R₁) (V / R₂)]

theorem quint_lcm_sum_le {T D Z : ℕ} (g : ℕ → ℝ)
    (hg : ∀ q ∈ Icc 1 (D * (T * T) * (Z ^ 2)), 0 ≤ g q) :
    (∑ r ∈ Icc 1 (T * T), ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
      ∑ a₀ ∈ Icc 2 Z, ∑ d ∈ Icc 1 D, (tau d) * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) ≤
      ∑ q ∈ Icc 1 (D * (T * T) * (Z ^ 2)), (tau q) ^ 5 * g q := by
  let Q := D * (T * T) * (Z ^ 2)
  have hstep1 : (∑ r ∈ Icc 1 (T * T),
      ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
        ∑ a₀ ∈ Icc 2 Z, ∑ d ∈ Icc 1 D, (tau d) * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) ≤
      ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ a₀ ∈ Icc 2 Z, ∑ d ∈ Icc 1 D,
        (tau d) * g (Nat.lcm (Nat.lcm d (Nat.lcm p.1 p.2)) (a₀ ^ 2)) := by
    calc (∑ r ∈ Icc 1 (T * T),
            ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
              ∑ a₀ ∈ Icc 2 Z, ∑ d ∈ Icc 1 D, (tau d) * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))
        = ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ r ∈ Icc 1 (T * T),
            if Nat.lcm p.1 p.2 = r then
              ∑ a₀ ∈ Icc 2 Z, ∑ d ∈ Icc 1 D,
                (tau d) * g (Nat.lcm (Nat.lcm d (Nat.lcm p.1 p.2)) (a₀ ^ 2))
            else 0 := by
          conv_lhs => arg 2; ext r; rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
          by_cases h : Nat.lcm p.1 p.2 = r
          · rw [if_pos h, if_pos h, h]
          · rw [if_neg h, if_neg h]
      _ ≤ _ := by
          refine sum_le_sum fun p hp => ?_
          rw [sum_ite_eq]
          split
          · exact le_rfl
          · refine sum_nonneg fun a₀ ha₀ => sum_nonneg fun d hd =>
              mul_nonneg (tau_nonneg d) (hg _ ?_)
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            obtain ⟨hu1a, hu1b⟩ := mem_Icc.mp h1
            obtain ⟨hu2a, hu2b⟩ := mem_Icc.mp h2
            obtain ⟨ha0a, ha0b⟩ := mem_Icc.mp ha₀
            obtain ⟨hda, hdb⟩ := mem_Icc.mp hd
            exact mem_Icc.mpr ⟨Nat.lcm_pos (Nat.lcm_pos hda (Nat.lcm_pos hu1a hu2a))
              (pow_pos (by omega) 2),
              (Nat.div_le_self _ _).trans (Nat.mul_le_mul
                ((Nat.div_le_self _ _).trans
                  (Nat.mul_le_mul hdb ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hu1b hu2b))))
                (Nat.pow_le_pow_left ha0b 2))⟩
  refine hstep1.trans ?_
  rw [← sum_product', ← sum_product']
  calc (∑ z ∈ ((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Z) ×ˢ Icc 1 D,
          tau z.2 * g (Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2)))
      = ∑ z ∈ ((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Z) ×ˢ Icc 1 D,
          ∑ q ∈ Icc 1 Q,
            if Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) = q then
              tau z.2 * g q
            else 0 := by
        refine sum_congr rfl fun z hz => ?_
        obtain ⟨hpa, hd⟩ := mem_product.mp hz
        obtain ⟨hp, ha₀⟩ := mem_product.mp hpa
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        obtain ⟨hu1a, hu1b⟩ := mem_Icc.mp h1
        obtain ⟨hu2a, hu2b⟩ := mem_Icc.mp h2
        obtain ⟨ha0a, ha0b⟩ := mem_Icc.mp ha₀
        obtain ⟨hda, hdb⟩ := mem_Icc.mp hd
        have hmem : Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) ∈ Icc 1 Q :=
          mem_Icc.mpr ⟨Nat.lcm_pos (Nat.lcm_pos hda (Nat.lcm_pos hu1a hu2a))
            (pow_pos (by omega) 2),
            (Nat.div_le_self _ _).trans (Nat.mul_le_mul
              ((Nat.div_le_self _ _).trans
                (Nat.mul_le_mul hdb ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hu1b hu2b))))
              (Nat.pow_le_pow_left ha0b 2))⟩
        rw [sum_ite_eq, if_pos hmem]
    _ = ∑ q ∈ Icc 1 Q,
          ∑ z ∈ (((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Z) ×ˢ Icc 1 D).filter
            (fun z => Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) = q),
            tau z.2 * g q := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => (sum_filter _ _).symm
    _ ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * g q := by
        refine sum_le_sum fun q hq => ?_
        have hq0 : 0 < q := (mem_Icc.mp hq).1
        let Fq := (((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Z) ×ˢ Icc 1 D).filter
          (fun z => Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) = q)
        refine (sum_le_card_nsmul Fq _ (tau q * g q) fun z hz => ?_).trans ?_
        · obtain ⟨_, hl⟩ := mem_filter.mp hz
          have htau_le : tau z.2 ≤ tau q := by
            unfold tau
            refine Nat.cast_le.mpr (card_le_card fun a ha => ?_)
            rw [Nat.mem_divisors] at ha ⊢
            exact ⟨dvd_trans ha.1 (hl ▸ dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)),
              hq0.ne'⟩
          exact mul_le_mul_of_nonneg_right htau_le (hg q hq)
        · rw [nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hg q hq)
          have hsub : Fq ⊆ ((q.divisors ×ˢ q.divisors) ×ˢ q.divisors) ×ˢ q.divisors := by
            intro z hz
            obtain ⟨_, hl⟩ := mem_filter.mp hz
            rw [← hl] at hq0 ⊢
            have hd_p1 : z.1.1.1 ∣ Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) :=
              dvd_trans (Nat.dvd_lcm_left _ _)
                (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _))
            have hd_p2 : z.1.1.2 ∣ Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) :=
              dvd_trans (Nat.dvd_lcm_right _ _)
                (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _))
            have hd_a0 : z.1.2 ∣ Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) :=
              dvd_trans (dvd_pow_self z.1.2 (by decide)) (Nat.dvd_lcm_right _ _)
            have hd_d : z.2 ∣ Nat.lcm (Nat.lcm z.2 (Nat.lcm z.1.1.1 z.1.1.2)) (z.1.2 ^ 2) :=
              dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
            exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨hd_p1, hq0.ne'⟩, Nat.mem_divisors.mpr ⟨hd_p2, hq0.ne'⟩⟩,
               Nat.mem_divisors.mpr ⟨hd_a0, hq0.ne'⟩⟩,
               Nat.mem_divisors.mpr ⟨hd_d, hq0.ne'⟩⟩
          have hc : Fq.card ≤ q.divisors.card ^ 4 :=
            (card_le_card hsub).trans_eq (by simp only [card_product]; ring)
          have hcr : (Fq.card : ℝ) ≤ (tau q) ^ 4 := by rw [tau]; exact_mod_cast hc
          calc (Fq.card : ℝ) * tau q ≤ (tau q) ^ 4 * tau q :=
                mul_le_mul_of_nonneg_right hcr (tau_nonneg q)
            _ = (tau q) ^ 5 := by ring

def asymYDeltaSq (X : ℕ) (δ A : ℝ) : ℕ := asymYDelta X δ (A + 450)

def asymCutVSq (X : ℕ) (δ α_U A : ℝ) : ℕ := asymCutV X δ α_U (A + 450)

theorem squareful_high_a0_tail {X Z₀ : ℕ} (hl : 1 ≤ Real.log X) (_hZX : Z₀ ≤ X)
    (F : ℕ → ℝ) (hF : ∀ n ∈ Icc 1 (X - 2), |F n| ≤ (Real.log X) ^ 2 * (tau (X - n)) ^ 4) :
    (∑ a₀ ∈ Icc (Z₀ + 1) X, |(moebius a₀ : ℝ)| *
      ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n), |F n|) ≤
      (2 : ℝ) ^ 272 * (X : ℝ) * (Real.log X) ^ 274 / ((Z₀ : ℝ) + 1) := by
  have hHX : H X ≤ 2 * Real.log X := by unfold H; linarith
  have hper_a : ∀ a₀ ∈ Icc (Z₀ + 1) X,
      |(moebius a₀ : ℝ)| * (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n), |F n|) ≤
        (2 : ℝ) ^ 16 * (X : ℝ) * (Real.log X) ^ 18 * ((tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2)) := by
    intro a₀ ha₀
    obtain ⟨ha₀_lo, _⟩ := mem_Icc.mp ha₀
    have ha₀_pos : 0 < a₀ := by omega
    have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    let S := (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n)
    have hstep_S : (∑ n ∈ S, |F n|) ≤
        (Real.log X) ^ 2 * (tau a₀) ^ 8 * ∑ k ∈ Icc 1 (X / (a₀ ^ 2)), (tau k) ^ 4 := by
      have hinj : Set.InjOn (fun n => (X - n) / (a₀ ^ 2)) S := by
        intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨hI₁, hd₁⟩ := mem_filter.mp hn₁
        obtain ⟨hI₂, hd₂⟩ := mem_filter.mp hn₂
        have hm₁ := Nat.div_mul_cancel hd₁
        have hm₂ := Nat.div_mul_cancel hd₂
        dsimp at heq
        have hsub_eq : X - n₁ = X - n₂ := by rw [← hm₁, ← hm₂, heq]
        have := (mem_Icc.mp hI₁).2; have := (mem_Icc.mp hI₂).2
        omega
      calc (∑ n ∈ S, |F n|)
          ≤ ∑ n ∈ S, (Real.log X) ^ 2 * (tau (X - n)) ^ 4 :=
            sum_le_sum fun n hn => hF n (mem_filter.mp hn).1
        _ ≤ ∑ n ∈ S, (Real.log X) ^ 2 * (tau a₀) ^ 8 * (tau ((X - n) / (a₀ ^ 2))) ^ 4 := by
            refine sum_le_sum fun n hn => ?_
            obtain ⟨_, hdvd⟩ := mem_filter.mp hn
            have hmul : a₀ ^ 2 * ((X - n) / (a₀ ^ 2)) = X - n := Nat.mul_div_cancel' hdvd
            have ht1 : tau (X - n) ≤ tau (a₀ ^ 2) * tau ((X - n) / (a₀ ^ 2)) := by
              conv_lhs => rw [← hmul]
              exact VaughanDivisors.submul _ _
            have ht2 : tau (a₀ ^ 2) ≤ (tau a₀) ^ 2 := by
              rw [sq, sq]; exact VaughanDivisors.submul a₀ a₀
            have ht3 : (tau (X - n)) ^ 4 ≤ ((tau a₀) ^ 2 * tau ((X - n) / (a₀ ^ 2))) ^ 4 :=
              pow_le_pow_left₀ (tau_nonneg _)
                (ht1.trans (mul_le_mul_of_nonneg_right ht2 (tau_nonneg _))) 4
            calc (Real.log X) ^ 2 * (tau (X - n)) ^ 4
                ≤ (Real.log X) ^ 2 * ((tau a₀) ^ 2 * tau ((X - n) / (a₀ ^ 2))) ^ 4 :=
                  mul_le_mul_of_nonneg_left ht3 (sq_nonneg _)
              _ = (Real.log X) ^ 2 * (tau a₀) ^ 8 * (tau ((X - n) / (a₀ ^ 2))) ^ 4 := by ring
        _ = (Real.log X) ^ 2 * (tau a₀) ^ 8 * ∑ n ∈ S, (tau ((X - n) / (a₀ ^ 2))) ^ 4 := by
            rw [← mul_sum]
        _ = (Real.log X) ^ 2 * (tau a₀) ^ 8 *
              ∑ k ∈ S.image (fun n => (X - n) / (a₀ ^ 2)), (tau k) ^ 4 := by
            rw [sum_image (f := fun k => (tau k) ^ 4) hinj]
        _ ≤ (Real.log X) ^ 2 * (tau a₀) ^ 8 * ∑ k ∈ Icc 1 (X / (a₀ ^ 2)), (tau k) ^ 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro k hk
            obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
            obtain ⟨hI, hdvd⟩ := mem_filter.mp hn
            obtain ⟨_, hn2⟩ := mem_Icc.mp hI
            have hm_pos : 0 < X - n := by omega
            exact mem_Icc.mpr
              ⟨Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) (pow_pos ha₀_pos 2),
               Nat.div_le_div_right (Nat.sub_le X n)⟩
    have hK_le : X / (a₀ ^ 2) ≤ X := Nat.div_le_self X (a₀ ^ 2)
    have hH_K : H (X / (a₀ ^ 2)) ≤ 2 * Real.log X := (hmono hK_le).trans hHX
    have hdiv_r : ((X / (a₀ ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) / ((a₀ : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (a₀ : ℝ) ^ 2)]
      exact_mod_cast Nat.div_mul_le_self X (a₀ ^ 2)
    calc |(moebius a₀ : ℝ)| * (∑ n ∈ S, |F n|)
        ≤ 1 * ((Real.log X) ^ 2 * (tau a₀) ^ 8 *
            (((X / (a₀ ^ 2) : ℕ) : ℝ) * (H (X / (a₀ ^ 2))) ^ 16)) := by
          refine mul_le_mul hmu (hstep_S.trans ?_) (sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_left (tau_pow_sum 4 (X / (a₀ ^ 2))) (by positivity)
      _ ≤ (Real.log X) ^ 2 * (tau a₀) ^ 8 * (((X : ℝ) / ((a₀ : ℝ) ^ 2)) * (2 * Real.log X) ^ 16) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hdiv_r (pow_le_pow_left₀ (hpos _) hH_K 16)
            (pow_nonneg (hpos _) 16) (by positivity)
      _ = (2 : ℝ) ^ 16 * (X : ℝ) * (Real.log X) ^ 18 * ((tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2)) := by ring
  refine (sum_le_sum hper_a).trans ?_
  rw [← mul_sum]
  have ha_sum : (∑ a₀ ∈ Icc (Z₀ + 1) X, (tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2)) ≤
      (2 * Real.log X) ^ 256 / ((Z₀ : ℝ) + 1) := by
    have hpt_a : ∀ a₀ ∈ Icc (Z₀ + 1) X,
        (tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2) ≤ (((Z₀ : ℝ) + 1)⁻¹) * ((tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) := by
      intro a₀ ha₀
      have hge : (Z₀ : ℝ) + 1 ≤ (a₀ : ℝ) := by exact_mod_cast (mem_Icc.mp ha₀).1
      have hZ_pos : (0 : ℝ) < (Z₀ : ℝ) + 1 := by positivity
      have hinv : (a₀ : ℝ)⁻¹ ≤ ((Z₀ : ℝ) + 1)⁻¹ := inv_anti₀ hZ_pos hge
      rw [div_eq_mul_inv, sq, mul_inv]
      calc (tau a₀) ^ 8 * ((a₀ : ℝ)⁻¹ * (a₀ : ℝ)⁻¹)
          = ((a₀ : ℝ)⁻¹) * ((tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) := by ring
        _ ≤ (((Z₀ : ℝ) + 1)⁻¹) * ((tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
    refine (sum_le_sum hpt_a).trans ?_
    rw [← mul_sum]
    have hsub_sum : (∑ a₀ ∈ Icc (Z₀ + 1) X, (tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) ≤ (2 * Real.log X) ^ 256 := by
      refine (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc (by omega : 1 ≤ Z₀ + 1) le_rfl) (fun _ _ _ => by positivity)).trans ?_
      exact (tau_pow_inv_sum 8 X).trans (pow_le_pow_left₀ (hpos X) hHX 256)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsub_sum (by positivity)
  have hZ_pos : (0 : ℝ) < (Z₀ : ℝ) + 1 := by positivity
  calc (2 : ℝ) ^ 16 * (X : ℝ) * (Real.log X) ^ 18 *
          (∑ a₀ ∈ Icc (Z₀ + 1) X, (tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2))
      ≤ (2 : ℝ) ^ 16 * (X : ℝ) * (Real.log X) ^ 18 *
          ((2 * Real.log X) ^ 256 / ((Z₀ : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left ha_sum (by positivity)
    _ = (2 : ℝ) ^ 272 * (X : ℝ) * (Real.log X) ^ 274 / ((Z₀ : ℝ) + 1) := by
        field_simp [hZ_pos.ne']; ring

/-- Unconditional ZFC proof of Paper 7, Theorem 1.4(iv)(b) (`squareful_K_UVY_unconditional`):
    the signed squareful branch `¬ Squarefree (X - n)` vanishes to `O_A(X / (log X)^A)`
    across the entire range `0 < δ < 1/4` and `0 < α_U < 1/2 - 2δ`. -/
theorem squareful_K_UVY_unconditional {δ α_U A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ρ : ℕ → ℕ → ℝ,
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        let W := boundedSqPresieve (presieveCut X δ) (ρ X)
        let Y := asymYDeltaSq X δ A
        let U := asymCutU X α_U
        let V := asymCutVSq X δ α_U A
        |∑ n ∈ (Icc 1 (X - 2)).filter (fun n => ¬ Squarefree (X - n)),
          vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)| ≤ K * scale X A := by
  let η : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  have _ := hδ1
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨M₁, hM₁, hplain1⟩ := plain_uniform_any_eta (η := η / 2) (A := 2 * A + 320)
    (by positivity) (by linarith)
  obtain ⟨M₂, hM₂, hplain2⟩ := plain_uniform_any_eta (η := η / 4) (A := 2 * A + 320)
    (by positivity) (by linarith)
  obtain ⟨B_bv, hB_bv, hbv⟩ := odd_family_bv (b := 2 * A + 1040) (by linarith)
  obtain ⟨K5, hK5, htau5_cs⟩ : ∃ K5 : ℝ, 0 < K5 ∧
      ∀ {Q X : ℕ}, 1 ≤ Real.log X → Q ≤ X →
        (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2 ≤
          K5 * (X : ℝ) * (Real.log X) ^ 1025 * ∑ q ∈ Icc 1 Q, oddFamily X q :=
    ⟨5 * (2 : ℝ) ^ (2 ^ (2 * 5)), mul_pos (by norm_num) (pow_pos zero_lt_two _),
     fun hl' hQX' => by
       have h := tau_pow_minProgErr_cauchy (k := 5) hl' hQX'
       rwa [show 2 ^ (2 * 5) + 1 = 1025 by norm_num] at h⟩
  obtain ⟨P272, hP272, htail_lem⟩ : ∃ P272 : ℝ, 0 < P272 ∧
      ∀ {X Z₀ : ℕ}, 1 ≤ Real.log X → Z₀ ≤ X → ∀ (F : ℕ → ℝ),
        (∀ n ∈ Icc 1 (X - 2), |F n| ≤ (Real.log X) ^ 2 * (tau (X - n)) ^ 4) →
        (∑ a₀ ∈ Icc (Z₀ + 1) X, |(moebius a₀ : ℝ)| *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n), |F n|) ≤
          P272 * (X : ℝ) * (Real.log X) ^ 274 / ((Z₀ : ℝ) + 1) :=
    ⟨(2 : ℝ) ^ 272, pow_pos zero_lt_two 272,
     fun hl' hZX' F' hF' => squareful_high_a0_tail hl' hZX' F' hF'⟩
  obtain ⟨P32, hP32, hP32_pow⟩ : ∃ P32 : ℝ, 0 < P32 ∧ ∀ x : ℝ, (2 * x) ^ 32 = P32 * x ^ 32 :=
    ⟨(2 : ℝ) ^ 32, pow_pos zero_lt_two 32, fun x => mul_pow 2 x 32⟩
  let C_cs : ℝ := √(K5 * B_bv)
  let C_low_main : ℝ := 9 * (2 : ℝ) ^ 10 * M₁
  let C_I_main : ℝ := 3 * (2 : ℝ) ^ 20 * (108 * M₂ + 324)
  refine ⟨8 * (2 : ℝ) ^ 16 + 4 + 2 * P272 + C_low_main + C_I_main +
    2 * C_cs + 3 * P32 + 1, by positivity, ?_⟩
  have hT_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hG_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hVTZ_lo : ∀ᶠ X : ℕ in atTop,
      root X (η / 2) ≤
        (((asymCutVSq X δ α_U A /
          (presieveCut X δ * presieveCut X δ * ⌊(Real.log X) ^ (A + 280)⌋₊)) : ℕ) : ℝ) := by
    have hr_big := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin (5 * A + 2350) (η / 2) (by positivity), hr_big, hT_ge2, hU_ge2,
      absorb A] with X hm hr4 hT2 hU2 hxA
    obtain ⟨_, hl, _⟩ := hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hlog_pos := Real.log_pos h1
    let T := presieveCut X δ
    let U := asymCutU X α_U
    let Y := asymYDeltaSq X δ A
    let Z₀ := ⌊(Real.log X) ^ (A + 280)⌋₊
    have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
    have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hl (by linarith))
    have hmaxU : max 1 U = U := max_eq_right hU1
    have hdiv_eq : asymCutVSq X δ α_U A / (T * T * Z₀) = Y / (U * (T * T * Z₀)) := by
      unfold asymCutVSq asymCutV; rw [hmaxU, Nat.div_div_eq_div_mul]; rfl
    rw [hdiv_eq]
    have hD_pos : 0 < U * (T * T * Z₀) := Nat.mul_pos hU1 (Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1)
    have hUT_le : ((U * (T * T) : ℕ) : ℝ) ≤ (X : ℝ) ^ (α_U + δ) := by
      push_cast
      have hTT : (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ δ := by
        calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
              mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
                (by positivity) (by positivity)
          _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
      calc (U : ℝ) * ((T : ℝ) * (T : ℝ))
          ≤ (X : ℝ) ^ α_U * (X : ℝ) ^ δ :=
            mul_le_mul (Nat.floor_le (by positivity)) hTT (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + δ) := (Real.rpow_add hXp α_U δ).symm
    have hZ_le : (Z₀ : ℝ) ≤ (Real.log X) ^ (A + 280) := Nat.floor_le (by positivity)
    have hD_le : ((U * (T * T * Z₀) : ℕ) : ℝ) ≤
        (X : ℝ) ^ (α_U + δ) * (Real.log X) ^ (A + 280) := by
      have hrew : ((U * (T * T * Z₀) : ℕ) : ℝ) = ((U * (T * T) : ℕ) : ℝ) * (Z₀ : ℝ) := by
        push_cast; ring
      rw [hrew]
      exact mul_le_mul hUT_le hZ_le (Nat.cast_nonneg _) (by positivity)
    have hr_ge1 : 1 ≤ root X (η / 2) := Real.one_le_rpow h1.le (by positivity)
    have hY_ge : 2 * ((root X (η / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ)) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      have h2r : 2 * (root X (η / 2) + 1) ≤ 4 * root X (η / 2) := by linarith
      have hpow_log : (Real.log X) ^ (A + 280) * (Real.log X) ^ (4 * (A + 450) + 270) =
          (Real.log X) ^ (5 * A + 2350) := by
        rw [← Real.rpow_add hlog_pos]; congr 1; ring
      calc 2 * ((root X (η / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ)) *
              (Real.log X) ^ (4 * (A + 450) + 270)
          = (2 * (root X (η / 2) + 1)) * ((U * (T * T * Z₀) : ℕ) : ℝ) *
              (Real.log X) ^ (4 * (A + 450) + 270) := by ring
        _ ≤ (4 * root X (η / 2)) * ((X : ℝ) ^ (α_U + δ) * (Real.log X) ^ (A + 280)) *
              (Real.log X) ^ (4 * (A + 450) + 270) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul h2r hD_le (Nat.cast_nonneg _) (by unfold root; positivity)) (by positivity)
        _ = (4 * root X (η / 2)) * (X : ℝ) ^ (α_U + δ) * (Real.log X) ^ (5 * A + 2350) := by
            rw [← hpow_log]; ring
        _ ≤ (4 * root X (η / 2)) * (X : ℝ) ^ (α_U + δ) * (root X (η / 2) / 2) :=
            mul_le_mul_of_nonneg_left hm (by unfold root; positivity)
        _ = 2 * (root X (η / 2) * (X : ℝ) ^ (α_U + δ) * root X (η / 2)) := by ring
        _ ≤ root X (η / 2) * (root X (η / 2) * (X : ℝ) ^ (α_U + δ) * root X (η / 2)) :=
            mul_le_mul_of_nonneg_right (by dsimp [root] at hr4 ⊢; linarith) (by unfold root; positivity)
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            have heq : (X : ℝ) ^ (η / 2) * ((X : ℝ) ^ (η / 2) * (X : ℝ) ^ (α_U + δ) * (X : ℝ) ^ (η / 2)) =
                (X : ℝ) ^ (3 * (η / 2) + α_U + δ) := by
              rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
            rw [heq]
            exact Real.rpow_le_rpow_of_exponent_le h1.le (by unfold η; linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270))
    have hD_ge1 : (1 : ℝ) ≤ ((U * (T * T * Z₀) : ℕ) : ℝ) := by exact_mod_cast hD_pos
    have hY_mul : (⌊root X (η / 2)⌋₊ + 1 : ℕ) * (U * (T * T * Z₀)) ≤ Y := by
      have hcast : (((⌊root X (η / 2)⌋₊ + 1) * (U * (T * T * Z₀)) : ℕ) : ℝ) ≤ (Y : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfl_r : (⌊root X (η / 2)⌋₊ : ℝ) ≤ root X (η / 2) :=
          Nat.floor_le (by unfold root; positivity)
        have hprod1 : ((⌊root X (η / 2)⌋₊ : ℝ) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ) ≤
            (root X (η / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hfl_r]) (by positivity)
        have hprod2 : 2 * ((root X (η / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ)) ≤ (Y : ℝ) + 1 := by
          change _ ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270)⌋₊ : ℝ) + 1
          linarith only [hY_ge, hfl]
        have hge2 : (1 : ℝ) ≤ (root X (η / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ) :=
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ _ := mul_le_mul (by linarith only [hr_ge1]) hD_ge1 zero_le_one (by linarith only [hr_ge1])
        linarith only [hprod1, hprod2, hge2]
      exact_mod_cast hcast
    have hdiv_nat : ⌊root X (η / 2)⌋₊ + 1 ≤ Y / (U * (T * T * Z₀)) :=
      (Nat.le_div_iff_mul_le hD_pos).mpr hY_mul
    calc root X (η / 2) ≤ (⌊root X (η / 2)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      _ ≤ _ := by exact_mod_cast hdiv_nat
  have hY_short_sc : ∀ᶠ X : ℕ in atTop,
      ((asymYDeltaSq X δ A : ℕ) : ℝ) * (Real.log X) ^ 20 ≤ scale X A := by
    have hexp : 0 < 1 / 2 + δ := by linarith
    filter_upwards [margin (5 * A + 2100) (1 / 2 + δ) hexp, absorb A] with X hm hxA
    obtain ⟨_, hl, _⟩ := hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log X := by linarith
    have hLA := Real.rpow_pos_of_pos hlog_pos A
    have hLB := Real.rpow_pos_of_pos hlog_pos (4 * (A + 450) + 270)
    have hY_le : ((asymYDeltaSq X δ A : ℕ) : ℝ) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270) :=
      Nat.floor_le (by positivity)
    calc ((asymYDeltaSq X δ A : ℕ) : ℝ) * (Real.log X) ^ 20
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270)) * (Real.log X) ^ 20 :=
          mul_le_mul_of_nonneg_right hY_le (by positivity)
      _ ≤ scale X A := by
          unfold scale
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hLB hLA]
          have hpow : (Real.log X) ^ 20 * (Real.log X) ^ A = (Real.log X) ^ (A + 20) := by
            rw [← Real.rpow_natCast (Real.log X) 20, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
          have h5 : (X : ℝ) ^ (1 / 2 - δ) * ((Real.log X) ^ 20 * (Real.log X) ^ A) ≤
              (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 2100) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by positivity)
          have h6 : (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 2100) ≤ (X : ℝ) := by
            calc (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 2100)
                ≤ (X : ℝ) ^ (1 / 2 - δ) * (root X (1 / 2 + δ) / 2) :=
                  mul_le_mul_of_nonneg_left hm (by positivity)
              _ ≤ (X : ℝ) ^ (1 / 2 - δ) * root X (1 / 2 + δ) :=
                  mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
              _ = (X : ℝ) := by
                  unfold root; rw [← Real.rpow_add hXp, show 1 / 2 - δ + (1 / 2 + δ) = 1 by ring, Real.rpow_one]
          calc (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ 20 * (Real.log X) ^ A
              = (X : ℝ) ^ (1 / 2 - δ) * ((Real.log X) ^ 20 * (Real.log X) ^ A) := by ring
            _ ≤ (X : ℝ) * 1 := (h5.trans h6).trans_eq (mul_one _).symm
            _ ≤ (X : ℝ) * (Real.log X) ^ (4 * (A + 450) + 270) :=
                mul_le_mul_of_nonneg_left (Real.one_le_rpow hl (by linarith)) hXp.le
  filter_upwards [hplain1, hplain2, hbv, hT_ge2, hU_ge2, hG_ge4, hVTZ_lo, hY_short_sc,
    margin (A + 280) (1 / 2) (by norm_num), margin (2 * A + 321) (η / 8) (by positivity),
    absorb (A + 35), absorb A]
    with X hp1 hp2 hbv_X hT2 hU2 hG4 hVTZ hY_sc hZ_marg hG_marg hxA35 hxA he ρ hρ
  obtain ⟨_, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  obtain ⟨h9, hl, hcost⟩ := hxA
  obtain ⟨_, _, hcost35⟩ := hxA35
  have hlog_pos : 0 < Real.log X := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  let T := presieveCut X δ
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  let Z₀ := ⌊(Real.log X) ^ (A + 280)⌋₊
  let W := boundedSqPresieve T (ρ X)
  have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hZ2 : 2 ≤ Z₀ := by
    have hlog9 : (2 : ℝ) ≤ Real.log 9 := by
      have hexp2 : Real.exp 2 ≤ 9 := by
        have he1 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
        nlinarith only [he1, h2, Real.exp_pos 1]
      exact (Real.log_exp 2).symm.le.trans (Real.log_le_log (Real.exp_pos 2) hexp2)
    have hl2 : (2 : ℝ) ≤ Real.log X := hlog9.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h9))
    exact Nat.le_floor (hl2.trans ((Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))))
  have hZ1 : 1 ≤ Z₀ := by omega
  have hmaxU : max 1 U = U := max_eq_right hU1
  have hVTZ_ge1 : 1 ≤ V / (T * T * Z₀) := by
    have : (1 : ℝ) ≤ ((V / (T * T * Z₀) : ℕ) : ℝ) :=
      (Real.one_le_rpow h1X (by positivity)).trans hVTZ
    exact_mod_cast this
  have hV1 : 1 ≤ V := hVTZ_ge1.trans (Nat.div_le_self V _)
  have hUV_le_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [hmaxU]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_le_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_le_Y
  have hQY_hi : ((Y * (T * T) * (Z₀ ^ 2) : ℕ) : ℝ) ≤
      Real.sqrt X / (Real.log X) ^ (2 * A + 1048) := by
    have hTT_r : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
      push_cast
      calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hZ_r : ((Z₀ ^ 2 : ℕ) : ℝ) ≤ (Real.log X) ^ (2 * A + 560) := by
      rw [Nat.cast_pow]
      calc (Z₀ : ℝ) ^ 2 ≤ ((Real.log X) ^ (A + 280)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
        _ = (Real.log X) ^ (2 * A + 560) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le]; congr 1; ring
    push_cast
    calc (Y : ℝ) * ((T : ℝ) * (T : ℝ)) * (Z₀ : ℝ) ^ 2
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270)) *
            (X : ℝ) ^ δ * (Real.log X) ^ (2 * A + 560) := by
          refine mul_le_mul (mul_le_mul (Nat.floor_le (by positivity))
            (by simpa using hTT_r) (by positivity) (by positivity))
            (by simpa using hZ_r) (by positivity) (by positivity)
      _ = Real.sqrt X / (Real.log X) ^ (2 * A + 1510) := by
          have hpow_split : (Real.log X) ^ (4 * (A + 450) + 270) =
              (Real.log X) ^ (2 * A + 1510) * (Real.log X) ^ (2 * A + 560) := by
            rw [← Real.rpow_add hlog_pos]; congr 1; ring
          have hsqrt_eq : (X : ℝ) ^ (1 / 2 - δ) * (X : ℝ) ^ δ = Real.sqrt X := by
            rw [← Real.rpow_add hXp, show 1 / 2 - δ + δ = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
          have hL2 := Real.rpow_pos_of_pos hlog_pos (2 * A + 560)
          have hnum : ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * (A + 450) + 270)) *
              (X : ℝ) ^ δ * (Real.log X) ^ (2 * A + 560) =
              ((X : ℝ) ^ (1 / 2 - δ) * (X : ℝ) ^ δ) * (Real.log X) ^ (2 * A + 560) /
                ((Real.log X) ^ (2 * A + 1510) * (Real.log X) ^ (2 * A + 560)) := by
            rw [← hpow_split]; ring
          rw [hnum, hsqrt_eq, mul_div_mul_right _ _ hL2.ne']
      _ ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 1048) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog_pos _)
            (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have hQY_nsqrt : Y * (T * T) * (Z₀ ^ 2) ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : ((Y * (T * T) * (Z₀ ^ 2) : ℕ) : ℝ) ≤ Real.sqrt X :=
      hQY_hi.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hQY_X : Y * (T * T) * (Z₀ ^ 2) ≤ X := hQY_nsqrt.trans (Nat.sqrt_le_self X)
  have hD_pos_YZ : 0 < (T * T) * (Z₀ ^ 2) := Nat.mul_pos (Nat.mul_pos hT1 hT1) (pow_pos hZ1 2)
  have hYX : Y ≤ X := (Nat.le_mul_of_pos_right Y hD_pos_YZ).trans
    (by simpa only [mul_assoc] using hQY_X)
  have hZ_X : Z₀ ≤ X := by
    have hZr : (Z₀ : ℝ) ≤ (X : ℝ) := by
      calc (Z₀ : ℝ) ≤ (Real.log X) ^ (A + 280) := Nat.floor_le (by positivity)
        _ ≤ root X (1 / 2) / 2 := hZ_marg
        _ ≤ (X : ℝ) ^ (1 : ℝ) := by
            unfold root
            exact (div_le_self (by positivity) one_le_two).trans
              (Real.rpow_le_rpow_of_exponent_le h1X (by norm_num))
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hZr
  have hTT_X : T * T ≤ X := by
    have hY1 : 1 ≤ Y := hU1.trans hU_le_Y
    exact (Nat.le_mul_of_pos_left (T * T) hY1).trans
      ((Nat.le_mul_of_pos_right (Y * (T * T)) (pow_pos hZ1 2)).trans hQY_X)
  have hW_tau : ∀ m : ℕ, W m ≤ (tau m) ^ 2 := by
    intro m; unfold W boundedSqPresieve
    have h1 : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ X u| ≤ tau m := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu => ?_).trans ?_
      · obtain ⟨hd, huT⟩ := mem_filter.mp hu
        exact hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, huT⟩)
      · rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hlow_abs : ∀ m : ℕ, 1 ≤ m → m ≤ X → |WeightedPan.low m Y| ≤ tau m * Real.log X := by
    intro m hm1 hmX
    unfold WeightedPan.low
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have heq : (∑ d ∈ Icc 2 Y, |if d ∣ m then weight d else 0|) =
        ∑ d ∈ (Icc 2 Y).filter (fun d => d ∣ m), |weight d| := by
      rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
    rw [heq]
    refine (sum_le_card_nsmul _ _ (Real.log X) fun d hd => ?_).trans ?_
    · obtain ⟨hdI, hdvd⟩ := mem_filter.mp hd
      exact BadModulus.weight_bound (by have := (mem_Icc.mp hdI).1; omega)
        ((Nat.le_of_dvd hm1 hdvd).trans hmX)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
      rw [tau]; refine Nat.cast_le.mpr (card_le_card fun d hd => ?_)
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
  have hmuI_abs : ∀ m : ℕ, |muTypeI U V m| ≤ (tau m) ^ 2 := by
    intro m; unfold muTypeI; rw [abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ d ∈ m.divisors.filter (fun d => d ≤ U * V), |gammaUV U V d|)
        ≤ ∑ _d ∈ m.divisors, tau m := by
          refine (sum_le_sum fun d hd => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => tau_nonneg m))
          have hd_div := (mem_filter.mp hd).1
          refine (gammaUV_abs_le_tau U V d).trans ?_
          unfold tau; refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
          rw [Nat.mem_divisors] at hx hd_div ⊢
          exact ⟨dvd_trans hx.1 hd_div.1, hd_div.2⟩
      _ = (tau m) ^ 2 := by rw [sum_const, nsmul_eq_mul, tau]; ring
  have hshort_tau4 : ∀ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c →
      (∀ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y),
        |g n| ≤ c * (Real.log X) ^ 2 * (tau (X - n)) ^ 4) →
      |∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y), g n| ≤
        c * (2 : ℝ) ^ 16 * scale X A := by
    intro c g hc hpt
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
    let S := (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y)
    have hinj : Set.InjOn (fun n => X - n) S := by
      intro n₁ hn₁ n₂ hn₂ heq; dsimp at heq
      have := (mem_Icc.mp (mem_filter.mp hn₁).1).2
      have := (mem_Icc.mp (mem_filter.mp hn₂).1).2
      omega
    have himg : (∑ n ∈ S, c * (Real.log X) ^ 2 * (tau (X - n)) ^ 4) ≤
        c * (Real.log X) ^ 2 * ∑ m ∈ Icc 1 Y, (tau m) ^ 4 := by
      rw [← mul_sum, ← sum_image (f := fun m => (tau m) ^ 4) hinj]
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
      intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨hI, hle⟩ := mem_filter.mp hn
      have := (mem_Icc.mp hI).2
      exact mem_Icc.mpr ⟨by omega, hle⟩
    have hHY : H Y ≤ 2 * Real.log X := (hmono hYX).trans (by unfold H; linarith)
    refine himg.trans ?_
    calc c * (Real.log X) ^ 2 * (∑ m ∈ Icc 1 Y, (tau m) ^ 4)
        ≤ c * (Real.log X) ^ 2 * ((Y : ℝ) * (2 * Real.log X) ^ 16) := by
          refine mul_le_mul_of_nonneg_left
            ((tau_pow_sum 4 Y).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hpos Y) hHY 16) (Nat.cast_nonneg Y))) (by positivity)
      _ = c * (2 : ℝ) ^ 16 * (Y : ℝ) * (Real.log X) ^ 18 := by
          rw [mul_pow 2 (Real.log X) 16]; ring
      _ ≤ c * (2 : ℝ) ^ 16 * ((Y : ℝ) * (Real.log X) ^ 20) := by
          have h18_20 : (Real.log X) ^ 18 ≤ (Real.log X) ^ 20 :=
            pow_le_pow_right₀ hl (by omega)
          have hpos_pre : 0 ≤ c * (2 : ℝ) ^ 16 * (Y : ℝ) := by positivity
          nlinarith only [h18_20, hpos_pre]
      _ ≤ c * (2 : ℝ) ^ 16 * scale X A :=
          mul_le_mul_of_nonneg_left hY_sc (by positivity)
  let Full_pow := ∑ n ∈ Icc 1 (X - 2),
    vonMangoldt n * W (X - n) * bad (X - n) * vonMangoldt (X - n)
  let Full_low := ∑ n ∈ Icc 1 (X - 2),
    vonMangoldt n * W (X - n) * bad (X - n) * WeightedPan.low (X - n) Y
  let Full_I := ∑ n ∈ Icc 1 (X - 2),
    vonMangoldt n * W (X - n) * bad (X - n) * muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ)
  have hdecomp_sq :
      |(∑ n ∈ (Icc 1 (X - 2)).filter (fun n => ¬ Squarefree (X - n)),
          vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) -
        (Full_pow - Full_low + Full_I)| ≤
      8 * (2 : ℝ) ^ 16 * scale X A := by
    have hbad_eq : (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => ¬ Squarefree (X - n)),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) =
        ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * bad (X - n) * K_UVY U V Y (X - n) := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold bad; split_ifs <;> ring
    rw [hbad_eq]
    have hdiff_short :
        (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * bad (X - n) * K_UVY U V Y (X - n)) -
          (Full_pow - Full_low + Full_I) =
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y),
          vonMangoldt n * W (X - n) * bad (X - n) *
            (K_UVY U V Y (X - n) -
              (vonMangoldt (X - n) - WeightedPan.low (X - n) Y +
                muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ))) := by
      dsimp only [Full_pow, Full_low, Full_I]
      rw [sum_filter, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hle : X - n ≤ Y
      · rw [if_pos hle]; ring
      · rw [if_neg hle, K_UVY_gt_Y_eq hU_le_Y hV_le_Y (not_le.mp hle)]; ring
    rw [hdiff_short]
    refine hshort_tau4 8 _ (by norm_num) fun n hn => ?_
    obtain ⟨hI, _⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
    have hm1 : 1 ≤ X - n := by omega
    have hmX : X - n ≤ X := Nat.sub_le X n
    have htau1 : (1 : ℝ) ≤ tau (X - n) := by
      unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hL1 : vonMangoldt n ≤ Real.log X :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
    have hL2 : vonMangoldt (X - n) ≤ Real.log X :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX))
    have hL3 : Real.log ((X - n : ℕ) : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX)
    have hL3_nn : 0 ≤ Real.log ((X - n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hbad_bd : |bad (X - n)| ≤ 1 := by unfold bad; split_ifs <;> norm_num
    have hK_bd := K_UVY_abs_le_tau_sq hl hm1 hmX (U := U) (V := V) (Y := Y)
    have hlow_bd := hlow_abs (X - n) hm1 hmX
    have hI_bd : |muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ)| ≤ (tau (X - n)) ^ 2 * Real.log X := by
      rw [abs_mul, abs_of_nonneg hL3_nn]
      exact mul_le_mul (hmuI_abs (X - n)) hL3 hL3_nn (sq_nonneg _)
    have hcomb : |K_UVY U V Y (X - n) -
        (vonMangoldt (X - n) - WeightedPan.low (X - n) Y +
          muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ))| ≤
        8 * (tau (X - n)) ^ 2 * Real.log X := by
      have hsq1 : (1 : ℝ) ≤ (tau (X - n)) ^ 2 := one_le_pow₀ htau1
      have htau_sq : tau (X - n) ≤ (tau (X - n)) ^ 2 := by nlinarith only [htau1]
      have h1 : |vonMangoldt (X - n) - WeightedPan.low (X - n) Y +
          muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ)| ≤
          3 * (tau (X - n)) ^ 2 * Real.log X := by
        have ha1 := (abs_add_le (vonMangoldt (X - n) - WeightedPan.low (X - n) Y)
          (muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ))).trans
          (add_le_add (abs_sub _ _) hI_bd)
        rw [abs_of_nonneg vonMangoldt_nonneg] at ha1
        have hL2' : vonMangoldt (X - n) ≤ (tau (X - n)) ^ 2 * Real.log X :=
          hL2.trans (le_mul_of_one_le_left hlog_pos.le hsq1)
        have hlow' : |WeightedPan.low (X - n) Y| ≤ (tau (X - n)) ^ 2 * Real.log X :=
          hlow_bd.trans (mul_le_mul_of_nonneg_right htau_sq hlog_pos.le)
        linarith only [ha1, hL2', hlow', hI_bd]
      exact (abs_sub _ _).trans (by linarith only [hK_bd, h1])
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (sq_nonneg _)]
    calc vonMangoldt n * W (X - n) * |bad (X - n)| * _
        ≤ Real.log X * (tau (X - n)) ^ 2 * 1 * (8 * (tau (X - n)) ^ 2 * Real.log X) := by
          refine mul_le_mul
            (mul_le_mul (mul_le_mul hL1 (hW_tau _) (sq_nonneg _) hlog_pos.le)
              hbad_bd (abs_nonneg _) (by positivity))
            hcomb (abs_nonneg _) (by positivity)
      _ = 8 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by ring
  have hpow_bd : |Full_pow| ≤ 4 * scale X A := by
    have hnn : 0 ≤ Full_pow := sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (mul_nonneg vonMangoldt_nonneg (sq_nonneg _))
        (by unfold bad; split_ifs <;> norm_num)) vonMangoldt_nonneg
    rw [abs_of_nonneg hnn]
    have hpt_pow : ∀ n ∈ Icc 1 (X - 2),
        vonMangoldt n * W (X - n) * bad (X - n) * vonMangoldt (X - n) ≤
          4 * (vonMangoldt n * bad (X - n) * vonMangoldt (X - n)) := by
      intro n _
      by_cases hbv : bad (X - n) * vonMangoldt (X - n) = 0
      · have h0a : vonMangoldt n * W (X - n) * bad (X - n) * vonMangoldt (X - n) =
            vonMangoldt n * W (X - n) * (bad (X - n) * vonMangoldt (X - n)) := by ring
        have h0b : vonMangoldt n * bad (X - n) * vonMangoldt (X - n) =
            vonMangoldt n * (bad (X - n) * vonMangoldt (X - n)) := by ring
        rw [h0a, h0b, hbv]; simp
      · obtain ⟨p, k, hp, _, hpk⟩ := WeightedPan.power_support hbv
        have hW4 : W (X - n) ≤ 4 := by
          rw [← hpk]; unfold W boundedSqPresieve
          have h1 : |∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T ∧ Squarefree u), ρ X u| ≤ 2 := by
            have hsub : (p ^ k).divisors.filter (fun u => u ≤ T ∧ Squarefree u) ⊆ {1, p} := by
              intro u hu
              obtain ⟨hd, _, hsf_u⟩ := mem_filter.mp hu
              obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
              by_cases hj0 : j = 0
              · subst hj0; simp
              · by_cases hj1 : j = 1
                · subst hj1; simp
                · exfalso
                  have hp2 : p * p ∣ p ^ j := by
                    rw [← sq]; exact Nat.pow_dvd_pow p (by omega : 2 ≤ j)
                  exact Nat.Prime.ne_one hp (Nat.isUnit_iff.mp (hsf_u p hp2))
            refine (abs_sum_le_sum_abs _ _).trans ?_
            refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu => ?_).trans ?_
            · obtain ⟨hd, huT, _⟩ := mem_filter.mp hu
              exact hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, huT⟩)
            · rw [nsmul_eq_mul, mul_one]
              have hc2 : ((p ^ k).divisors.filter (fun u => u ≤ T ∧ Squarefree u)).card ≤ 2 :=
                (card_le_card hsub).trans (card_insert_le 1 {p})
              exact_mod_cast hc2
          have heq_sf : (∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T), ρ X u) =
              ∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T ∧ Squarefree u), ρ X u := by
            simp only [sum_filter]
            refine sum_congr rfl fun u _ => ?_
            by_cases h1' : u ≤ T
            · by_cases hsf' : Squarefree u
              · simp [h1', hsf']
              · simp [h1', hsf', hρ_sf u hsf']
            · simp [h1']
          rw [heq_sf, ← sq_abs]
          calc |∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T ∧ Squarefree u), ρ X u| ^ 2
              ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = 4 := by norm_num
        have hfac : 0 ≤ vonMangoldt n * bad (X - n) * vonMangoldt (X - n) :=
          mul_nonneg (mul_nonneg vonMangoldt_nonneg (by unfold bad; split_ifs <;> norm_num))
            vonMangoldt_nonneg
        nlinarith only [hW4, hfac]
    have hpow_le : Full_pow ≤ 4 * WeightedPan.powers X := by
      dsimp only [Full_pow, WeightedPan.powers]
      rw [mul_sum]; exact sum_le_sum hpt_pow
    have hpow_sc : WeightedPan.powers X ≤ scale X A := by
      have h0 : 0 ≤ WeightedPan.powers X := sum_nonneg fun n _ =>
        mul_nonneg (mul_nonneg vonMangoldt_nonneg (by unfold bad; split_ifs <;> norm_num))
          vonMangoldt_nonneg
      have hab := SquareTransfer.power_abs (by omega : 1 ≤ X)
      rw [abs_of_nonneg h0] at hab
      have hsc0 := (small_costs hl (Nat.zero_le _)).2.1
      simp only [Nat.cast_zero, zero_mul, add_zero] at hsc0
      exact hab.trans (hsc0.trans hcost)
    linarith only [hpow_le, hpow_sc]
  have hZ_tail_sc : P272 * (X : ℝ) * (Real.log X) ^ 274 / ((Z₀ : ℝ) + 1) ≤
      P272 * scale X A := by
    have hZ_hi : (Real.log X) ^ (A + 280) ≤ (Z₀ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hLA280 := Real.rpow_pos_of_pos hlog_pos (A + 280)
    have hLA := Real.rpow_pos_of_pos hlog_pos A
    calc P272 * (X : ℝ) * (Real.log X) ^ 274 / ((Z₀ : ℝ) + 1)
        ≤ P272 * (X : ℝ) * (Real.log X) ^ 274 / (Real.log X) ^ (A + 280) :=
          div_le_div_of_nonneg_left (by positivity) hLA280 hZ_hi
      _ ≤ P272 * scale X A := by
          unfold scale
          have hsp : (Real.log X) ^ (A + 280) = (Real.log X) ^ A * (Real.log X) ^ 280 := by
            rw [show A + 280 = A + ((280 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_add hlog_pos, Real.rpow_natCast]
          rw [hsp]
          have h274 : (Real.log X) ^ 274 ≤ (Real.log X) ^ 280 := by
            calc (Real.log X) ^ 274 = (Real.log X) ^ 274 * 1 := (mul_one _).symm
              _ ≤ (Real.log X) ^ 274 * (Real.log X) ^ 6 :=
                  mul_le_mul_of_nonneg_left (one_le_pow₀ hl) (by positivity)
              _ = (Real.log X) ^ 280 := by ring
          have hL280 : 0 < (Real.log X) ^ 280 := pow_pos hlog_pos 280
          rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hLA hL280) hLA]
          have hpos_pre : 0 ≤ P272 * (X : ℝ) * (Real.log X) ^ A := by positivity
          nlinarith only [h274, hpos_pre]
  have hlow_full_bd : |Full_low| ≤
      (P272 + C_low_main + C_cs + 2 * P32) * scale X A := by
    have hsplit_a : Full_low =
        (-∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
            vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y) +
        (-∑ a₀ ∈ Icc (Z₀ + 1) X, (moebius a₀ : ℝ) *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
            vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y) := by
      have hIcc : Icc 2 X = Icc 2 Z₀ ∪ Icc (Z₀ + 1) X := by
        ext a₀; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 2 Z₀) (Icc (Z₀ + 1) X) :=
        disjoint_left.mpr fun a₀ h1 h2 => by
          have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
      rw [← neg_add, ← sum_union hdisj, ← hIcc]
      dsimp only [Full_low]
      have h1 : (∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * W (X - n) * bad (X - n) * WeightedPan.low (X - n) Y) =
          -∑ n ∈ Icc 1 (X - 2), ∑ a₀ ∈ Icc 2 X,
            if a₀ ^ 2 ∣ X - n then
              (moebius a₀ : ℝ) * (vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y)
            else 0 := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨_, hn2⟩ := mem_Icc.mp hn
        unfold bad
        rw [SquareFactors.nonsquare_indicator (by omega : 0 < X - n) (Nat.sub_le X n)]
        simp only [mul_neg, neg_mul, neg_neg, mul_sum, sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]
        congr 1
        refine sum_congr rfl fun a₀ _ => by split_ifs <;> ring
      rw [h1, sum_comm]
      congr 1; refine sum_congr rfl fun a₀ _ => ?_
      rw [sum_filter, mul_sum]; refine sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hsplit_a]
    have htail_low : |-∑ a₀ ∈ Icc (Z₀ + 1) X, (moebius a₀ : ℝ) *
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
          vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y| ≤
        P272 * scale X A := by
      rw [abs_neg]
      refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hZ_tail_sc
      refine (sum_le_sum fun a₀ _ => ?_).trans
        (htail_lem hl hZ_X
          (fun n => vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y) fun n hn => ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
      · obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
        have hm1 : 1 ≤ X - n := by omega
        have htau1 : (1 : ℝ) ≤ tau (X - n) := by
          unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have hL1 : vonMangoldt n ≤ Real.log X :=
          vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
        rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (sq_nonneg _)]
        calc vonMangoldt n * W (X - n) * |WeightedPan.low (X - n) Y|
            ≤ Real.log X * (tau (X - n)) ^ 2 * (tau (X - n) * Real.log X) :=
              mul_le_mul (mul_le_mul hL1 (hW_tau _) (sq_nonneg _) hlog_pos.le)
                (hlow_abs _ hm1 (Nat.sub_le X n)) (abs_nonneg _) (by positivity)
          _ ≤ (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by
              have h34 : (tau (X - n)) ^ 3 ≤ (tau (X - n)) ^ 4 :=
                pow_le_pow_right₀ htau1 (by omega)
              have hL2_nn : 0 ≤ (Real.log X) ^ 2 := sq_nonneg (Real.log X)
              have heq_l : Real.log X * (tau (X - n)) ^ 2 * (tau (X - n) * Real.log X) =
                  (Real.log X) ^ 2 * (tau (X - n)) ^ 3 := by ring
              rw [heq_l]
              exact mul_le_mul_of_nonneg_left h34 hL2_nn
    have hfub_low : (∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
          vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y) =
        ∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1 := by
      calc (∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
                vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y)
          = ∑ a₀ ∈ Icc 2 Z₀, ∑ n ∈ Icc 1 (X - 2), ∑ r ∈ Icc 1 (T * T), ∑ d ∈ Icc 2 Y,
              if (d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n then
                selbergLambda T (ρ X) r * ((moebius a₀ : ℝ) * (weight d * vonMangoldt n))
              else 0 := by
            refine sum_congr rfl fun a₀ _ => ?_
            rw [sum_filter, mul_sum]
            refine sum_congr rfl fun n hn => ?_
            obtain ⟨_, hn2⟩ := mem_Icc.mp hn
            have hm0 : 0 < X - n := by omega
            by_cases ha2 : a₀ ^ 2 ∣ X - n
            · rw [if_pos ha2]; dsimp only [W]
              rw [presieve_divisor_expansion hm0 (ρ X)]
              have hset_r : (X - n).divisors.filter (fun r => r ≤ T * T) =
                  (Icc 1 (T * T)).filter (fun r => r ∣ X - n) := by
                ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
                exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                       fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
              rw [hset_r, sum_filter]; unfold WeightedPan.low
              simp only [mul_sum, sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
              by_cases hr : r ∣ X - n <;> by_cases hd : d ∣ X - n <;> simp [ha2, hr, hd]
              ring
            · rw [if_neg ha2, mul_zero]; symm
              exact sum_eq_zero fun r _ => sum_eq_zero fun d _ => by simp [ha2]
        _ = ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 2 Z₀, ∑ d ∈ Icc 2 Y, ∑ n ∈ Icc 1 (X - 2),
              if (d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n then
                selbergLambda T (ρ X) r * ((moebius a₀ : ℝ) * (weight d * vonMangoldt n))
              else 0 := by
            rw [sum_comm]
            conv_lhs => arg 2; ext n; rw [sum_comm]
            rw [sum_comm]
            refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun a₀ _ => sum_comm
        _ = _ := by
            simp only [mul_sum]
            refine sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d _ => ?_
            unfold prog
            simp only [sum_filter, mul_sum]
            refine sum_congr rfl fun n hn => ?_
            have hnX : n ≤ X := (mem_Icc.mp hn).2.trans (Nat.sub_le X 2)
            have hiff : ((d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n) ↔
                Nat.ModEq (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) n X := by
              rw [Nat.modEq_iff_dvd' hnX, Nat.lcm_dvd_iff, Nat.lcm_dvd_iff]
            by_cases hc : (d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n
            · rw [if_pos hc, if_pos (hiff.mp hc)]
            · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero, mul_zero, mul_zero]
    have hhead_low : |-∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
          vonMangoldt n * W (X - n) * WeightedPan.low (X - n) Y| ≤
        (C_low_main + C_cs + 2 * P32) * scale X A := by
      rw [abs_neg, hfub_low]
      have hsp : (∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1) =
          ((X : ℝ) * ∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) +
          (∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 2 Y, weight d *
                (prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1 -
                  (X : ℝ) * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d _ => by ring
      rw [hsp]
      have hm_low : |(X : ℝ) * ∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
          C_low_main * scale X A := by
        rw [abs_mul, abs_of_pos hXp]
        have hper_ra : ∀ r ∈ Icc 1 (T * T), ∀ a₀ ∈ Icc 2 Z₀,
            |selbergLambda T (ρ X) r * ((moebius a₀ : ℝ) *
              ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
              (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
                ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹) := by
          intro r hr a₀ ha₀
          obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
          obtain ⟨ha₀2, ha₀Z⟩ := mem_Icc.mp ha₀
          have hrhs_ra_nn : 0 ≤ (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
              ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹) :=
            mul_nonneg (mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity)))
              (mul_nonneg (tau_nonneg a₀) (by positivity))
          by_cases hsfr : Squarefree r
          · by_cases hcopr : Nat.Coprime r X
            · by_cases hsfa : Squarefree a₀
              · let R := Nat.lcm r a₀
                have hR2 : 2 ≤ R := ha₀2.trans (Nat.le_of_dvd (Nat.lcm_pos hr1 (by omega)) (Nat.dvd_lcm_right r a₀))
                have hR_le : R ≤ T * T * Z₀ :=
                  (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
                have hRX : R ≤ X := by
                  have hY1 : 1 ≤ Y := hU1.trans hU_le_Y
                  have h1 : T * T * Z₀ ≤ Y * (T * T) * (Z₀ ^ 2) := by
                    calc T * T * Z₀ = 1 * (T * T) * (Z₀ * 1) := by ring
                      _ ≤ Y * (T * T) * (Z₀ * Z₀) :=
                          Nat.mul_le_mul (Nat.mul_le_mul_right _ hY1)
                            (Nat.mul_le_mul_left Z₀ (by omega : 1 ≤ Z₀))
                      _ = Y * (T * T) * (Z₀ ^ 2) := by rw [sq]
                  exact hR_le.trans (h1.trans hQY_X)
                have hYR_lo : root X (η / 2) ≤ ((Y / R : ℕ) : ℝ) := by
                  have hVR : V / (T * T * Z₀) ≤ Y / R :=
                    (Nat.div_le_div_left hR_le (Nat.lcm_pos hr1 (by omega))).trans'
                      (Nat.div_le_div_right hV_le_Y)
                  exact hVTZ.trans (by exact_mod_cast hVR)
                have hYR1 : 1 ≤ Y / R := by
                  have : (1 : ℝ) ≤ ((Y / R : ℕ) : ℝ) :=
                    (Real.one_le_rpow h1X (by positivity)).trans hYR_lo
                  exact_mod_cast this
                have hd_eq : (∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) =
                    (a₀ : ℝ)⁻¹ * ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d R) := by
                  rw [mul_sum]
                  refine sum_congr rfl fun d _ => ?_
                  by_cases hsfd : Squarefree d
                  · rw [localFactor_lcm_sq_squarefree hsfd hsfr hsfa]; ring
                  · unfold weight; simp [moebius_eq_zero_of_not_squarefree hsfd]
                rw [hd_eq]
                have hhz := higher_zero_annihilation (X := X) (Y := Y) (r := R)
                  (ε := M₁ / (Real.log X) ^ (2 * A + 320)) hR2 hRX hYX hYR1 (fun t ht => by
                    obtain ⟨ht_lo, ht_hi⟩ := mem_Icc.mp ht
                    have hRX_pos : 0 < R * X := Nat.mul_pos (by omega) (by omega)
                    have hRX_3 : R * X ≤ X ^ 3 := by
                      calc R * X ≤ X * X := Nat.mul_le_mul_right X hRX
                        _ ≤ X * X * X := Nat.le_mul_of_pos_right _ (by omega)
                        _ = X ^ 3 := by ring
                    exact (hp1 (R * X) t hRX_pos hRX_3
                      (hYR_lo.trans (by exact_mod_cast ht_lo)) (ht_hi.trans hYX)).trans
                      (div_le_div_of_nonneg_left hM₁ (Real.rpow_pos_of_pos hlog_pos _)
                        (Real.rpow_le_rpow_of_exponent_le hl (by linarith))))
                have hlam := selbergLambda_abs_le_tau_sq T (ρ X) zero_le_one hρ_bd hr1
                rw [one_pow, one_mul] at hlam
                have hmu_a : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                have htauR : tau R ≤ tau r * tau a₀ := by
                  have hdiv_ra : R.divisors ⊆ (r * a₀).divisors := fun u hu => by
                    rw [Nat.mem_divisors] at hu ⊢
                    exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 (by omega)).ne'⟩
                  exact (show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_ra).trans
                    (VaughanDivisors.submul r a₀)
                have hlocR : localFactor X R ≤ (r.totient : ℝ)⁻¹ := by
                  unfold localFactor
                  split_ifs
                  · refine inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr hr1) ?_
                    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
                      (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_left r a₀))
                  · positivity
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a₀ : ℝ)⁻¹)]
                calc |selbergLambda T (ρ X) r| * (|(moebius a₀ : ℝ)| *
                        ((a₀ : ℝ)⁻¹ * |∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d R)|))
                    ≤ (tau r) ^ 2 * (1 * ((a₀ : ℝ)⁻¹ *
                        (3 * (M₁ / (Real.log X) ^ (2 * A + 320)) * Real.log X *
                          (tau r * tau a₀) * (r.totient : ℝ)⁻¹))) := by
                      have h3M_nn : 0 ≤ 3 * (M₁ / (Real.log X) ^ (2 * A + 320)) * Real.log X := by positivity
                      have hta_nn : 0 ≤ tau r * tau a₀ := mul_nonneg (tau_nonneg r) (tau_nonneg a₀)
                      refine mul_le_mul hlam
                        (mul_le_mul hmu_a (mul_le_mul_of_nonneg_left
                          (hhz.trans (mul_le_mul (mul_le_mul_of_nonneg_left htauR h3M_nn)
                            hlocR (ProgressionBridge.local_unit (by omega)).1
                            (mul_nonneg h3M_nn hta_nn)))
                          (by positivity)) (by positivity) zero_le_one)
                        (by positivity) (sq_nonneg _)
                  _ = _ := by ring
              · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, mul_zero, abs_zero]
                exact hrhs_ra_nn
            · rw [selbergLambda_zero_of_not_coprime T X (ρ X) hρ_cop hcopr, zero_mul, abs_zero]
              exact hrhs_ra_nn
          · rw [selbergLambda_zero_of_not_squarefree T (ρ X) hρ_sf hsfr, zero_mul, abs_zero]
            exact hrhs_ra_nn
        have hHX : H X ≤ 2 * Real.log X := by unfold H; linarith
        have hr_sum : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹) ≤
            3 * (2 : ℝ) ^ 8 * (Real.log X) ^ 9 := by
          calc (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹)
              ≤ ∑ r ∈ Icc 1 X, 3 * Real.log X * ((tau r) ^ 3 * (r : ℝ)⁻¹) := by
                refine (sum_le_sum fun r hr => ?_).trans
                  (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
                    (fun r _ _ => mul_nonneg (by positivity)
                      (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity))))
                obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
                calc (tau r) ^ 3 * (r.totient : ℝ)⁻¹
                    ≤ (tau r) ^ 3 * (3 * Real.log X * (r : ℝ)⁻¹) :=
                      mul_le_mul_of_nonneg_left
                        (BVArithmetic.reciprocal hl hr1 (hrTT.trans hTT_X))
                        (pow_nonneg (tau_nonneg r) 3)
                  _ = _ := by ring
            _ = 3 * Real.log X * ∑ r ∈ Icc 1 X, (tau r) ^ 3 * (r : ℝ)⁻¹ := by rw [← mul_sum]
            _ ≤ 3 * Real.log X * (2 * Real.log X) ^ 8 :=
                mul_le_mul_of_nonneg_left
                  ((tau_pow_inv_sum 3 X).trans (pow_le_pow_left₀ (hpos X) hHX 8)) (by positivity)
            _ = _ := by ring
        have ha_sum : (∑ a₀ ∈ Icc 2 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤ (2 * Real.log X) ^ 2 := by
          refine (sum_le_sum_of_subset_of_nonneg
            (Icc_subset_Icc (by omega : 1 ≤ 2) hZ_X)
            (fun a₀ _ _ => mul_nonneg (tau_nonneg a₀) (by positivity))).trans ?_
          simpa using (tau_pow_inv_sum 1 X).trans (pow_le_pow_left₀ (hpos X) hHX 2)
        have htot_ra : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
            C_low_main / (Real.log X) ^ A := by
          have h1 : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
              ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
                ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
              (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
                (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹) *
                (∑ a₀ ∈ Icc 2 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            have hrew : ∀ r ∈ Icc 1 (T * T),
                |selbergLambda T (ρ X) r * ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
                  ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
                (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
                  ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) *
                  (∑ a₀ ∈ Icc 2 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
              intro r hr
              rw [mul_sum]
              refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a₀ ha₀ => hper_ra r hr a₀ ha₀)).trans ?_
              rw [← mul_sum]
            refine (sum_le_sum hrew).trans ?_
            rw [← sum_mul, ← mul_sum]
          refine h1.trans ?_
          have h2 : (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
              (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹) *
              (∑ a₀ ∈ Icc 2 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤
              (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
                (3 * (2 : ℝ) ^ 8 * (Real.log X) ^ 9) * ((2 * Real.log X) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_sum (by positivity)) ha_sum
              (sum_nonneg fun a₀ _ => mul_nonneg (tau_nonneg a₀) (by positivity)) (by positivity)
          refine h2.trans ?_
          dsimp [C_low_main]
          have hLA := Real.rpow_pos_of_pos hlog_pos A
          have hLB := Real.rpow_pos_of_pos hlog_pos (2 * A + 320)
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hLB hLA]
          have hpow12 : (Real.log X) ^ 12 * (Real.log X) ^ A ≤ (Real.log X) ^ (2 * A + 320) := by
            rw [← Real.rpow_natCast (Real.log X) 12, ← Real.rpow_add hlog_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
          calc 3 * M₁ * Real.log X * (3 * (2 : ℝ) ^ 8 * (Real.log X) ^ 9) * (2 * Real.log X) ^ 2 *
                  (Real.log X) ^ A
              = 9 * (2 : ℝ) ^ 10 * M₁ * ((Real.log X) ^ 12 * (Real.log X) ^ A) := by ring
            _ ≤ 9 * (2 : ℝ) ^ 10 * M₁ * (Real.log X) ^ (2 * A + 320) :=
                mul_le_mul_of_nonneg_left hpow12 (by positivity)
        calc (X : ℝ) * |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
                ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
                  ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))|
            ≤ (X : ℝ) * (C_low_main / (Real.log X) ^ A) :=
              mul_le_mul_of_nonneg_left htot_ra hXp.le
          _ = C_low_main * scale X A := by unfold scale; ring
      have herr_low : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 2 Y, weight d *
              (prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1 -
                (X : ℝ) * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
          (C_cs + 2 * P32) * scale X A := by
        let Q := Y * (T * T) * (Z₀ ^ 2)
        let g (q : ℕ) : ℝ := Real.log X * (minProgErr X q + (Real.log X) ^ 2 + 2)
        have hg_nn : ∀ q ∈ Icc 1 Q, 0 ≤ g q := fun q _ =>
          mul_nonneg hlog_pos.le (add_nonneg (add_nonneg (minProgErr_nonneg hl q) (sq_nonneg _)) (by norm_num))
        have hstep1 : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 2 Y, weight d *
                (prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1 -
                  (X : ℝ) * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
            ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * g q := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun r hr => ?_).trans (quint_lcm_sum_le g hg_nn)
          rw [abs_mul]
          have hlam_le : |selbergLambda T (ρ X) r| ≤
              ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ) := by
            unfold selbergLambda
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
            obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
            rw [abs_mul]; exact mul_le_one₀ (hρ_bd p.1 h1) (abs_nonneg _) (hρ_bd p.2 h2)
          have had_le : |∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 2 Y, weight d *
                (prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1 -
                  (X : ℝ) * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
              ∑ a₀ ∈ Icc 2 Z₀, ∑ d ∈ Icc 1 Y,
                tau d * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a₀ ha₀ => ?_)
            rw [abs_mul]
            have hmu_a : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            refine (mul_le_of_le_one_left (abs_nonneg _) hmu_a).trans ?_
            refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)).trans
              (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
                (fun d hd _ => mul_nonneg (tau_nonneg d) (hg_nn _ ?_)))
            · obtain ⟨hd2, hdY⟩ := mem_Icc.mp hd
              obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
              obtain ⟨ha02, ha0Z⟩ := mem_Icc.mp ha₀
              have hq1 : 1 ≤ Nat.lcm (Nat.lcm d r) (a₀ ^ 2) :=
                Nat.lcm_pos (Nat.lcm_pos (by omega) hr1) (pow_pos (by omega) 2)
              have hqX : Nat.lcm (Nat.lcm d r) (a₀ ^ 2) ≤ X :=
                ((Nat.div_le_self _ _).trans (Nat.mul_le_mul
                  ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hdY hrTT))
                  (Nat.pow_le_pow_left ha0Z 2))).trans hQY_X
              have htau1 : (1 : ℝ) ≤ tau d := by
                unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
              rw [abs_mul]
              have hw_bd : |weight d| ≤ tau d * Real.log X :=
                (BadModulus.weight_bound (by omega : 1 ≤ d) (hdY.trans hYX)).trans
                  (le_mul_of_one_le_left hlog_pos.le htau1)
              calc |weight d| * |prog X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) 1 -
                      (X : ℝ) * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))|
                  ≤ (tau d * Real.log X) *
                      (minProgErr X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) + (Real.log X) ^ 2 + 2) :=
                    mul_le_mul hw_bd (prog_one_approx he hl hq1 hqX)
                      (abs_nonneg _) (by positivity)
                _ = tau d * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) := by dsimp [g]; ring
            · obtain ⟨hd1, hdY⟩ := mem_Icc.mp hd
              obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
              obtain ⟨ha02, ha0Z⟩ := mem_Icc.mp ha₀
              exact mem_Icc.mpr ⟨Nat.lcm_pos (Nat.lcm_pos hd1 hr1) (pow_pos (by omega) 2),
                (Nat.div_le_self _ _).trans (Nat.mul_le_mul
                  ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hdY hrTT))
                  (Nat.pow_le_pow_left ha0Z 2))⟩
          calc |selbergLambda T (ρ X) r| * _
              ≤ (∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ)) *
                  (∑ a₀ ∈ Icc 2 Z₀, ∑ d ∈ Icc 1 Y, tau d * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) :=
                mul_le_mul hlam_le had_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
            _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
        refine hstep1.trans ?_
        have hsplit_g : (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * g q) ≤
            Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) +
              3 * (Real.log X) ^ 3 * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun q _ => ?_
          dsimp [g]
          have h1sq : (1 : ℝ) ≤ (Real.log X) ^ 2 := one_le_pow₀ hl
          have htau_L : 0 ≤ (tau q) ^ 5 * Real.log X :=
            mul_nonneg (pow_nonneg (tau_nonneg q) 5) hlog_pos.le
          have hdiff : Real.log X * ((tau q) ^ 5 * minProgErr X q) +
                3 * (Real.log X) ^ 3 * (tau q) ^ 5 -
              (tau q) ^ 5 * (Real.log X * (minProgErr X q + (Real.log X) ^ 2 + 2)) =
              ((tau q) ^ 5 * Real.log X) * (2 * ((Real.log X) ^ 2 - 1)) := by ring
          nlinarith only [h1sq, htau_L, hdiff]
        refine hsplit_g.trans ?_
        have herr1 : Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ≤
            C_cs * scale X A := by
          have hbv_Q : (∑ q ∈ Icc 1 Q, oddFamily X q) ≤ B_bv * scale X (2 * A + 1040) := by
            refine hbv_X Q ?_
            dsimp only [Q]
            rwa [show 2 * A + 1040 + 8 = 2 * A + 1048 by ring]
          have hcs := htau5_cs hl hQY_X
          have hsum_nn : 0 ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q :=
            sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nonneg q) 5) (minProgErr_nonneg hl q)
          have hsq_le : (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2 ≤
              (C_cs * scale X A) ^ 2 := by
            have hLA := Real.rpow_pos_of_pos hlog_pos A
            have hpow : (Real.log X) ^ (2 * A + 1040) =
                ((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 1040 := by
              rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, mul_comm A 2,
                show 2 * A + 1040 = 2 * A + ((1040 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_add hlog_pos, Real.rpow_natCast]
            calc (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2
                = (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2 := by ring
              _ ≤ (Real.log X) ^ 2 * (K5 * (X : ℝ) * (Real.log X) ^ 1025 *
                    (B_bv * scale X (2 * A + 1040))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  exact hcs.trans (mul_le_mul_of_nonneg_left hbv_Q (by positivity))
              _ ≤ (C_cs * scale X A) ^ 2 := by
                  dsimp [C_cs]; rw [mul_pow, Real.sq_sqrt (by positivity)]
                  unfold scale; rw [hpow, div_pow]
                  have h1040 : (Real.log X) ^ 1040 =
                      (Real.log X) ^ 2 * (Real.log X) ^ 1025 * (Real.log X) ^ 13 := by
                    rw [← pow_add, ← pow_add]
                  have h1 : (1 : ℝ) ≤ (Real.log X) ^ 13 := one_le_pow₀ hl
                  have hLA2 : 0 < ((Real.log X) ^ A) ^ 2 := sq_pos_of_pos hLA
                  have hL1040 : 0 < (Real.log X) ^ 1040 := pow_pos hlog_pos 1040
                  simp only [mul_div_assoc']
                  rw [div_le_div_iff₀ (mul_pos hLA2 hL1040) hLA2, h1040]
                  have hrew_l : (Real.log X) ^ 2 *
                      (K5 * (X : ℝ) * (Real.log X) ^ 1025 * (B_bv * (X : ℝ))) *
                      ((Real.log X) ^ A) ^ 2 =
                      (K5 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2 *
                        ((Real.log X) ^ 2 * (Real.log X) ^ 1025)) * 1 := by
                    generalize (Real.log X) ^ 1025 = L1025; ring
                  have hrew_r : K5 * B_bv * (X : ℝ) ^ 2 *
                      (((Real.log X) ^ A) ^ 2 *
                        ((Real.log X) ^ 2 * (Real.log X) ^ 1025 * (Real.log X) ^ 13)) =
                      (K5 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2 *
                        ((Real.log X) ^ 2 * (Real.log X) ^ 1025)) * (Real.log X) ^ 13 := by
                    generalize (Real.log X) ^ 1025 = L1025; ring
                  rw [hrew_l, hrew_r]
                  exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hrhs_nn : 0 ≤ C_cs * scale X A := by dsimp [C_cs]; unfold scale; positivity
          rw [← Real.sqrt_sq (mul_nonneg hlog_pos.le hsum_nn), ← Real.sqrt_sq hrhs_nn]
          exact Real.sqrt_le_sqrt hsq_le
        have herr2 : 3 * (Real.log X) ^ 3 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5) ≤
            2 * P32 * scale X A := by
          have hHQ : H Q ≤ 2 * Real.log X := (hmono hQY_X).trans (by unfold H; linarith)
          calc 3 * (Real.log X) ^ 3 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5)
              ≤ 3 * (Real.log X) ^ 3 * ((Q : ℝ) * (H Q) ^ 32) :=
                mul_le_mul_of_nonneg_left (tau_pow_sum 5 Q) (by positivity)
            _ ≤ 3 * (Real.log X) ^ 3 * ((Nat.sqrt X : ℝ) * (2 * Real.log X) ^ 32) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (by exact_mod_cast hQY_nsqrt) (pow_le_pow_left₀ (hpos Q) hHQ 32)
                    (pow_nonneg (hpos Q) 32) (Nat.cast_nonneg _)) (by positivity)
            _ = 3 * P32 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 35 := by
                rw [hP32_pow (Real.log X)]; ring
            _ ≤ 2 * P32 * (minorCost X * (Real.log X) ^ 35) := by
                unfold minorCost
                have hrew : 2 * P32 * (16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 35) =
                    32 * P32 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 37 := by ring
                rw [hrew]
                have h35 : (Real.log X) ^ 35 ≤ (Real.log X) ^ 37 :=
                  pow_le_pow_right₀ hl (by omega)
                have hpos_pre : 0 ≤ P32 * (Nat.sqrt X : ℝ) := by positivity
                have hL35_nn : 0 ≤ (Real.log X) ^ 35 := pow_nonneg hlog_pos.le 35
                nlinarith only [h35, hpos_pre, hL35_nn]
            _ ≤ 2 * P32 * (scale X (A + 35) * (Real.log X) ^ 35) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcost35 (by positivity)) (by positivity)
            _ = 2 * P32 * scale X A := by
                unfold scale
                have hLA := Real.rpow_pos_of_pos hlog_pos A
                rw [show A + 35 = A + ((35 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_add hlog_pos, Real.rpow_natCast]
                field_simp [hlog_pos.ne', hLA.ne']; ring
        exact (add_le_add herr1 herr2).trans_eq (by ring)
      exact (abs_add_le _ _).trans ((add_le_add hm_low herr_low).trans_eq (by ring))
    exact (abs_add_le _ _).trans ((add_le_add hhead_low htail_low).trans_eq (by ring))
  have hI_full_bd : |Full_I| ≤
      (P272 + C_I_main + C_cs + P32) * scale X A := by
    have hsplit_a : Full_I =
        (∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
            vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ)) +
        (∑ a₀ ∈ Icc (Z₀ + 1) X, (moebius a₀ : ℝ) *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
            vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ)) := by
      have hIcc : Icc 2 X = Icc 2 Z₀ ∪ Icc (Z₀ + 1) X := by
        ext a₀; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 2 Z₀) (Icc (Z₀ + 1) X) :=
        disjoint_left.mpr fun a₀ h1 h2 => by
          have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
      rw [← sum_union hdisj, ← hIcc]
      dsimp only [Full_I]
      have h1 : (∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * W (X - n) * bad (X - n) * muTypeI U V (X - n) *
            Real.log ((X - n : ℕ) : ℝ)) =
          ∑ n ∈ Icc 1 (X - 2), ∑ a₀ ∈ Icc 2 X,
            if a₀ ^ 2 ∣ X - n then
              (moebius a₀ : ℝ) *
                (vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ))
            else 0 := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨_, hn2⟩ := mem_Icc.mp hn
        unfold bad
        rw [SquareFactors.nonsquare_indicator (by omega : 0 < X - n) (Nat.sub_le X n)]
        simp only [mul_neg, neg_mul, neg_neg, mul_sum, sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun a₀ _ => by split_ifs <;> ring
      rw [h1, sum_comm]
      refine sum_congr rfl fun a₀ _ => ?_
      rw [sum_filter, mul_sum]; refine sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hsplit_a]
    have htail_I : |∑ a₀ ∈ Icc (Z₀ + 1) X, (moebius a₀ : ℝ) *
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
          vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ)| ≤
        P272 * scale X A := by
      refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hZ_tail_sc
      refine (sum_le_sum fun a₀ _ => ?_).trans
        (htail_lem hl hZ_X
          (fun n => vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ))
          fun n hn => ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
      · obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
        have hm1 : 1 ≤ X - n := by omega
        have hL1 : vonMangoldt n ≤ Real.log X :=
          vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
        have hL2 : Real.log ((X - n : ℕ) : ℝ) ≤ Real.log X :=
          Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast Nat.sub_le X n)
        have hL2_nn : 0 ≤ Real.log ((X - n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg vonMangoldt_nonneg,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg hL2_nn]
        calc vonMangoldt n * W (X - n) * |muTypeI U V (X - n)| * Real.log ((X - n : ℕ) : ℝ)
            ≤ Real.log X * (tau (X - n)) ^ 2 * (tau (X - n)) ^ 2 * Real.log X :=
              mul_le_mul (mul_le_mul (mul_le_mul hL1 (hW_tau _) (sq_nonneg _) hlog_pos.le)
                (hmuI_abs _) (abs_nonneg _) (by positivity)) hL2 hL2_nn (by positivity)
          _ = (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by ring
    have hfub_I : (∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
          vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ)) =
        ∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
              weightedProg X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) := by
      calc (∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
                vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ))
          = ∑ a₀ ∈ Icc 2 Z₀, ∑ n ∈ Icc 1 (X - 2), ∑ r ∈ Icc 1 (T * T), ∑ d ∈ Icc 1 (U * V),
              if (d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n then
                selbergLambda T (ρ X) r * ((moebius a₀ : ℝ) *
                  (gammaUV U V d * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))))
              else 0 := by
            refine sum_congr rfl fun a₀ _ => ?_
            rw [sum_filter, mul_sum]
            refine sum_congr rfl fun n hn => ?_
            obtain ⟨_, hn2⟩ := mem_Icc.mp hn
            have hm0 : 0 < X - n := by omega
            by_cases ha2 : a₀ ^ 2 ∣ X - n
            · rw [if_pos ha2]; dsimp only [W]; unfold muTypeI
              rw [neg_neg, presieve_divisor_expansion hm0 (ρ X)]
              have hset_r : (X - n).divisors.filter (fun r => r ≤ T * T) =
                  (Icc 1 (T * T)).filter (fun r => r ∣ X - n) := by
                ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
                exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                       fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
              have hset_d : (X - n).divisors.filter (fun d => d ≤ U * V) =
                  (Icc 1 (U * V)).filter (fun d => d ∣ X - n) := by
                ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
                exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                       fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
              rw [hset_r, hset_d, sum_filter, sum_filter]
              simp only [mul_sum, sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
              by_cases hr : r ∣ X - n <;> by_cases hd : d ∣ X - n <;> simp [ha2, hr, hd]
              ring
            · rw [if_neg ha2, mul_zero]; symm
              exact sum_eq_zero fun r _ => sum_eq_zero fun d _ => by simp [ha2]
        _ = ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 2 Z₀, ∑ d ∈ Icc 1 (U * V), ∑ n ∈ Icc 1 (X - 2),
              if (d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n then
                selbergLambda T (ρ X) r * ((moebius a₀ : ℝ) *
                  (gammaUV U V d * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))))
              else 0 := by
            rw [sum_comm]
            conv_lhs => arg 2; ext n; rw [sum_comm]
            rw [sum_comm]
            refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun a₀ _ => sum_comm
        _ = _ := by
            simp only [mul_sum]
            refine sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d _ => ?_
            unfold weightedProg
            simp only [sum_filter, mul_sum]
            refine sum_congr rfl fun n hn => ?_
            have hnX : n ≤ X := (mem_Icc.mp hn).2.trans (Nat.sub_le X 2)
            have hiff : ((d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n) ↔
                Nat.ModEq (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) n X := by
              rw [Nat.modEq_iff_dvd' hnX, Nat.lcm_dvd_iff, Nat.lcm_dvd_iff]
            by_cases hc : (d ∣ X - n ∧ r ∣ X - n) ∧ a₀ ^ 2 ∣ X - n
            · rw [if_pos hc, if_pos (hiff.mp hc)]
            · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), mul_zero, mul_zero, mul_zero]
    have hhead_I : |∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => a₀ ^ 2 ∣ X - n),
          vonMangoldt n * W (X - n) * (-muTypeI U V (X - n)) * Real.log ((X - n : ℕ) : ℝ)| ≤
        (C_I_main + C_cs + P32) * scale X A := by
      rw [hfub_I]
      have hsp : (∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
              weightedProg X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) =
          (logMainTerm X * ∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) +
          (∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                (weightedProg X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) -
                  logMainTerm X * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d _ => by ring
      rw [hsp]
      have htriv_plain : ∀ (m₀ w : ℕ), w ≤ X → |plain m₀ w| ≤ 6 * (Real.log X) ^ 2 := by
        intro m₀ w hw
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ b ∈ (Icc 1 w).filter (fun b => Nat.Coprime b m₀),
                |(moebius b : ℝ) / (b.totient : ℝ)|)
            ≤ ∑ b ∈ Icc 1 X, (3 * Real.log X * (b : ℝ)⁻¹) := by
              refine (sum_le_sum fun b hb => ?_).trans
                (sum_le_sum_of_subset_of_nonneg
                  ((filter_subset _ _).trans (Icc_subset_Icc le_rfl hw)) (fun _ _ _ => by positivity))
              obtain ⟨hb1, hbw⟩ := mem_Icc.mp (mem_filter.mp hb).1
              have hm : |(moebius b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hbt : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb1
              rw [abs_div, abs_of_pos hbt, div_eq_mul_inv]
              calc |(moebius b : ℝ)| * (b.totient : ℝ)⁻¹
                  ≤ 1 * (3 * Real.log X * (b : ℝ)⁻¹) :=
                    mul_le_mul hm (BVArithmetic.reciprocal hl hb1 (hbw.trans hw))
                      (by positivity) zero_le_one
                _ = _ := one_mul _
          _ = 3 * Real.log X * ∑ b ∈ Icc 1 X, (b : ℝ)⁻¹ := by rw [← mul_sum]
          _ ≤ 3 * Real.log X * (2 * Real.log X) :=
              mul_le_mul_of_nonneg_left
                ((DivisorTail.harmonic X).trans (by linarith only [hl])) (by positivity)
          _ = 6 * (Real.log X) ^ 2 := by ring
      have hm_I : |logMainTerm X * ∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
              localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
          C_I_main * scale X A := by
        let G₀ := ⌊root X (η / 8)⌋₊
        have hG₀_ge4 : 4 ≤ G₀ := Nat.le_floor hG4
        have hG₀_ge1 : 1 ≤ G₀ := by omega
        have hG₀_le : (G₀ : ℝ) ≤ root X (η / 8) := Nat.floor_le (by unfold root; positivity)
        have hG₀_lo : root X (η / 8) / 2 ≤ (G₀ : ℝ) := by
          have hfl := Nat.lt_floor_add_one (root X (η / 8))
          linarith [show (4 : ℝ) ≤ root X (η / 8) from hG4]
        have hUX : U ≤ X := hU_le_Y.trans hYX
        have hVX : V ≤ X := hV_le_Y.trans hYX
        have hper_ra : ∀ r ∈ Icc 1 (T * T), ∀ a₀ ∈ Icc 2 Z₀,
            |selbergLambda T (ρ X) r * ((moebius a₀ : ℝ) *
              ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
              ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) *
                ((tau r) ^ 4 * (r.totient : ℝ)⁻¹) * (tau a₀) ^ 2 := by
          intro r hr a₀ ha₀
          obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
          obtain ⟨ha₀2, ha₀Z⟩ := mem_Icc.mp ha₀
          have hrhs_ra_nn : 0 ≤ (3 * M₁ * Real.log X / (Real.log X) ^ (2 * A + 320)) *
              ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹) :=
            mul_nonneg (mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity)))
              (mul_nonneg (tau_nonneg a₀) (by positivity))
          by_cases hsfr : Squarefree r
          · by_cases hcopr : Nat.Coprime r X
            · by_cases hsfa : Squarefree a₀
              · rw [presieved_gammaUV_sq_local_identity hr1 (by omega) hsfr hsfa]
                dsimp only []
                let R := Nat.lcm r a₀
                have hR1 : 1 ≤ R := Nat.lcm_pos hr1 (by omega)
                have hR_le : R ≤ T * T * Z₀ :=
                  (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
                have hRX : R ≤ X := by
                  have hY1 : 1 ≤ Y := hU1.trans hU_le_Y
                  have h1 : T * T * Z₀ ≤ Y * (T * T) * (Z₀ ^ 2) := by
                    calc T * T * Z₀ = 1 * (T * T) * (Z₀ * 1) := by ring
                      _ ≤ Y * (T * T) * (Z₀ * Z₀) :=
                          Nat.mul_le_mul (Nat.mul_le_mul_right _ hY1)
                            (Nat.mul_le_mul_left Z₀ (by omega : 1 ≤ Z₀))
                      _ = Y * (T * T) * (Z₀ ^ 2) := by rw [sq]
                  exact hR_le.trans (h1.trans hQY_X)
                have hpair : ∀ R₁ ∈ R.divisors, ∀ R₂ ∈ R.divisors,
                    |(moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
                      ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
                      ∑ g ∈ (Icc 1 (min (U / R₁) (V / R₂))).filter
                          (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                        ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                          plain (g * (R * X)) ((U / R₁) / g) *
                          plain (g * (R * X)) ((V / R₂) / g)| ≤
                      (108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315) := by
                  intro R₁ hR₁ R₂ hR₂
                  have hR₁_pos : 0 < R₁ := Nat.pos_of_mem_divisors hR₁
                  have hR₂_pos : 0 < R₂ := Nat.pos_of_mem_divisors hR₂
                  have hR₂_le : R₂ ≤ T * T * Z₀ :=
                    (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₂).1).trans hR_le
                  have hcoeff1 : |(moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
                      ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹| ≤ 1 := by
                    have hm1 : |(moebius R₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                    have hm2 : |(moebius R₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                    have hg_le_a : (Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ) ≤ 1 := by
                      rw [div_le_one (by exact_mod_cast (show 0 < a₀ by omega))]
                      exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ a₀)
                    have hginv : (Nat.gcd R₁ R₂ : ℝ)⁻¹ ≤ 1 :=
                      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.gcd_pos_of_pos_left R₂ hR₁_pos)
                    rw [abs_mul, abs_mul, abs_mul,
                      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)),
                      abs_inv, Nat.abs_cast]
                    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ hm1 (abs_nonneg _) hm2) (by positivity) hg_le_a)
                      (by positivity) hginv
                  let M_lim := min (U / R₁) (V / R₂)
                  have hM_X : M_lim ≤ X := (min_le_left _ _).trans ((Nat.div_le_self _ _).trans hUX)
                  have hg_sum : |∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                      ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                        plain (g * (R * X)) ((U / R₁) / g) *
                        plain (g * (R * X)) ((V / R₂) / g)| ≤
                      (108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315) := by
                    refine (abs_sum_le_sum_abs _ _).trans ?_
                    have hpt_g : ∀ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                        |((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                          plain (g * (R * X)) ((U / R₁) / g) *
                          plain (g * (R * X)) ((V / R₂) / g)| ≤
                        (if g ≤ G₀ then (54 * M₂ / (Real.log X) ^ (2 * A + 316)) * (g : ℝ)⁻¹ else 0) +
                        (if G₀ < g then 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ else 0) := by
                      intro g hg
                      obtain ⟨hgI, _⟩ := mem_filter.mp hg
                      obtain ⟨hg1, hgM⟩ := mem_Icc.mp hgI
                      have hgX : g ≤ X := hgM.trans hM_X
                      have hmu_g : |(moebius g : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                      have htot_g := BVArithmetic.reciprocal hl hg1 hgX
                      have hgt_pos : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg1
                      have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg1
                      have hpre : |(moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))| ≤
                          9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 := by
                        rw [abs_div, abs_of_pos (mul_pos hg_pos (sq_pos_of_pos hgt_pos))]
                        calc |(moebius g : ℝ)| / ((g : ℝ) * ((g.totient : ℝ) ^ 2))
                            ≤ 1 * ((g : ℝ)⁻¹ * ((g.totient : ℝ)⁻¹) ^ 2) := by
                              rw [div_eq_mul_inv, mul_inv, inv_pow]
                              exact mul_le_mul_of_nonneg_right hmu_g (by positivity)
                          _ ≤ 1 * ((g : ℝ)⁻¹ * (3 * Real.log X * (g : ℝ)⁻¹) ^ 2) :=
                              mul_le_mul_of_nonneg_left
                                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htot_g 2) (by positivity))
                                zero_le_one
                          _ = 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 := by field_simp [hg_pos.ne']; ring
                      have hU_triv := htriv_plain (g * (R * X)) ((U / R₁) / g)
                        ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hUX))
                      by_cases hgG : g ≤ G₀
                      · rw [if_pos hgG, if_neg (not_lt.mpr hgG), add_zero]
                        have hg1r : (1 : ℝ) ≤ g := by exact_mod_cast hg1
                        have hpre1 : 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 ≤
                            9 * (Real.log X) ^ 2 * (g : ℝ)⁻¹ := by
                          rw [div_eq_mul_inv]
                          refine mul_le_mul_of_nonneg_left (inv_anti₀ hg_pos ?_) (by positivity)
                          simpa only [pow_one] using pow_le_pow_right₀ hg1r (by omega : 1 ≤ 3)
                        have hVg_lo : root X (η / 4) ≤ (((V / R₂) / g : ℕ) : ℝ) := by
                          rw [Nat.div_div_eq_div_mul]
                          have hRg_le : R₂ * g ≤ T * T * Z₀ * G₀ := Nat.mul_le_mul hR₂_le hgG
                          have hdiv_mono : V / (T * T * Z₀ * G₀) ≤ V / (R₂ * g) :=
                            Nat.div_le_div_left hRg_le (Nat.mul_pos hR₂_pos hg1)
                          rw [← Nat.div_div_eq_div_mul] at hdiv_mono
                          let W' := V / (T * T * Z₀)
                          have h1' : 1 ≤ root X (η / 4) := Real.one_le_rpow h1X (by positivity)
                          have hmul_W' : (⌊root X (η / 4)⌋₊ + 1 : ℕ) * G₀ ≤ W' := by
                            have hcast : (((⌊root X (η / 4)⌋₊ + 1) * G₀ : ℕ) : ℝ) ≤ (W' : ℝ) := by
                              rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                              have hfl1 : (⌊root X (η / 4)⌋₊ : ℝ) ≤ root X (η / 4) :=
                                Nat.floor_le (by unfold root; positivity)
                              have h2 : ((⌊root X (η / 4)⌋₊ : ℝ) + 1) * (G₀ : ℝ) ≤
                                  (2 * root X (η / 4)) * root X (η / 8) :=
                                mul_le_mul (by linarith) hG₀_le (Nat.cast_nonneg _) (by unfold root; positivity)
                              have h3 : (2 * root X (η / 4)) * root X (η / 8) ≤ root X (η / 2) := by
                                calc (2 * root X (η / 4)) * root X (η / 8)
                                    ≤ (root X (η / 8) * root X (η / 4)) * root X (η / 8) :=
                                      mul_le_mul_of_nonneg_right
                                        (mul_le_mul_of_nonneg_right (by dsimp [root] at hG4 ⊢; linarith)
                                          (by unfold root; positivity)) (by unfold root; positivity)
                                  _ = root X (η / 2) := by
                                      unfold root
                                      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
                              exact (h2.trans h3).trans hVTZ
                            exact_mod_cast hcast
                          have hdiv_W' : ⌊root X (η / 4)⌋₊ + 1 ≤ W' / G₀ :=
                            (Nat.le_div_iff_mul_le hG₀_ge1).mpr hmul_W'
                          calc root X (η / 4) ≤ (⌊root X (η / 4)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
                            _ ≤ ((W' / G₀ : ℕ) : ℝ) := by exact_mod_cast hdiv_W'
                            _ ≤ _ := by exact_mod_cast hdiv_mono
                        have hgRX_pos : 0 < g * (R * X) := Nat.mul_pos hg1 (Nat.mul_pos hR1 (by omega))
                        have hgRX_3 : g * (R * X) ≤ X ^ 3 := by
                          calc g * (R * X) ≤ X * (X * X) := Nat.mul_le_mul hgX (Nat.mul_le_mul_right X hRX)
                            _ = X ^ 3 := by ring
                        have hV_unif : |plain (g * (R * X)) ((V / R₂) / g)| ≤
                            M₂ / (Real.log X) ^ (2 * A + 320) :=
                          (hp2 (g * (R * X)) ((V / R₂) / g) hgRX_pos hgRX_3 hVg_lo
                            ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hVX))).trans
                            (div_le_div_of_nonneg_left hM₂ (Real.rpow_pos_of_pos hlog_pos _)
                              (Real.rpow_le_rpow_of_exponent_le hl (by linarith)))
                        have hLA316 := Real.rpow_pos_of_pos hlog_pos (2 * A + 316)
                        have hpow320 : (Real.log X) ^ (2 * A + 320) =
                            (Real.log X) ^ (2 * A + 316) * (Real.log X) ^ 4 := by
                          rw [show 2 * A + 320 = (2 * A + 316) + ((4 : ℕ) : ℝ) by push_cast; ring,
                            Real.rpow_add hlog_pos, Real.rpow_natCast]
                        rw [abs_mul, abs_mul]
                        calc _ ≤ (9 * (Real.log X) ^ 2 * (g : ℝ)⁻¹) * (6 * (Real.log X) ^ 2) *
                                (M₂ / (Real.log X) ^ (2 * A + 320)) :=
                              mul_le_mul (mul_le_mul (hpre.trans hpre1) hU_triv (abs_nonneg _) (by positivity))
                                hV_unif (abs_nonneg _) (by positivity)
                          _ = (54 * M₂ / (Real.log X) ^ (2 * A + 316)) * (g : ℝ)⁻¹ := by
                              rw [hpow320]; field_simp [hlog_pos.ne', hLA316.ne', hg_pos.ne']; ring
                      · have hgt : G₀ < g := not_le.mp hgG
                        rw [if_neg hgG, if_pos hgt, zero_add]
                        have hV_triv := htriv_plain (g * (R * X)) ((V / R₂) / g)
                          ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hVX))
                        have hg1r : (1 : ℝ) ≤ g := by exact_mod_cast hg1
                        have hpre2 : 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 ≤
                            9 * (Real.log X) ^ 2 * ((g : ℝ) ^ 2)⁻¹ := by
                          rw [div_eq_mul_inv]
                          refine mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hg_pos) ?_) (by positivity)
                          calc (g : ℝ) ^ 2 = (g : ℝ) ^ 2 * 1 := (mul_one _).symm
                            _ ≤ (g : ℝ) ^ 2 * (g : ℝ) := mul_le_mul_of_nonneg_left hg1r (sq_nonneg _)
                            _ = (g : ℝ) ^ 3 := by ring
                        rw [abs_mul, abs_mul]
                        calc _ ≤ (9 * (Real.log X) ^ 2 * ((g : ℝ) ^ 2)⁻¹) *
                                (6 * (Real.log X) ^ 2) * (6 * (Real.log X) ^ 2) :=
                              mul_le_mul (mul_le_mul (hpre.trans hpre2) hU_triv (abs_nonneg _) (by positivity))
                                hV_triv (abs_nonneg _) (by positivity)
                          _ = 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ := by ring
                    apply (sum_le_sum hpt_g).trans
                    rw [sum_add_distrib]
                    have hlow_g : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                        if g ≤ G₀ then (54 * M₂ / (Real.log X) ^ (2 * A + 316)) * (g : ℝ)⁻¹ else 0) ≤
                        108 * M₂ / (Real.log X) ^ (2 * A + 315) := by
                      have hsub1 : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                          if g ≤ G₀ then (54 * M₂ / (Real.log X) ^ (2 * A + 316)) * (g : ℝ)⁻¹ else 0) ≤
                          (54 * M₂ / (Real.log X) ^ (2 * A + 316)) * ∑ g ∈ Icc 1 X, (g : ℝ)⁻¹ := by
                        rw [mul_sum]
                        refine (sum_le_sum fun g _ => ?_).trans
                          (sum_le_sum_of_subset_of_nonneg
                            ((filter_subset _ _).trans (Icc_subset_Icc le_rfl hM_X)) (fun _ _ _ => by positivity))
                        split_ifs <;> [exact le_rfl; positivity]
                      have hLA315 := Real.rpow_pos_of_pos hlog_pos (2 * A + 315)
                      have hpow316 : (Real.log X) ^ (2 * A + 316) =
                          (Real.log X) ^ (2 * A + 315) * Real.log X := by
                        rw [← Real.rpow_add_one hlog_pos.ne' (2 * A + 315)]; congr 1; ring
                      calc _ ≤ (54 * M₂ / (Real.log X) ^ (2 * A + 316)) * (2 * Real.log X) :=
                            hsub1.trans (mul_le_mul_of_nonneg_left
                              ((DivisorTail.harmonic X).trans (by linarith only [hl])) (by positivity))
                        _ = 108 * M₂ / (Real.log X) ^ (2 * A + 315) := by
                            rw [hpow316]; field_simp [hlog_pos.ne', hLA315.ne']; ring
                    have hhigh_g : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                        if G₀ < g then 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ else 0) ≤
                        324 / (Real.log X) ^ (2 * A + 315) := by
                      have hsub2 : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                          if G₀ < g then 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ else 0) ≤
                          324 * (Real.log X) ^ 6 * ∑ g ∈ Ioc G₀ X, ((g : ℝ) ^ 2)⁻¹ := by
                        rw [← sum_filter, mul_sum]
                        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                        intro g hg
                        obtain ⟨hgf, hgt⟩ := mem_filter.mp hg
                        exact mem_Ioc.mpr ⟨hgt, (mem_Icc.mp (mem_filter.mp hgf).1).2.trans hM_X⟩
                      have hLA315 := Real.rpow_pos_of_pos hlog_pos (2 * A + 315)
                      have hpow321 : (Real.log X) ^ (2 * A + 321) =
                          (Real.log X) ^ (2 * A + 315) * (Real.log X) ^ 6 := by
                        rw [show 2 * A + 321 = (2 * A + 315) + ((6 : ℕ) : ℝ) by push_cast; ring,
                          Real.rpow_add hlog_pos, Real.rpow_natCast]
                      have hG_inv : (G₀ : ℝ)⁻¹ ≤ 1 / ((Real.log X) ^ (2 * A + 315) * (Real.log X) ^ 6) := by
                        rw [one_div]; refine inv_anti₀ (mul_pos hLA315 (by positivity)) ?_
                        rw [← hpow321]; exact hG_marg.trans hG₀_lo
                      calc _ ≤ 324 * (Real.log X) ^ 6 * (G₀ : ℝ)⁻¹ :=
                            hsub2.trans (mul_le_mul_of_nonneg_left (inv_sq_tail_le hG₀_ge1) (by positivity))
                        _ ≤ 324 * (Real.log X) ^ 6 *
                              (1 / ((Real.log X) ^ (2 * A + 315) * (Real.log X) ^ 6)) :=
                            mul_le_mul_of_nonneg_left hG_inv (by positivity)
                        _ = 324 / (Real.log X) ^ (2 * A + 315) := by
                            field_simp [hlog_pos.ne', hLA315.ne']; ring
                    exact (add_le_add hlow_g hhigh_g).trans_eq (by ring)
                  rw [abs_mul]
                  calc _ ≤ 1 * ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) :=
                        mul_le_mul hcoeff1 hg_sum (abs_nonneg _) zero_le_one
                    _ = _ := one_mul _
                have hR12 : |∑ R₁ ∈ R.divisors, ∑ R₂ ∈ R.divisors,
                    (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
                      ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / (a₀ : ℝ)) * (Nat.gcd R₁ R₂ : ℝ)⁻¹ *
                      ∑ g ∈ (Icc 1 (min (U / R₁) (V / R₂))).filter
                          (fun g => Squarefree g ∧ Nat.Coprime g (R * X)),
                        ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                          plain (g * (R * X)) ((U / R₁) / g) *
                          plain (g * (R * X)) ((V / R₂) / g)| ≤
                    (tau R) ^ 2 * ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) := by
                  rw [← sum_product']
                  refine (abs_sum_le_sum_abs _ _).trans ?_
                  refine (sum_le_card_nsmul _ _ ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315))
                    fun p hp => hpair p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).trans ?_
                  rw [card_product, nsmul_eq_mul, tau, sq]; push_cast; exact le_rfl
                have hlam := selbergLambda_abs_le_tau_sq T (ρ X) zero_le_one hρ_bd hr1
                rw [one_pow, one_mul] at hlam
                have hmu_a : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                have htauR : (tau R) ^ 2 ≤ (tau r) ^ 2 * (tau a₀) ^ 2 := by
                  have hdiv_ra : R.divisors ⊆ (r * a₀).divisors := fun u hu => by
                    rw [Nat.mem_divisors] at hu ⊢
                    exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 (by omega)).ne'⟩
                  have ht1 : tau R ≤ tau r * tau a₀ :=
                    (show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_ra).trans
                      (VaughanDivisors.submul r a₀)
                  calc (tau R) ^ 2 ≤ (tau r * tau a₀) ^ 2 := pow_le_pow_left₀ (tau_nonneg R) ht1 2
                    _ = (tau r) ^ 2 * (tau a₀) ^ 2 := by ring
                have hlocR : localFactor X R ≤ (r.totient : ℝ)⁻¹ := by
                  unfold localFactor
                  split_ifs
                  · refine inv_anti₀ (by exact_mod_cast Nat.totient_pos.mpr hr1) ?_
                    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hR1)
                      (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_left r a₀))
                  · positivity
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (ProgressionBridge.local_unit hR1).1]
                calc |selbergLambda T (ρ X) r| * (|(moebius a₀ : ℝ)| *
                        (localFactor X R * |∑ R₁ ∈ R.divisors, ∑ R₂ ∈ R.divisors, _|))
                    ≤ (tau r) ^ 2 * (1 * ((r.totient : ℝ)⁻¹ *
                        (((tau r) ^ 2 * (tau a₀) ^ 2) *
                          ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315))))) := by
                      refine mul_le_mul hlam
                        (mul_le_mul hmu_a
                          (mul_le_mul hlocR
                            (hR12.trans (mul_le_mul_of_nonneg_right htauR (by positivity)))
                            (abs_nonneg _) (by positivity))
                          (mul_nonneg (ProgressionBridge.local_unit hR1).1 (abs_nonneg _)) zero_le_one)
                        (mul_nonneg (abs_nonneg _)
                          (mul_nonneg (ProgressionBridge.local_unit hR1).1 (abs_nonneg _)))
                        (sq_nonneg _)
                  _ = _ := by ring
              · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, mul_zero, abs_zero]
                positivity
            · rw [selbergLambda_zero_of_not_coprime T X (ρ X) hρ_cop hcopr, zero_mul, abs_zero]
              positivity
          · rw [selbergLambda_zero_of_not_squarefree T (ρ X) hρ_sf hsfr, zero_mul, abs_zero]
            positivity
        have hHX : H X ≤ 2 * Real.log X := by unfold H; linarith
        have hr_tot : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹) ≤
            3 * (2 : ℝ) ^ 16 * (Real.log X) ^ 17 := by
          calc (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹)
              ≤ ∑ r ∈ Icc 1 X, (tau r) ^ 4 * (3 * Real.log X * (r : ℝ)⁻¹) := by
                refine (sum_le_sum fun r hr => ?_).trans
                  (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X) (fun _ _ _ => by positivity))
                obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
                exact mul_le_mul_of_nonneg_left (BVArithmetic.reciprocal hl hr1 (hrTT.trans hTT_X))
                  (by positivity)
            _ = 3 * Real.log X * ∑ r ∈ Icc 1 X, (tau r) ^ 4 * (r : ℝ)⁻¹ := by
                rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
            _ ≤ 3 * Real.log X * (2 * Real.log X) ^ 16 :=
                mul_le_mul_of_nonneg_left
                  ((tau_pow_inv_sum 4 X).trans (pow_le_pow_left₀ (hpos X) hHX 16)) (by positivity)
            _ = _ := by ring
        have ha_tot : (∑ a₀ ∈ Icc 2 Z₀, (tau a₀) ^ 2) ≤
            (2 : ℝ) ^ 4 * (Real.log X) ^ (A + 284) := by
          have hHZ : H Z₀ ≤ 2 * Real.log X := (hmono hZ_X).trans hHX
          have hZ_le : (Z₀ : ℝ) ≤ (Real.log X) ^ (A + 280) := Nat.floor_le (by positivity)
          calc (∑ a₀ ∈ Icc 2 Z₀, (tau a₀) ^ 2)
              ≤ ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl) (fun _ _ _ => by positivity)
            _ ≤ (Z₀ : ℝ) * (H Z₀) ^ 4 := tau_pow_sum 2 Z₀
            _ ≤ (Real.log X) ^ (A + 280) * (2 * Real.log X) ^ 4 :=
                mul_le_mul hZ_le (pow_le_pow_left₀ (hpos Z₀) hHZ 4) (pow_nonneg (hpos Z₀) 4) (by positivity)
            _ = (2 : ℝ) ^ 4 * (Real.log X) ^ (A + 284) := by
                have hsp4 : (Real.log X) ^ (A + 280) * (Real.log X) ^ 4 = (Real.log X) ^ (A + 284) := by
                  rw [← Real.rpow_natCast (Real.log X) 4, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
                rw [← hsp4]; ring
        have hlogM := logMainTerm_bounds X
        rw [abs_mul, abs_of_nonneg hlogM.1]
        have htot_ra : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
            C_I_main / ((Real.log X) ^ A * Real.log X) := by
          have h1 : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
              ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
                ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                  localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
              ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) *
                (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹) *
                (∑ a₀ ∈ Icc 2 Z₀, (tau a₀) ^ 2) := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            have hrew : ∀ r ∈ Icc 1 (T * T),
                |selbergLambda T (ρ X) r * ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
                  ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                    localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))| ≤
                ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) *
                  ((tau r) ^ 4 * (r.totient : ℝ)⁻¹) *
                  (∑ a₀ ∈ Icc 2 Z₀, (tau a₀) ^ 2) := by
              intro r hr; rw [mul_sum]
              refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a₀ ha₀ => hper_ra r hr a₀ ha₀)).trans ?_
              rw [← mul_sum]
            refine (sum_le_sum hrew).trans ?_
            rw [← sum_mul, ← mul_sum]
          refine h1.trans ?_
          have h2 : ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) *
              (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹) *
              (∑ a₀ ∈ Icc 2 Z₀, (tau a₀) ^ 2) ≤
              ((108 * M₂ + 324) / (Real.log X) ^ (2 * A + 315)) *
                (3 * (2 : ℝ) ^ 16 * (Real.log X) ^ 17) *
                ((2 : ℝ) ^ 4 * (Real.log X) ^ (A + 284)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_tot (by positivity)) ha_tot
              (sum_nonneg fun _ _ => by positivity) (by positivity)
          refine h2.trans ?_
          dsimp [C_I_main]
          have hLA := Real.rpow_pos_of_pos hlog_pos A
          have hLB := Real.rpow_pos_of_pos hlog_pos (2 * A + 315)
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hLB (mul_pos hLA hlog_pos)]
          have hpow_comb : (Real.log X) ^ 17 * (Real.log X) ^ (A + 284) * ((Real.log X) ^ A * Real.log X) ≤
              (Real.log X) ^ (2 * A + 315) := by
            have heq_p : (Real.log X) ^ 17 * (Real.log X) ^ (A + 284) * ((Real.log X) ^ A * Real.log X) =
                (Real.log X) ^ (2 * A + 302) := by
              rw [← Real.rpow_natCast (Real.log X) 17, ← Real.rpow_add hlog_pos,
                ← Real.rpow_add_one hlog_pos.ne' A, ← Real.rpow_add hlog_pos]
              congr 1; push_cast; ring
            rw [heq_p]
            exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
          calc (108 * M₂ + 324) * (3 * (2 : ℝ) ^ 16 * (Real.log X) ^ 17) *
                  ((2 : ℝ) ^ 4 * (Real.log X) ^ (A + 284)) * ((Real.log X) ^ A * Real.log X)
              = 3 * (2 : ℝ) ^ 20 * (108 * M₂ + 324) *
                  ((Real.log X) ^ 17 * (Real.log X) ^ (A + 284) * ((Real.log X) ^ A * Real.log X)) := by ring
            _ ≤ 3 * (2 : ℝ) ^ 20 * (108 * M₂ + 324) * (Real.log X) ^ (2 * A + 315) :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        have hLA := Real.rpow_pos_of_pos hlog_pos A
        calc logMainTerm X * |∑ r ∈ Icc 1 (T * T), _|
            ≤ ((X : ℝ) * Real.log X) * (C_I_main / ((Real.log X) ^ A * Real.log X)) :=
              mul_le_mul hlogM.2 htot_ra (abs_nonneg _) (by positivity)
          _ = C_I_main * scale X A := by unfold scale; field_simp [hlog_pos.ne', hLA.ne']; ring
      have herr_I : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
          ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
              (weightedProg X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) -
                logMainTerm X * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
          (C_cs + P32) * scale X A := by
        let Q := Y * (T * T) * (Z₀ ^ 2)
        let g (q : ℕ) : ℝ := Real.log X * minProgErr X q + (Real.log X) ^ 2
        have hg_nn : ∀ q ∈ Icc 1 Q, 0 ≤ g q := fun q _ =>
          add_nonneg (mul_nonneg hlog_pos.le (minProgErr_nonneg hl q)) (sq_nonneg _)
        have hQUV_sub : (U * V) * (T * T) * (Z₀ ^ 2) ≤ Q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hUV_le_Y)
        have hstep1 : |∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
            ∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                (weightedProg X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) -
                  logMainTerm X * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
            ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * g q := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine ((sum_le_sum fun r hr => ?_).trans
            (quint_lcm_sum_le (D := U * V) g fun q hq => hg_nn q
              (Icc_subset_Icc le_rfl hQUV_sub hq))).trans
            (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hQUV_sub)
              (fun q hq _ => mul_nonneg (pow_nonneg (tau_nonneg q) 5) (hg_nn q hq)))
          rw [abs_mul]
          have hlam_le : |selbergLambda T (ρ X) r| ≤
              ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ) := by
            unfold selbergLambda
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
            obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
            rw [abs_mul]; exact mul_le_one₀ (hρ_bd p.1 h1) (abs_nonneg _) (hρ_bd p.2 h2)
          have had_le : |∑ a₀ ∈ Icc 2 Z₀, (moebius a₀ : ℝ) *
              ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                (weightedProg X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) -
                  logMainTerm X * localFactor X (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)))| ≤
              ∑ a₀ ∈ Icc 2 Z₀, ∑ d ∈ Icc 1 (U * V),
                tau d * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a₀ ha₀ => ?_)
            rw [abs_mul]
            have hmu_a : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            refine (mul_le_of_le_one_left (abs_nonneg _) hmu_a).trans ?_
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
            obtain ⟨hd1, hdUV⟩ := mem_Icc.mp hd
            obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
            obtain ⟨ha02, ha0Z⟩ := mem_Icc.mp ha₀
            have hq1 : 1 ≤ Nat.lcm (Nat.lcm d r) (a₀ ^ 2) :=
              Nat.lcm_pos (Nat.lcm_pos hd1 hr1) (pow_pos (by omega) 2)
            have hqX : Nat.lcm (Nat.lcm d r) (a₀ ^ 2) ≤ X :=
              ((Nat.div_le_self _ _).trans (Nat.mul_le_mul
                ((Nat.div_le_self _ _).trans (Nat.mul_le_mul (hdUV.trans hUV_le_Y) hrTT))
                (Nat.pow_le_pow_left ha0Z 2))).trans hQY_X
            rw [abs_mul]
            exact mul_le_mul (gammaUV_abs_le_tau U V d)
              (weightedProg_approx he hl hq1 hqX) (abs_nonneg _) (tau_nonneg d)
          calc |selbergLambda T (ρ X) r| * _
              ≤ (∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ)) *
                  (∑ a₀ ∈ Icc 2 Z₀, ∑ d ∈ Icc 1 (U * V), tau d * g (Nat.lcm (Nat.lcm d r) (a₀ ^ 2))) :=
                mul_le_mul hlam_le had_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
            _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
        refine hstep1.trans ?_
        have hsplit_g : (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * g q) =
            Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) +
              (Real.log X) ^ 2 * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 := by
          simp only [g, ← sum_add_distrib, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        rw [hsplit_g]
        have herr1 : Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ≤
            C_cs * scale X A := by
          have hbv_Q : (∑ q ∈ Icc 1 Q, oddFamily X q) ≤ B_bv * scale X (2 * A + 1040) := by
            refine hbv_X Q ?_
            dsimp only [Q]
            rwa [show 2 * A + 1040 + 8 = 2 * A + 1048 by ring]
          have hcs := htau5_cs hl hQY_X
          have hsum_nn : 0 ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q :=
            sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nonneg q) 5) (minProgErr_nonneg hl q)
          have hsq_le : (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2 ≤
              (C_cs * scale X A) ^ 2 := by
            have hLA := Real.rpow_pos_of_pos hlog_pos A
            have hpow : (Real.log X) ^ (2 * A + 1040) =
                ((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 1040 := by
              rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, mul_comm A 2,
                show 2 * A + 1040 = 2 * A + ((1040 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_add hlog_pos, Real.rpow_natCast]
            calc (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2
                = (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * minProgErr X q) ^ 2 := by ring
              _ ≤ (Real.log X) ^ 2 * (K5 * (X : ℝ) * (Real.log X) ^ 1025 *
                    (B_bv * scale X (2 * A + 1040))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                  exact hcs.trans (mul_le_mul_of_nonneg_left hbv_Q (by positivity))
              _ ≤ (C_cs * scale X A) ^ 2 := by
                  dsimp [C_cs]; rw [mul_pow, Real.sq_sqrt (by positivity)]
                  unfold scale; rw [hpow, div_pow]
                  have h1040 : (Real.log X) ^ 1040 =
                      (Real.log X) ^ 2 * (Real.log X) ^ 1025 * (Real.log X) ^ 13 := by
                    rw [← pow_add, ← pow_add]
                  have h1 : (1 : ℝ) ≤ (Real.log X) ^ 13 := one_le_pow₀ hl
                  have hLA2 : 0 < ((Real.log X) ^ A) ^ 2 := sq_pos_of_pos hLA
                  have hL1040 : 0 < (Real.log X) ^ 1040 := pow_pos hlog_pos 1040
                  simp only [mul_div_assoc']
                  rw [div_le_div_iff₀ (mul_pos hLA2 hL1040) hLA2, h1040]
                  have hrew_l : (Real.log X) ^ 2 *
                      (K5 * (X : ℝ) * (Real.log X) ^ 1025 * (B_bv * (X : ℝ))) *
                      ((Real.log X) ^ A) ^ 2 =
                      (K5 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2 *
                        ((Real.log X) ^ 2 * (Real.log X) ^ 1025)) * 1 := by
                    generalize (Real.log X) ^ 1025 = L1025; ring
                  have hrew_r : K5 * B_bv * (X : ℝ) ^ 2 *
                      (((Real.log X) ^ A) ^ 2 *
                        ((Real.log X) ^ 2 * (Real.log X) ^ 1025 * (Real.log X) ^ 13)) =
                      (K5 * B_bv * (X : ℝ) ^ 2 * ((Real.log X) ^ A) ^ 2 *
                        ((Real.log X) ^ 2 * (Real.log X) ^ 1025)) * (Real.log X) ^ 13 := by
                    generalize (Real.log X) ^ 1025 = L1025; ring
                  rw [hrew_l, hrew_r]
                  exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hrhs_nn : 0 ≤ C_cs * scale X A := by dsimp [C_cs]; unfold scale; positivity
          rw [← Real.sqrt_sq (mul_nonneg hlog_pos.le hsum_nn), ← Real.sqrt_sq hrhs_nn]
          exact Real.sqrt_le_sqrt hsq_le
        have herr2 : (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5) ≤
            P32 * scale X A := by
          have hHQ : H Q ≤ 2 * Real.log X := (hmono hQY_X).trans (by unfold H; linarith)
          calc (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5)
              ≤ (Real.log X) ^ 2 * ((Q : ℝ) * (H Q) ^ 32) :=
                mul_le_mul_of_nonneg_left (tau_pow_sum 5 Q) (sq_nonneg _)
            _ ≤ (Real.log X) ^ 2 * ((Nat.sqrt X : ℝ) * (2 * Real.log X) ^ 32) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (by exact_mod_cast hQY_nsqrt) (pow_le_pow_left₀ (hpos Q) hHQ 32)
                    (pow_nonneg (hpos Q) 32) (Nat.cast_nonneg _)) (sq_nonneg _)
            _ = P32 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 34 := by
                rw [hP32_pow (Real.log X)]; ring
            _ ≤ P32 * (minorCost X * (Real.log X) ^ 35) := by
                unfold minorCost
                have hrew : P32 * (16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 35) =
                    16 * P32 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 37 := by ring
                rw [hrew]
                have h34_37 : (Real.log X) ^ 34 ≤ (Real.log X) ^ 37 :=
                  pow_le_pow_right₀ hl (by omega)
                have hpos_pre : 0 ≤ P32 * (Nat.sqrt X : ℝ) := by positivity
                have hL34_nn : 0 ≤ (Real.log X) ^ 34 := pow_nonneg hlog_pos.le 34
                nlinarith only [h34_37, hpos_pre, hL34_nn]
            _ ≤ P32 * (scale X (A + 35) * (Real.log X) ^ 35) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcost35 (by positivity)) (by positivity)
            _ = P32 * scale X A := by
                unfold scale
                have hLA := Real.rpow_pos_of_pos hlog_pos A
                rw [show A + 35 = A + ((35 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_add hlog_pos, Real.rpow_natCast]
                field_simp [hlog_pos.ne', hLA.ne']; ring
        exact (add_le_add herr1 herr2).trans_eq (by ring)
      exact (abs_add_le _ _).trans ((add_le_add hm_I herr_I).trans_eq (by ring))
    exact (abs_add_le _ _).trans ((add_le_add hhead_I htail_I).trans_eq (by ring))
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  change |∑ n ∈ (Icc 1 (X - 2)).filter (fun n => ¬ Squarefree (X - n)),
    vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)| ≤ _
  rw [abs_le]
  obtain ⟨hd1, hd2⟩ := abs_le.mp hdecomp_sq
  obtain ⟨hp_a, hp_b⟩ := abs_le.mp hpow_bd
  obtain ⟨hl_a, hl_b⟩ := abs_le.mp hlow_full_bd
  obtain ⟨hi_a, hi_b⟩ := abs_le.mp hI_full_bd
  constructor <;> linarith only [hs_nn, hd1, hd2, hp_a, hp_b, hl_a, hl_b, hi_a, hi_b]

/-- Every composite squarefree integer `m ≥ 2` has `2 ≤ m.primeFactors.card`. -/
theorem squarefree_composite_iff {m : ℕ} :
    (2 ≤ m ∧ ¬ m.Prime ∧ Squarefree m) ↔ (Squarefree m ∧ 2 ≤ m.primeFactors.card) := by
  constructor
  · rintro ⟨hm2, hnp, hsf⟩
    refine ⟨hsf, ?_⟩
    by_contra hlt
    have hle1 : m.primeFactors.card ≤ 1 := by omega
    have hpos_card : 1 ≤ m.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < m))
    have hc1 : m.primeFactors.card = 1 := by omega
    have hpp : IsPrimePow m := isPrimePow_iff_card_primeFactors_eq_one.mpr hc1
    exact hnp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)
  · rintro ⟨hsf, hcard⟩
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    have hm1 : 1 < m := Nat.nonempty_primeFactors.mp hne
    have hnp : ¬ m.Prime := by
      intro hp
      rw [hp.primeFactors, card_singleton] at hcard
      omega
    exact ⟨by omega, hnp, hsf⟩

/-- Cardinality of prime powers `n ≤ X` sharing a prime factor with `X` is at most `4 * (log X)^2`. -/
theorem noncoprime_primePow_card_le {X : ℕ} (hx1 : 1 ≤ X) (hl : 1 ≤ Real.log X) :
    (((Icc 1 (X - 2)).filter
      (fun n => IsPrimePow n ∧ ¬ Nat.Coprime (X - n) X)).card : ℝ) ≤
      4 * (Real.log X) ^ 2 := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.log_exp (1 / 2 : ℝ)).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) hexp_half)
  let Kmax := ⌊2 * Real.log X⌋₊
  let S := (Icc 1 (X - 2)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Coprime (X - n) X)
  have hsub : S ⊆ (X.primeFactors ×ˢ Icc 1 Kmax).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hI, hpp, hnc⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hcop_iff : Nat.Coprime (X - p ^ k) X ↔ Nat.Coprime (p ^ k) X := by
      have hle : p ^ k ≤ X := hn2.trans (Nat.sub_le X 2)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
      have hgcd : Nat.gcd (X - p ^ k) X = Nat.gcd (p ^ k) X := by
        apply Nat.dvd_antisymm
        · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          have hsub_d := Nat.dvd_sub' (Nat.gcd_dvd_right (X - p ^ k) X) (Nat.gcd_dvd_left (X - p ^ k) X)
          rwa [Nat.sub_sub_self hle] at hsub_d
        · exact Nat.dvd_gcd
            (Nat.dvd_sub' (Nat.gcd_dvd_right (p ^ k) X) (Nat.gcd_dvd_left (p ^ k) X))
            (Nat.gcd_dvd_right _ _)
      rw [hgcd]
    have hnc_pk : ¬ Nat.Coprime (p ^ k) X := fun h => hnc (hcop_iff.mpr h)
    have hp_dvd_X : p ∣ X := by
      by_contra hnd
      exact hnc_pk ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hk_le : k ≤ Kmax := by
      have h2k : (2 : ℝ) ^ k ≤ (X : ℝ) := by
        have hnat : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp.two_le k).trans (hn2.trans (Nat.sub_le X 2))
        exact_mod_cast hnat
      have hlog_2k : (k : ℝ) * Real.log 2 ≤ Real.log X := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k
        rwa [Real.log_pow] at this
      exact Nat.le_floor (by nlinarith)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_X, by omega⟩, mem_Icc.mpr ⟨hk, hk_le⟩⟩, rfl⟩
  have hcard_pf : (X.primeFactors.card : ℝ) ≤ 2 * Real.log X := by
    have h2pow : 2 ^ X.primeFactors.card ≤ X := by
      calc 2 ^ X.primeFactors.card = ∏ _p ∈ X.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ X.primeFactors, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ X := Nat.le_of_dvd hx1 (Nat.prod_primeFactors_dvd X)
    have h2r : (2 : ℝ) ^ X.primeFactors.card ≤ (X : ℝ) := by exact_mod_cast h2pow
    have hlog_pf : (X.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ X.primeFactors.card) h2r
      rwa [Real.log_pow] at this
    nlinarith
  have hK_le : (Kmax : ℝ) ≤ 2 * Real.log X := Nat.floor_le (by positivity)
  have hc_nat : S.card ≤ X.primeFactors.card * Kmax :=
    (card_le_card hsub).trans (card_image_le.trans (by simp [card_product, Nat.card_Icc]))
  calc (S.card : ℝ) ≤ (X.primeFactors.card : ℝ) * (Kmax : ℝ) := by exact_mod_cast hc_nat
    _ ≤ (2 * Real.log X) * (2 * Real.log X) :=
        mul_le_mul hcard_pf hK_le (Nat.cast_nonneg _) (by positivity)
    _ = 4 * (Real.log X) ^ 2 := by ring

/-- Complete unconditional ZFC proof of the strictly squarefree, coprime, `ω(X - n) ≥ 2`
    composite-only Goldbach representation (`Paper 7`, Theorem 1.4(iv)(b) & (v)):
    across all `0 < δ < 1/4` and `0 < α_U < 1/2 - 2δ`, both `¬ Squarefree (X - n)` and
    `¬ Nat.Coprime (X - n) X` vanish unconditionally to `O_A(X / (log X)^A)`. -/
theorem squarefree_coprime_composite_RX_unconditional {δ α_U A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ρ : ℕ → ℕ → ℝ,
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        let W := boundedSqPresieve (presieveCut X δ) (ρ X)
        let Y := asymYDeltaSq X δ A
        let U := asymCutU X α_U
        let V := asymCutVSq X δ α_U A
        |R X - ((X : ℝ) * singular X +
          ∑ n ∈ (Icc 1 (X - 2)).filter
              (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
            vonMangoldt n * W (X - n) * K_UVY U V Y (X - n))| ≤ K * scale X A := by
  obtain ⟨K₁, hK₁, hcomp⟩ := composite_only_RX_unconditional hδ0 hδ1 hα0 hα1 (A := A + 450) (by linarith)
  obtain ⟨K₂, hK₂, hsqful⟩ := squareful_K_UVY_unconditional hδ0 hδ1 hα0 hα1 ha
  refine ⟨K₁ + K₂ + 10 * (2 : ℝ) ^ 128 + 1, by positivity, ?_⟩
  filter_upwards [hcomp, hsqful, margin (2 * A + 266) 1 zero_lt_one, absorb A]
    with X hc_X hsq_X hnc_marg hxA he ρ hρ
  obtain ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  obtain ⟨h9, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log X := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let T := presieveCut X δ
  let W := boundedSqPresieve T (ρ X)
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  have hsc_le : scale X (A + 450) ≤ scale X A := by
    unfold scale
    exact div_le_div_of_nonneg_left hXp.le (Real.rpow_pos_of_pos hlog_pos _)
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have hc_call : |R X - ((X : ℝ) * singular X +
      ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => 2 ≤ X - n ∧ ¬ (X - n).Prime),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n))| ≤ K₁ * scale X A :=
    (hc_X he ρ ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩).trans
      (mul_le_mul_of_nonneg_left hsc_le hK₁.le)
  have hsq_call := hsq_X he ρ ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩
  -- Note that on `X - n = 1` or `(X - n).Prime`, `Squarefree (X - n)` holds, so `¬ Squarefree (X - n)`
  -- automatically implies `2 ≤ X - n ∧ ¬ (X - n).Prime`.
  have hsq_filt : (Icc 1 (X - 2)).filter (fun n => ¬ Squarefree (X - n)) =
      (Icc 1 (X - 2)).filter (fun n => (2 ≤ X - n ∧ ¬ (X - n).Prime) ∧ ¬ Squarefree (X - n)) := by
    ext n; simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, hns⟩
      refine ⟨⟨hn1, hn2⟩, ⟨?_, fun hp => hns hp.squarefree⟩, hns⟩
      by_contra hlt2
      have hm1 : X - n = 1 := by omega
      rw [hm1] at hns; exact hns squarefree_one
    · rintro ⟨hI, _, hns⟩; exact ⟨hI, hns⟩
  have hsf_split :
      (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => 2 ≤ X - n ∧ ¬ (X - n).Prime),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) =
      (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) +
      (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => ¬ Squarefree (X - n)),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) := by
    rw [hsq_filt]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hsf : Squarefree (X - n)
    · by_cases hcomp' : 2 ≤ X - n ∧ ¬ (X - n).Prime
      · have hiff := squarefree_composite_iff.mp ⟨hcomp'.1, hcomp'.2, hsf⟩
        simp [hsf, hcomp', hiff.2]
      · have hn2 : ¬ (2 ≤ (X - n).primeFactors.card) := fun hc =>
          hcomp' ⟨(squarefree_composite_iff.mpr ⟨hsf, hc⟩).1,
                  (squarefree_composite_iff.mpr ⟨hsf, hc⟩).2.1⟩
        simp [hsf, hcomp', hn2]
    · simp [hsf]
  -- Bound non-coprime squarefree terms via Cauchy-Schwarz against `tau_pow_sum 8 X`
  let S_nc := (Icc 1 (X - 2)).filter
    (fun n => ¬ Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  have hcop_split :
      (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) =
      (∑ n ∈ (Icc 1 (X - 2)).filter
          (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) +
      (∑ n ∈ S_nc, vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) := by
    dsimp only [S_nc]
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hc : Nat.Coprime (X - n) X <;>
      by_cases hp : Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card
    · rw [if_pos hp, if_pos ⟨hc, hp⟩, if_neg (fun h => h.1 hc), add_zero]
    · rw [if_neg hp, if_neg (fun h => hp h.2), if_neg (fun h => hp h.2), add_zero]
    · rw [if_pos hp, if_neg (fun h => hc h.1), if_pos ⟨hc, hp⟩, zero_add]
    · rw [if_neg hp, if_neg (fun h => hp h.2), if_neg (fun h => hp h.2), add_zero]
  have hnc_bd : |∑ n ∈ S_nc, vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)| ≤
      10 * (2 : ℝ) ^ 128 * scale X A := by
    let S_pp := (Icc 1 (X - 2)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Coprime (X - n) X)
    have hred_pp : (∑ n ∈ S_nc, |vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)|) ≤
        ∑ n ∈ S_pp, 5 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by
      have h1 : (∑ n ∈ S_nc, |vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)|) =
          ∑ n ∈ S_nc.filter (fun n => IsPrimePow n),
            |vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)| := by
        symm; apply sum_subset (filter_subset _ _)
        intro n _ hnot; rw [mem_filter] at hnot
        have hnpp : ¬ IsPrimePow n := fun hp => hnot ⟨by assumption, hp⟩
        rw [vonMangoldt_eq_zero_iff.mpr hnpp]; simp
      rw [h1]
      refine (sum_le_sum fun n hn => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity))
      · obtain ⟨hnc_m, _⟩ := mem_filter.mp hn
        obtain ⟨hI, _⟩ := mem_filter.mp hnc_m
        obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
        have hm1 : 1 ≤ X - n := by omega
        have hmX : X - n ≤ X := Nat.sub_le X n
        have hL1 : vonMangoldt n ≤ Real.log X :=
          vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
        have hW_t : W (X - n) ≤ (tau (X - n)) ^ 2 := by
          unfold W boundedSqPresieve
          have hb : |∑ u ∈ (X - n).divisors.filter (fun u => u ≤ T), ρ X u| ≤ tau (X - n) := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu => ?_).trans ?_
            · obtain ⟨hd, huT⟩ := mem_filter.mp hu
              exact hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, huT⟩)
            · rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (sq_nonneg _)]
        calc vonMangoldt n * W (X - n) * |K_UVY U V Y (X - n)|
            ≤ Real.log X * (tau (X - n)) ^ 2 * (5 * (tau (X - n)) ^ 2 * Real.log X) :=
              mul_le_mul (mul_le_mul hL1 hW_t (sq_nonneg _) hlog_pos.le)
                (K_UVY_abs_le_tau_sq hl hm1 hmX) (abs_nonneg _) (by positivity)
          _ = 5 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by ring
      · obtain ⟨hnc_m, hpp⟩ := mem_filter.mp hn
        obtain ⟨hI, hnc_x, _⟩ := mem_filter.mp hnc_m
        exact mem_filter.mpr ⟨hI, hpp, hnc_x⟩
    -- Cauchy-Schwarz on `S_pp`: `(∑_{n ∈ S_pp} f n)^2 ≤ S_pp.card * ∑_{n ∈ S_pp} (f n)^2`
    have hcs_pp := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq S_pp
      (fun n => (tau (X - n)) ^ 4)
    have hinj : Set.InjOn (fun n => X - n) S_pp := by
      intro n₁ h₁ n₂ h₂ heq; dsimp at heq
      have := (mem_Icc.mp (mem_filter.mp h₁).1).2
      have := (mem_Icc.mp (mem_filter.mp h₂).1).2
      omega
    have hsum8 : (∑ n ∈ S_pp, ((tau (X - n)) ^ 4) ^ 2) ≤ (X : ℝ) * (2 * Real.log X) ^ 256 := by
      have himg : (∑ n ∈ S_pp, ((tau (X - n)) ^ 4) ^ 2) ≤ ∑ m ∈ Icc 1 X, (tau m) ^ 8 := by
        have heq8 : (∑ n ∈ S_pp, ((tau (X - n)) ^ 4) ^ 2) = ∑ n ∈ S_pp, (tau (X - n)) ^ 8 :=
          sum_congr rfl fun _ _ => by ring
        rw [heq8, ← sum_image (f := fun m => (tau m) ^ 8) hinj]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have := (mem_Icc.mp (mem_filter.mp hn).1).2
        exact mem_Icc.mpr ⟨by omega, Nat.sub_le X n⟩
      exact himg.trans ((tau_pow_sum 8 X).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 256) (Nat.cast_nonneg X)))
    have hcard_pp := noncoprime_primePow_card_le (by omega : 1 ≤ X) hl
    have hsq_tot : (5 * (Real.log X) ^ 2 * ∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2 ≤
        (10 * (2 : ℝ) ^ 128 * scale X A) ^ 2 := by
      have h1 : (∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2 ≤
          (4 * (Real.log X) ^ 2) * ((X : ℝ) * (2 * Real.log X) ^ 256) :=
        hcs_pp.trans (mul_le_mul hcard_pp hsum8
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hLA := Real.rpow_pos_of_pos hlog_pos A
      let P128 : ℝ := (2 : ℝ) ^ 128
      have h256_pow : (2 * Real.log X) ^ 256 = P128 ^ 2 * (Real.log X) ^ 256 := by
        rw [mul_pow, show (256 : ℕ) = 128 * 2 by norm_num, pow_mul 2 128 2]
      calc (5 * (Real.log X) ^ 2 * ∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2
          = 25 * (Real.log X) ^ 4 * (∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2 := by ring
        _ ≤ 25 * (Real.log X) ^ 4 * ((4 * (Real.log X) ^ 2) * ((X : ℝ) * (2 * Real.log X) ^ 256)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 100 * P128 ^ 2 * (X : ℝ) * (Real.log X) ^ 262 := by
            rw [h256_pow]
            have h4_2_256 : (Real.log X) ^ 4 * ((Real.log X) ^ 2 * (Real.log X) ^ 256) =
                (Real.log X) ^ 262 := by rw [← pow_add, ← pow_add]
            generalize (Real.log X) ^ 256 = L256 at h4_2_256 ⊢
            generalize (Real.log X) ^ 262 = L262 at h4_2_256 ⊢
            linear_combination 100 * P128 ^ 2 * (X : ℝ) * h4_2_256
        _ ≤ (10 * P128 * scale X A) ^ 2 := by
            unfold scale
            rw [mul_pow, mul_pow, div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hLA)]
            have hpow_comb : (Real.log X) ^ 262 * ((Real.log X) ^ A) ^ 2 ≤
                (Real.log X) ^ (2 * A + 266) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, ← Real.rpow_natCast (Real.log X) 262,
                ← Real.rpow_add hlog_pos]
              exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
            have hmarg_X : (Real.log X) ^ (2 * A + 266) ≤ (X : ℝ) := by
              refine hnc_marg.trans ?_
              unfold root; rw [Real.rpow_one]; linarith
            calc 100 * P128 ^ 2 * (X : ℝ) * (Real.log X) ^ 262 * ((Real.log X) ^ A) ^ 2
                = 100 * P128 ^ 2 * (X : ℝ) * ((Real.log X) ^ 262 * ((Real.log X) ^ A) ^ 2) := by
                  generalize (Real.log X) ^ 262 = L262; ring
              _ ≤ 100 * P128 ^ 2 * (X : ℝ) * (Real.log X) ^ (2 * A + 266) :=
                  mul_le_mul_of_nonneg_left hpow_comb (by positivity)
              _ ≤ 100 * P128 ^ 2 * (X : ℝ) * (X : ℝ) :=
                  mul_le_mul_of_nonneg_left hmarg_X (by positivity)
              _ = 10 ^ 2 * P128 ^ 2 * (X : ℝ) ^ 2 := by ring
    have hnn_lhs : 0 ≤ 5 * (Real.log X) ^ 2 * ∑ n ∈ S_pp, (tau (X - n)) ^ 4 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hnn_rhs : 0 ≤ 10 * (2 : ℝ) ^ 128 * scale X A := by unfold scale; positivity
    have hsqrt_le : 5 * (Real.log X) ^ 2 * (∑ n ∈ S_pp, (tau (X - n)) ^ 4) ≤
        10 * (2 : ℝ) ^ 128 * scale X A := by
      rw [← Real.sqrt_sq hnn_lhs, ← Real.sqrt_sq hnn_rhs]
      exact Real.sqrt_le_sqrt hsq_tot
    refine (abs_sum_le_sum_abs _ _).trans (hred_pp.trans ?_)
    rwa [← mul_sum]
  rw [hsf_split, hcop_split] at hc_call
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  change |R X - ((X : ℝ) * singular X +
    ∑ n ∈ (Icc 1 (X - 2)).filter
        (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
      vonMangoldt n * W (X - n) * K_UVY U V Y (X - n))| ≤ _
  rw [abs_le]
  obtain ⟨h1a, h1b⟩ := abs_le.mp hc_call
  obtain ⟨h2a, h2b⟩ := abs_le.mp hsq_call
  obtain ⟨h3a, h3b⟩ := abs_le.mp hnc_bd
  constructor <;> linarith

/- ### 3. Vaughan Prime Type-II Divisor Bound and Projective Gram Diagonal (`Theorem 1.4(vi)`) -/

def lambdaSmall (V₁ n : ℕ) : ℝ := smallLambda V₁ n

def lambdaTypeI (U₁ V₁ n : ℕ) : ℝ :=
  ((smallMu U₁ * ArithmeticFunction.log) - (mixed U₁ V₁ * (ζ : AF))) n

def lambdaTypeII (U₁ V₁ n : ℕ) : ℝ := (longMu U₁ * longLambda V₁) n

/-- Exact Vaughan identity for `Λ(n)` matching `Paper 7`, Theorem 1.4(v) (line 188). -/
theorem vonMangoldt_vaughan_split (U₁ V₁ n : ℕ) :
    vonMangoldt n = lambdaSmall V₁ n + lambdaTypeI U₁ V₁ n + lambdaTypeII U₁ V₁ n := by
  have hd := congrArg (fun f : AF => f n) (VaughanIdentity.decomposition U₁ V₁)
  change vonMangoldt n = smallLambda V₁ n +
    (smallMu U₁ * ArithmeticFunction.log) n - (mixed U₁ V₁ * (ζ : AF)) n +
    (longMu U₁ * longLambda V₁) n at hd
  unfold lambdaSmall lambdaTypeI lambdaTypeII
  change vonMangoldt n = smallLambda V₁ n +
    ((smallMu U₁ * ArithmeticFunction.log) n - (mixed U₁ V₁ * (ζ : AF)) n) +
    (longMu U₁ * longLambda V₁) n
  linarith only [hd]

/-- Pointwise divisor upper bound `|Λ_II^{(U₁, V₁)}(n)| ≤ 3 * d(n) * log X` (`Paper 7`, line 364). -/
theorem lambdaTypeII_abs_le {U₁ V₁ X n : ℕ} (hl : 1 ≤ Real.log X)
    (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    |lambdaTypeII U₁ V₁ n| ≤ 3 * tau n * Real.log X := by
  have hlog_pos : 0 < Real.log X := by linarith
  have hlog_n : Real.log (n : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
  have htau1 : (1 : ℝ) ≤ tau n := by
    unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hsp := vonMangoldt_vaughan_split U₁ V₁ n
  have hII_eq : lambdaTypeII U₁ V₁ n =
      (vonMangoldt n - lambdaSmall V₁ n) - lambdaTypeI U₁ V₁ n := by linarith
  have hdiff_sm : |vonMangoldt n - lambdaSmall V₁ n| ≤ tau n * Real.log X := by
    unfold lambdaSmall smallLambda
    rw [VaughanIdentity.low_apply]
    split_ifs
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]
      have hL : vonMangoldt n ≤ Real.log X := vonMangoldt_le_log.trans hlog_n
      nlinarith
  have hI_bd : |lambdaTypeI U₁ V₁ n| ≤ 2 * tau n * Real.log X := by
    unfold lambdaTypeI
    change |(smallMu U₁ * ArithmeticFunction.log) n - (mixed U₁ V₁ * (ζ : AF)) n| ≤ _
    refine (abs_sub _ _).trans ?_
    have h1 : |(smallMu U₁ * ArithmeticFunction.log) n| ≤ tau n * Real.log X := by
      rw [mul_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ z ∈ n.divisorsAntidiagonal, |smallMu U₁ z.1 * ArithmeticFunction.log z.2|)
          ≤ ∑ _z ∈ n.divisorsAntidiagonal, Real.log X := by
            refine sum_le_sum fun z hz => ?_
            have hmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
            have hz2_pos : 1 ≤ z.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ hn1)
            have hz2_le : z.2 ≤ X := (Nat.le_of_dvd hn1 ⟨z.1, by rw [mul_comm, hmul]⟩).trans hnX
            rw [abs_mul, ArithmeticFunction.log_apply,
              abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hz2_pos))]
            calc |smallMu U₁ z.1| * Real.log (z.2 : ℝ)
                ≤ 1 * Real.log X := mul_le_mul (VaughanReduction.smallmu_le U₁ z.1)
                  (Real.log_le_log (by exact_mod_cast hz2_pos) (by exact_mod_cast hz2_le))
                  (Real.log_nonneg (by exact_mod_cast hz2_pos)) zero_le_one
              _ = Real.log X := one_mul _
        _ = tau n * Real.log X := by
            rw [Nat.sum_divisorsAntidiagonal fun _ _ => Real.log X, sum_const, nsmul_eq_mul, tau]
    have h2 : |(mixed U₁ V₁ * (ζ : AF)) n| ≤ tau n * Real.log X := by
      rw [coe_mul_zeta_apply]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ d ∈ n.divisors, |mixed U₁ V₁ d|)
          ≤ ∑ _d ∈ n.divisors, Real.log X := by
            refine sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
            have hdX : d ≤ X := (Nat.le_of_dvd hn1 (Nat.mem_divisors.mp hd).1).trans hnX
            exact (VaughanReduction.mixed_le U₁ V₁ d).trans
              (Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdX))
        _ = tau n * Real.log X := by rw [sum_const, nsmul_eq_mul, tau]
    linarith
  rw [hII_eq]
  exact (abs_sub _ _).trans (by linarith)

/-- At most two ordered prime pairs `(p, q₂)` multiply to a given integer `m` (`Paper 7`, line 364). -/
theorem semiprime_representation_card_le_two (P_set Q_set : Finset ℕ)
    (hP : ∀ p ∈ P_set, p.Prime) (hQ : ∀ q ∈ Q_set, q.Prime) (m : ℕ) :
    ((P_set ×ˢ Q_set).filter (fun pq => pq.1 * pq.2 = m)).card ≤ 2 := by
  let F := (P_set ×ˢ Q_set).filter (fun pq => pq.1 * pq.2 = m)
  by_cases hne : F.Nonempty
  · obtain ⟨⟨p₀, q₀⟩, h₀⟩ := hne
    obtain ⟨hpq₀, hmul₀⟩ := mem_filter.mp h₀
    obtain ⟨hp₀_mem, hq₀_mem⟩ := mem_product.mp hpq₀
    have hp₀ : p₀.Prime := hP p₀ hp₀_mem
    have hq₀ : q₀.Prime := hQ q₀ hq₀_mem
    have hsub : F ⊆ {(p₀, q₀), (q₀, p₀)} := by
      intro ⟨p, q⟩ hpq
      obtain ⟨hpq_mem, hmul⟩ := mem_filter.mp hpq
      obtain ⟨hp_mem, hq_mem⟩ := mem_product.mp hpq_mem
      have hp : p.Prime := hP p hp_mem
      have hq : q.Prime := hQ q hq_mem
      have heq_prod : p * q = p₀ * q₀ := hmul.trans hmul₀.symm
      have hdvd : p ∣ p₀ * q₀ := ⟨q, heq_prod.symm⟩
      rcases hp.dvd_mul.mp hdvd with hp_p0 | hp_q0
      · have heq1 : p = p₀ := (hp₀.eq_one_or_self_of_dvd p hp_p0).resolve_left hp.ne_one
        subst heq1
        have heq2 : q = q₀ := Nat.eq_of_mul_eq_mul_left hp.pos heq_prod
        subst heq2; simp
      · have heq1 : p = q₀ := (hq₀.eq_one_or_self_of_dvd p hp_q0).resolve_left hp.ne_one
        subst heq1
        have heq2 : q = p₀ := Nat.eq_of_mul_eq_mul_left hp.pos (heq_prod.trans (mul_comm p₀ p))
        subst heq2; simp
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · change F.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

/-- The projective prime-dilation Type-II matrix entry `A_{p, q₂}^{(X)}` (`Paper 7`, Theorem 1.4(vi)). -/
def gramAmplitudeII (X U₁ V₁ p q₂ : ℕ) : ℝ :=
  if p * q₂ < X ∧ Nat.Coprime (X - p * q₂) X then lambdaTypeII U₁ V₁ (X - p * q₂) else 0

/-- Unconditional ZFC `O(X (log X)^5)` upper bound on the diagonal Gram trace
    `∑_{p ∈ P_set} G_{p, p}^{II}(X)` (`Paper 7`, Theorem 1.4(vi), line 364). -/
theorem gram_diagonal_trace_zfc_bound {X U₁ V₁ : ℕ} (hl : 1 ≤ Real.log X)
    (P_set Q_set : Finset ℕ) (hP : ∀ p ∈ P_set, p.Prime) (hQ : ∀ q ∈ Q_set, q.Prime) :
    GoldbachZfcReduction.gramDiagTrace P_set Q_set (gramAmplitudeII X U₁ V₁) ≤
      144 * (X : ℝ) * (Real.log X) ^ 5 := by
  unfold GoldbachZfcReduction.gramDiagTrace GoldbachZfcReduction.gramEntry
  rw [← sum_product']
  have hpt : ∀ pq ∈ P_set ×ˢ Q_set,
      gramAmplitudeII X U₁ V₁ pq.1 pq.2 * gramAmplitudeII X U₁ V₁ pq.1 pq.2 ≤
        if pq.1 * pq.2 < X ∧ 1 ≤ pq.1 * pq.2 then
          9 * (Real.log X) ^ 2 * (tau (X - pq.1 * pq.2)) ^ 2
        else 0 := by
    intro pq hpq
    obtain ⟨hp_m, hq_m⟩ := mem_product.mp hpq
    have hpos : 1 ≤ pq.1 * pq.2 := Nat.mul_pos (hP _ hp_m).pos (hQ _ hq_m).pos
    unfold gramAmplitudeII
    by_cases hlt : pq.1 * pq.2 < X
    · by_cases hc : Nat.Coprime (X - pq.1 * pq.2) X
      · rw [if_pos ⟨hlt, hc⟩, if_pos ⟨hlt, hpos⟩, ← sq, ← sq_abs]
        have hb := lambdaTypeII_abs_le (U₁ := U₁) (V₁ := V₁) hl
          (by omega : 1 ≤ X - pq.1 * pq.2) (Nat.sub_le X _)
        calc |lambdaTypeII U₁ V₁ (X - pq.1 * pq.2)| ^ 2
            ≤ (3 * tau (X - pq.1 * pq.2) * Real.log X) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          _ = 9 * (Real.log X) ^ 2 * (tau (X - pq.1 * pq.2)) ^ 2 := by ring
      · rw [if_neg (fun h => hc h.2), if_pos ⟨hlt, hpos⟩, zero_mul]; positivity
    · rw [if_neg (fun h => hlt h.1), if_neg (fun h => hlt h.1), zero_mul]
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  -- Fiber over `n = X - p * q₂ ∈ Icc 1 X`
  have hfiber : (∑ pq ∈ (P_set ×ˢ Q_set).filter (fun pq => pq.1 * pq.2 < X ∧ 1 ≤ pq.1 * pq.2),
      9 * (Real.log X) ^ 2 * (tau (X - pq.1 * pq.2)) ^ 2) ≤
      ∑ n ∈ Icc 1 X, 18 * (Real.log X) ^ 2 * (tau n) ^ 2 := by
    let A_set := (P_set ×ˢ Q_set).filter (fun pq => pq.1 * pq.2 < X ∧ 1 ≤ pq.1 * pq.2)
    have hpart : (∑ pq ∈ A_set, 9 * (Real.log X) ^ 2 * (tau (X - pq.1 * pq.2)) ^ 2) =
        ∑ n ∈ Icc 1 X, ∑ pq ∈ A_set.filter (fun pq => X - pq.1 * pq.2 = n),
          9 * (Real.log X) ^ 2 * (tau n) ^ 2 := by
      calc (∑ pq ∈ A_set, 9 * (Real.log X) ^ 2 * (tau (X - pq.1 * pq.2)) ^ 2)
          = ∑ pq ∈ A_set, ∑ n ∈ Icc 1 X,
              if X - pq.1 * pq.2 = n then 9 * (Real.log X) ^ 2 * (tau n) ^ 2 else 0 := by
            refine sum_congr rfl fun pq hpq => ?_
            obtain ⟨_, hlt, h1⟩ := mem_filter.mp hpq
            have hmem : X - pq.1 * pq.2 ∈ Icc 1 X := mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
            rw [sum_ite_eq, if_pos hmem]
        _ = _ := by
            rw [sum_comm]
            exact sum_congr rfl fun n _ => (sum_filter _ _).symm
    rw [hpart]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    rw [sum_const, nsmul_eq_mul]
    have hsub_fib : A_set.filter (fun pq => X - pq.1 * pq.2 = n) ⊆
        (P_set ×ˢ Q_set).filter (fun pq => pq.1 * pq.2 = X - n) := by
      intro pq hpq
      obtain ⟨hA, heq⟩ := mem_filter.mp hpq
      obtain ⟨hPQ, hlt, _⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨hPQ, by omega⟩
    have hc2 : (A_set.filter (fun pq => X - pq.1 * pq.2 = n)).card ≤ 2 :=
      (card_le_card hsub_fib).trans (semiprime_representation_card_le_two P_set Q_set hP hQ (X - n))
    have hcr : ((A_set.filter (fun pq => X - pq.1 * pq.2 = n)).card : ℝ) ≤ 2 := by exact_mod_cast hc2
    calc ((A_set.filter (fun pq => X - pq.1 * pq.2 = n)).card : ℝ) *
            (9 * (Real.log X) ^ 2 * (tau n) ^ 2)
        ≤ 2 * (9 * (Real.log X) ^ 2 * (tau n) ^ 2) :=
          mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = 18 * (Real.log X) ^ 2 * (tau n) ^ 2 := by ring
  refine hfiber.trans ?_
  have hHX : H X ≤ 2 * Real.log X := by unfold H; linarith
  rw [← mul_sum]
  calc 18 * (Real.log X) ^ 2 * (∑ n ∈ Icc 1 X, (tau n) ^ 2)
      ≤ 18 * (Real.log X) ^ 2 * ((X : ℝ) * (H X) ^ 3) :=
        mul_le_mul_of_nonneg_left (VaughanDivisors.square X) (by positivity)
    _ ≤ 18 * (Real.log X) ^ 2 * ((X : ℝ) * (2 * Real.log X) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos X) hHX 3) (Nat.cast_nonneg X))
          (by positivity)
    _ = 144 * (X : ℝ) * (Real.log X) ^ 5 := by ring

/-- Unconditional ZFC dyadic slice projective Gram diagonal bound (`Paper 7`, Theorem 1.4(vi), line 197):
    whenever `|Q_2| ≤ C_Q * X / (P * log X)` and `P ≥ X^{1/4}`,
    `(|Q_2| * Tr G^II)^{1/2} * log X ≤ 12 * √C_Q * X * P^{-1/2} * (log X)^3 ≤ 12 * √C_Q * X^{7/8} * (log X)^3`. -/
theorem projective_gram_diagonal_X78_zfc {X U₁ V₁ P : ℕ} {C_Q : ℝ}
    (hx1 : 1 ≤ X) (hl : 1 ≤ Real.log X) (hCQ : 0 ≤ C_Q)
    (hP_lo : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (P : ℝ))
    (P_set Q_set : Finset ℕ) (hP : ∀ p ∈ P_set, p.Prime) (hQ : ∀ q ∈ Q_set, q.Prime)
    (hQ_card : (Q_set.card : ℝ) ≤ C_Q * (X : ℝ) / ((P : ℝ) * Real.log X)) :
    Real.sqrt ((Q_set.card : ℝ) *
        GoldbachZfcReduction.gramDiagTrace P_set Q_set (gramAmplitudeII X U₁ V₁)) * Real.log X ≤
      12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 3 ∧
    12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 3 ≤
      12 * Real.sqrt C_Q * (X : ℝ) ^ (7 / 8 : ℝ) * (Real.log X) ^ 3 := by
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  have hXp : (0 : ℝ) < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (Real.rpow_pos_of_pos hXp _) hP_lo
  have htr_nn : 0 ≤ GoldbachZfcReduction.gramDiagTrace P_set Q_set (gramAmplitudeII X U₁ V₁) :=
    sum_nonneg fun p _ => sum_nonneg fun q _ => mul_self_nonneg _
  have htr := gram_diagonal_trace_zfc_bound (U₁ := U₁) (V₁ := V₁) hl P_set Q_set hP hQ
  have hprod : (Q_set.card : ℝ) *
      GoldbachZfcReduction.gramDiagTrace P_set Q_set (gramAmplitudeII X U₁ V₁) ≤
      (12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 2) ^ 2 := by
    calc (Q_set.card : ℝ) *
            GoldbachZfcReduction.gramDiagTrace P_set Q_set (gramAmplitudeII X U₁ V₁)
        ≤ (C_Q * (X : ℝ) / ((P : ℝ) * Real.log X)) * (144 * (X : ℝ) * (Real.log X) ^ 5) :=
          mul_le_mul hQ_card htr htr_nn (by positivity)
      _ = 144 * C_Q * (X : ℝ) ^ 2 * ((P : ℝ)⁻¹) * (Real.log X) ^ 4 := by
          field_simp [hP_pos.ne', hlog_pos.ne']; ring
      _ = (12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 2) ^ 2 := by
          have hP_sq : ((P : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (P : ℝ)⁻¹ := by
            rw [← Real.rpow_two, ← Real.rpow_mul hP_pos.le,
              show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
          have hC_sq : (Real.sqrt C_Q) ^ 2 = C_Q := Real.sq_sqrt hCQ
          calc 144 * C_Q * (X : ℝ) ^ 2 * ((P : ℝ)⁻¹) * (Real.log X) ^ 4
              = 12 ^ 2 * (Real.sqrt C_Q) ^ 2 * (X : ℝ) ^ 2 *
                  (((P : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) * ((Real.log X) ^ 2) ^ 2 := by
                rw [hC_sq, hP_sq]; ring
            _ = _ := by ring
  have hrhs1_nn : 0 ≤ 12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 2 := by
    positivity
  have hsqrt1 : Real.sqrt ((Q_set.card : ℝ) *
      GoldbachZfcReduction.gramDiagTrace P_set Q_set (gramAmplitudeII X U₁ V₁)) ≤
      12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 2 := by
    rw [← Real.sqrt_sq hrhs1_nn]
    exact Real.sqrt_le_sqrt hprod
  refine ⟨?_, ?_⟩
  · calc Real.sqrt ((Q_set.card : ℝ) * _) * Real.log X
        ≤ (12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 2) * Real.log X :=
          mul_le_mul_of_nonneg_right hsqrt1 hlog_pos.le
      _ = _ := by ring
  · have hP_inv : (P : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hXp.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hXp _) ?_
      calc (X : ℝ) ^ (1 / 8 : ℝ) = ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hXp.le]; norm_num
        _ ≤ (P : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hXp.le _) hP_lo (by norm_num)
    have hX78 : (X : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) = (X : ℝ) ^ (7 / 8 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXp]; norm_num
    calc 12 * Real.sqrt C_Q * (X : ℝ) * (P : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log X) ^ 3
        ≤ 12 * Real.sqrt C_Q * (X : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (Real.log X) ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP_inv (by positivity)) (by positivity)
      _ = 12 * Real.sqrt C_Q * (X : ℝ) ^ (7 / 8 : ℝ) * (Real.log X) ^ 3 := by
          rw [mul_assoc (12 * Real.sqrt C_Q) (X : ℝ), hX78]

/-- The projective cross-ratio phase `Φ_{p, q}(u) = log((1 - u) / (1 - (q/p) u))`
    (`Paper 7`, Theorem 1.4(vi), line 197). -/
def crossRatioPhase (p q u : ℝ) : ℝ :=
  Real.log ((1 - u) / (1 - (q / p) * u))

/-- Exact derivative and strict nonvanishing of `crossRatioPhase p q` for `p ≠ q`
    (`Paper 7`, Theorem 1.4(vi), line 197). -/
theorem cross_ratio_phase_hasDerivAt {p q u : ℝ}
    (hp : p ≠ 0) (hpq : p ≠ q) (hu1 : u < 1) (hu2 : (q / p) * u < 1) :
    HasDerivAt (crossRatioPhase p q) (((q / p) - 1) / ((1 - u) * (1 - (q / p) * u))) u ∧
    deriv (crossRatioPhase p q) u ≠ 0 := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - (q / p) * u := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have hd2 : HasDerivAt (fun x : ℝ => 1 - (q / p) * x) (-(q / p)) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (q / p))
  have hdiv : HasDerivAt (fun x : ℝ => (1 - x) / (1 - (q / p) * x))
      (((-1) * (1 - (q / p) * u) - (1 - u) * (-(q / p))) / (1 - (q / p) * u) ^ 2) u :=
    hd1.div hd2 h2.ne'
  have hlog := hdiv.log (div_pos h1 h2).ne'
  have halg : (((-1) * (1 - (q / p) * u) - (1 - u) * (-(q / p))) / (1 - (q / p) * u) ^ 2) /
      ((1 - u) / (1 - (q / p) * u)) =
      ((q / p) - 1) / ((1 - u) * (1 - (q / p) * u)) := by
    generalize q / p = r at h2 ⊢
    field_simp [h1.ne', h2.ne']; ring
  rw [halg] at hlog
  have hhd : HasDerivAt (crossRatioPhase p q) (((q / p) - 1) / ((1 - u) * (1 - (q / p) * u))) u :=
    hlog
  refine ⟨hhd, ?_⟩
  rw [hhd.deriv]
  have hnum_ne : (q / p) - 1 ≠ 0 := by
    intro h0
    have : q / p = 1 := sub_eq_zero.mp h0
    exact hpq ((div_eq_one_iff_eq hp).mp this).symm
  exact div_ne_zero hnum_ne (mul_ne_zero h1.ne' h2.ne')

/- ### 4. Continuous Heisenberg Uncertainty & Bilateral Goldbach Reductions (`Theorem 1.4(v), (vii)`) -/

/-- Exact Selberg energy integral `E(P_n) = ∫_0^1 (P_n'(t))^2 dt = n^2 / (2n - 1)` for `P_n(t) = 1 - t^n`. -/
theorem power_profile_energy_integral {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, (-(n : ℝ) * t ^ (n - 1)) ^ 2) =
      (n : ℝ) ^ 2 / (2 * (n : ℝ) - 1) := by
  have heq : (fun t : ℝ => (-(n : ℝ) * t ^ (n - 1)) ^ 2) =
      (fun t : ℝ => (n : ℝ) ^ 2 * t ^ (2 * n - 2)) := by
    funext t
    have hexp : (t ^ (n - 1)) ^ 2 = t ^ (2 * n - 2) := by
      rw [← pow_mul]; congr 1; omega
    calc (-(n : ℝ) * t ^ (n - 1)) ^ 2 = (n : ℝ) ^ 2 * (t ^ (n - 1)) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 * t ^ (2 * n - 2) := by rw [hexp]
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  have hcast : ((2 * n - 2 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul]; push_cast; ring
  rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hcast]
  ring

/-- Exact ultra-skew semiprime integral `I_skew(P_n) = ∫_0^1 (1 - P_n(t))^2 / t dt = 1 / (2n)`
    for `P_n(t) = 1 - t^n` (`(1 - P_n(t))^2 / t = t^{2n - 1}`). -/
theorem power_profile_skew_integral {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, t ^ (2 * n - 1)) = 1 / (2 * (n : ℝ)) := by
  rw [integral_pow]
  have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]; push_cast; ring
  rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hcast]

/-- Strict continuous Heisenberg uncertainty inequality on `C^1([0, 1])`
    (`Paper 7`, Theorem 1.4(vii), line 202 & line 366):
    for any `C^1` profile `P : ℝ → ℝ` with `P 0 = 1`, `P 1 = 0`, and continuous
    skew density `(1 - P t)^2 / t` on `[0, 1]`,
    `1 / 4 < (∫_0^1 (P'(t))^2 dt) * (∫_0^1 g(t) dt)` where `g(t) = (1 - P(t))^2 / t` on `(0, 1]`. -/
theorem continuous_heisenberg_uncertainty_strict
    (P g : ℝ → ℝ)
    (hP_c1 : ContDiff ℝ 1 P)
    (hP0 : P 0 = 1) (hP1 : P 1 = 0)
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g t = (1 - P t) ^ 2 / t) :
    (1 / 4 : ℝ) < (∫ t in (0 : ℝ)..1, (deriv P t) ^ 2) * (∫ t in (0 : ℝ)..1, g t) := by
  have hdP_cont : Continuous (deriv P) := hP_c1.continuous_deriv le_rfl
  have hdiffP : ∀ x : ℝ, DifferentiableAt ℝ P x := fun x =>
    (hP_c1.differentiable le_rfl).differentiableAt
  -- 1. FTC on `Q(t)^2 = (1 - P(t))^2`: `∫_0^1 2 * (1 - P t) * (-deriv P t) dt = 1`
  let Q2 (t : ℝ) : ℝ := (1 - P t) ^ 2
  let q_deriv (t : ℝ) : ℝ := 2 * (1 - P t) * (-deriv P t)
  have hQ2_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Q2 (q_deriv x) x := by
    intro x _
    have hp := (hdiffP x).hasDerivAt
    have h1p : HasDerivAt (fun t => 1 - P t) (0 - deriv P x) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hp
    have hsq : HasDerivAt Q2 ((2 : ℕ) * (1 - P x) ^ (2 - 1) * (0 - deriv P x)) x := h1p.pow 2
    exact hsq.congr_deriv (by dsimp [q_deriv]; ring)
  have hq_cont : Continuous q_deriv :=
    (continuous_const.mul (continuous_const.sub hP_c1.continuous)).mul hdP_cont.neg
  have hftc : (∫ t in (0 : ℝ)..1, q_deriv t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ2_deriv (hq_cont.intervalIntegrable 0 1)]
    dsimp [Q2]; rw [hP1, hP0]; norm_num
  -- 2. Strict positivity of `∫_0^1 (1 - t) * (deriv P t)^2 dt` via Rolle/MVT (`deriv P t₀ = -1`)
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_deriv_eq_slope P zero_lt_one
    hP_c1.continuous.continuousOn (fun x _ => hdiffP x |>.differentiableWithinAt)
  rw [hP1, hP0] at ht₀_eq
  have hdt₀ : deriv P t₀ = -1 := by linarith
  let rem (t : ℝ) : ℝ := (1 - t) * (deriv P t) ^ 2
  have hrem_cont : Continuous rem := (continuous_const.sub continuous_id).mul (hdP_cont.pow 2)
  have hrem_pos : 0 < ∫ t in (0 : ℝ)..1, rem t := by
    apply intervalIntegral.integral_pos zero_lt_one hrem_cont.continuousOn
    · intro t ht; dsimp [rem]
      exact mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
    · refine ⟨t₀, Set.Ioo_subset_Icc_self ht₀_mem, ?_⟩
      dsimp [rem]; rw [hdt₀]; nlinarith [ht₀_mem.1, ht₀_mem.2]
  -- 3. Pointwise AM-GM on `[0, 1]`: for any `c > 0`, `q_deriv t ≤ c * g t + (1 / c) * (t * (deriv P t)^2)`
  let E := ∫ t in (0 : ℝ)..1, (deriv P t) ^ 2
  let Ew := ∫ t in (0 : ℝ)..1, t * (deriv P t) ^ 2
  let Isk := ∫ t in (0 : ℝ)..1, g t
  have hE_split : E = Ew + ∫ t in (0 : ℝ)..1, rem t := by
    dsimp only [E, Ew, rem]
    have hi1 : IntervalIntegrable (fun t : ℝ => t * (deriv P t) ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_id'.mul (hdP_cont.pow 2)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ => (1 - t) * (deriv P t) ^ 2) MeasureTheory.volume 0 1 :=
      hrem_cont.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hEw_lt_E : Ew < E := by linarith
  have hEw_nn : 0 ≤ Ew := intervalIntegral.integral_nonneg zero_le_one
    fun t ht => mul_nonneg ht.1 (sq_nonneg _)
  have hamgm : ∀ c : ℝ, 0 < c → 1 ≤ c * Isk + (1 / c) * Ew := by
    intro c hc
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        q_deriv t ≤ c * g t + (1 / c) * (t * (deriv P t) ^ 2) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        dsimp [q_deriv]; rw [hP0, sub_self, mul_zero, zero_mul]
        have hg0 := hg_nn 0 ⟨le_rfl, zero_le_one⟩
        positivity
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        rw [hg_eq t ⟨ht_pos, ht.2⟩]
        dsimp [q_deriv]
        have hsq : 0 ≤ (Real.sqrt (c / t) * (1 - P t) - Real.sqrt (t / c) * (-deriv P t)) ^ 2 :=
          sq_nonneg _
        have h1 : (Real.sqrt (c / t)) ^ 2 = c / t := Real.sq_sqrt (by positivity)
        have h2 : (Real.sqrt (t / c)) ^ 2 = t / c := Real.sq_sqrt (by positivity)
        have h3 : Real.sqrt (c / t) * Real.sqrt (t / c) = 1 := by
          rw [← Real.sqrt_mul (by positivity),
            show (c / t) * (t / c) = 1 by field_simp [hc.ne', ht_pos.ne'], Real.sqrt_one]
        have hexp : (Real.sqrt (c / t) * (1 - P t) - Real.sqrt (t / c) * (-deriv P t)) ^ 2 =
            (c / t) * (1 - P t) ^ 2 + (t / c) * (deriv P t) ^ 2 -
              2 * (1 - P t) * (-deriv P t) := by
          calc (Real.sqrt (c / t) * (1 - P t) - Real.sqrt (t / c) * (-deriv P t)) ^ 2
              = (Real.sqrt (c / t)) ^ 2 * (1 - P t) ^ 2 +
                  (Real.sqrt (t / c)) ^ 2 * (-deriv P t) ^ 2 -
                  2 * (Real.sqrt (c / t) * Real.sqrt (t / c)) * (1 - P t) * (-deriv P t) := by ring
            _ = _ := by rw [h1, h2, h3]; ring
        rw [hexp] at hsq
        have hrew1 : (c / t) * (1 - P t) ^ 2 = c * ((1 - P t) ^ 2 / t) := by ring
        have hrew2 : (t / c) * (deriv P t) ^ 2 = (1 / c) * (t * (deriv P t) ^ 2) := by ring
        linarith
    have hint1 : IntervalIntegrable (fun t => c * g t) MeasureTheory.volume 0 1 :=
      (continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun t => (1 / c) * (t * (deriv P t) ^ 2)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_id'.mul (hdP_cont.pow 2))).intervalIntegrable 0 1
    have hmono_int := intervalIntegral.integral_mono_on zero_le_one
      (hq_cont.intervalIntegrable 0 1) (hint1.add hint2) hpt
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono_int
    rwa [hftc] at hmono_int
  -- 4. Deduce `0 < Isk`, optimize at `c = 1 / (2 * Isk)`, and use `Ew < E`
  have hIsk_nn : 0 ≤ Isk := intervalIntegral.integral_nonneg zero_le_one hg_nn
  have hIsk_pos : 0 < Isk := by
    by_contra hnot
    have hI0 : Isk = 0 := le_antisymm (not_lt.mp hnot) hIsk_nn
    have hbad := hamgm (Ew + 1) (by linarith)
    rw [hI0, mul_zero, zero_add] at hbad
    have hlt1 : (1 / (Ew + 1)) * Ew < 1 := by
      rw [one_div, inv_mul_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hopt := hamgm (1 / (2 * Isk)) (by positivity)
  have hc1 : (1 / (2 * Isk)) * Isk = 1 / 2 := by field_simp [hIsk_pos.ne']; ring
  have hc2 : (1 / (1 / (2 * Isk))) * Ew = 2 * Ew * Isk := by field_simp [hIsk_pos.ne']; ring
  rw [hc1, hc2] at hopt
  have hquarter : (1 / 4 : ℝ) ≤ Ew * Isk := by linarith
  have hstrict : Ew * Isk < E * Isk := mul_lt_mul_of_pos_right hEw_lt_E hIsk_pos
  exact lt_of_le_of_lt hquarter hstrict

/-- Bilateral degree-equalization convexity (`Paper 7`, Theorem 1.4(vii), line 202):
    `1 / (2 n_L) + 1 / (2 n_R) ≥ 2 / (n_L + n_R)` with equality iff `n_L = n_R`. -/
theorem bilateral_degree_equalization_convexity {n_L n_R : ℝ}
    (hL : 0 < n_L) (hR : 0 < n_R) :
    2 / (n_L + n_R) ≤ 1 / (2 * n_L) + 1 / (2 * n_R) ∧
    (2 / (n_L + n_R) = 1 / (2 * n_L) + 1 / (2 * n_R) ↔ n_L = n_R) := by
  have hsum : 0 < n_L + n_R := add_pos hL hR
  have hdiff : (1 / (2 * n_L) + 1 / (2 * n_R)) - 2 / (n_L + n_R) =
      (n_L - n_R) ^ 2 / (2 * n_L * n_R * (n_L + n_R)) := by
    field_simp [hL.ne', hR.ne', hsum.ne']; ring
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (n_L - n_R) ^ 2 / (2 * n_L * n_R * (n_L + n_R)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  · constructor
    · intro heq
      have h0 : (n_L - n_R) ^ 2 / (2 * n_L * n_R * (n_L + n_R)) = 0 := by linarith
      have hsq0 : (n_L - n_R) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right (by positivity : (2 * n_L * n_R * (n_L + n_R)) ≠ 0)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · rintro rfl
      have : (n_L - n_L) ^ 2 / (2 * n_L * n_L * (n_L + n_L)) = 0 := by simp
      linarith

/-- Replacing `Λ(n)` by `Λ(n) * W_L(n)` on the left factor alters the coprime squarefree
    composite-only Goldbach sum by at most `O((T_L + √X) (log X)^258)` unconditionally in ZFC. -/
theorem left_presieve_prime_invariance {X T_L T U V Y : ℕ}
    (hl : 1 ≤ Real.log X) (hTL1 : 1 ≤ T_L) (hTL_X : T_L ≤ X)
    (ρ_L ρ : ℕ → ℝ) (hρL1 : ρ_L 1 = 1)
    (hρL_sf : ∀ u, ¬ Squarefree u → ρ_L u = 0)
    (hρL_bd : ∀ u ∈ Icc 1 T_L, |ρ_L u| ≤ 1)
    (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1) :
    let W_L := boundedSqPresieve T_L ρ_L
    let W := boundedSqPresieve T ρ
    let S_good := (Icc 1 (X - 2)).filter
      (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
    |(∑ n ∈ S_good, vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) -
     (∑ n ∈ S_good, (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n))| ≤
      25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
        (Real.log X) ^ 130 := by
  intro W_L W S_good
  have hlog_pos : 0 < Real.log X := by linarith
  have hdiff :
      (∑ n ∈ S_good, vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) -
      (∑ n ∈ S_good, (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)) =
      ∑ n ∈ S_good.filter (fun n => n ≤ T_L ∨ (IsPrimePow n ∧ ¬ n.Prime)),
        vonMangoldt n * (1 - W_L n) * W (X - n) * K_UVY U V Y (X - n) := by
    rw [← sum_sub_distrib]
    have h1 : (∑ n ∈ S_good,
        (vonMangoldt n * W (X - n) * K_UVY U V Y (X - n) -
          (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n))) =
        ∑ n ∈ S_good, vonMangoldt n * (1 - W_L n) * W (X - n) * K_UVY U V Y (X - n) :=
      sum_congr rfl fun _ _ => by ring
    rw [h1]
    symm; apply sum_subset (filter_subset _ _)
    intro n hn hnot
    rw [mem_filter] at hnot
    by_cases hpp : IsPrimePow n
    · have hgt : T_L < n := by
        by_contra hle; exact hnot ⟨hn, Or.inl (not_lt.mp hle)⟩
      have hpr : n.Prime := by
        by_contra hnp; exact hnot ⟨hn, Or.inr ⟨hpp, hnp⟩⟩
      have hW1 : W_L n = 1 :=
        presieve_rough_eq_one hTL1 hpr.pos ρ_L hρL1 fun p hp hpTL hdvd => by
          have heq := (hpr.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
          omega
      rw [hW1, sub_self]; ring
    · rw [vonMangoldt_eq_zero_iff.mpr hpp]; ring
  rw [hdiff]
  let S_exc := S_good.filter (fun n => n ≤ T_L ∨ (IsPrimePow n ∧ ¬ n.Prime))
  -- For every `n ∈ S_exc` with `vonMangoldt n ≠ 0`, `n` is a prime power so `W_L n ≤ 4`, `|1 - W_L n| ≤ 4`
  have hpt : ∀ n ∈ S_exc,
      |vonMangoldt n * (1 - W_L n) * W (X - n) * K_UVY U V Y (X - n)| ≤
        25 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by
    intro n hn
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
      have hWL4 : W_L n ≤ 4 := by
        rw [← hpk]; unfold W_L boundedSqPresieve
        have heq_sf : (∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T_L), ρ_L u) =
            ∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T_L ∧ Squarefree u), ρ_L u := by
          simp only [sum_filter]; refine sum_congr rfl fun u _ => ?_
          by_cases h1' : u ≤ T_L
          · by_cases hsf' : Squarefree u <;> simp [h1', hsf', hρL_sf]
          · simp [h1']
        have hsub : (p ^ k).divisors.filter (fun u => u ≤ T_L ∧ Squarefree u) ⊆ {1, p} := by
          intro u hu
          obtain ⟨hd, _, hsf_u⟩ := mem_filter.mp hu
          obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
          by_cases hj0 : j = 0
          · subst hj0; simp
          · by_cases hj1 : j = 1
            · subst hj1; simp
            · exfalso
              exact Nat.Prime.ne_one hp
                (Nat.isUnit_iff.mp (hsf_u p (by rw [← sq]; exact Nat.pow_dvd_pow p (by omega))))
        have h1 : |∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T_L ∧ Squarefree u), ρ_L u| ≤ 2 := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρL_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2.1⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one]
          exact_mod_cast (card_le_card hsub).trans (card_insert_le 1 {p})
        rw [heq_sf, ← sq_abs]
        calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 := by norm_num
      have hWL_nn : 0 ≤ W_L n := sq_nonneg _
      have h1W : |1 - W_L n| ≤ 5 := by rw [abs_le]; constructor <;> linarith
      obtain ⟨hsg, _⟩ := mem_filter.mp hn
      obtain ⟨hI, _⟩ := mem_filter.mp hsg
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
      have hm1 : 1 ≤ X - n := by omega
      have hmX : X - n ≤ X := Nat.sub_le X n
      have hL1 : vonMangoldt n ≤ Real.log X :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
      have hW_t : W (X - n) ≤ (tau (X - n)) ^ 2 := by
        unfold W boundedSqPresieve
        have hb : |∑ u ∈ (X - n).divisors.filter (fun u => u ≤ T), ρ u| ≤ tau (X - n) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hW_abs : |W (X - n)| = W (X - n) := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, hW_abs]
      calc vonMangoldt n * |1 - W_L n| * W (X - n) * |K_UVY U V Y (X - n)|
          ≤ Real.log X * 5 * (tau (X - n)) ^ 2 * (5 * (tau (X - n)) ^ 2 * Real.log X) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hL1 h1W (abs_nonneg _) hlog_pos.le) hW_t (sq_nonneg _) (by positivity))
              (K_UVY_abs_le_tau_sq hl hm1 hmX) (abs_nonneg _) (by positivity)
        _ = 25 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by ring
    · rw [vonMangoldt_eq_zero_iff.mpr hpp]; simp; positivity
  -- Bound `S_exc.card ≤ T_L + 2 * √X` using `DeletedPowers.proper_count` (`ProperMass` / `Cand2`)
  have hcard_exc : (S_exc.card : ℝ) ≤ (T_L : ℝ) + 2 * (Nat.sqrt X : ℝ) := by
    let A₁ := Icc 1 T_L
    let A₂ := (Icc 1 X).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
    have hsub_u : S_exc ⊆ A₁ ∪ A₂ := by
      intro n hn
      obtain ⟨hsg, hor⟩ := mem_filter.mp hn
      obtain ⟨hI, _⟩ := mem_filter.mp hsg
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
      rcases hor with hle | hprp
      · exact mem_union_left _ (mem_Icc.mpr ⟨hn1, hle⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hn2.trans (Nat.sub_le X 2)⟩, hprp⟩)
    -- Proper prime powers `p^k ≤ X` (`k ≥ 2`) have `p^(k - 1)`? Even simpler: map `p^k` (`k ≥ 2`) to
    -- `(if Even k then 0 else 1, p ^ (k / 2))` in `{0, 1} × Icc 1 (Nat.sqrt X)`.
    have hA2_card : A₂.card ≤ 2 * Nat.sqrt X := by
      have hmin_p : ∀ {q j : ℕ}, q.Prime → 0 < j → (q ^ j).minFac = q := by
        intro q j hq hj
        have hne1 : q ^ j ≠ 1 := (Nat.one_lt_pow hj.ne' hq.one_lt).ne'
        have hmf_pr : (q ^ j).minFac.Prime := Nat.minFac_prime hne1
        have hdvd : (q ^ j).minFac ∣ q := hmf_pr.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ j))
        exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hmf_pr.ne_one
      let f_pp (n : ℕ) : ℕ × ℕ :=
        if h : IsPrimePow n then
          let p := n.minFac
          let k := n.factorization p
          (k % 2, p ^ (k / 2))
        else (0, 0)
      have himg_sub : A₂.image f_pp ⊆ Icc 0 1 ×ˢ Icc 1 (Nat.sqrt X) := by
        intro z hz
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
        obtain ⟨hIX, hpp, hnp⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnX⟩ := mem_Icc.mp hIX
        dsimp only [f_pp]; rw [dif_pos hpp]
        obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
        have hk2 : 2 ≤ k := by
          by_contra hlt; have : k = 1 := by omega
          rw [← hpk, this, pow_one] at hnp; exact hnp hp
        have hmin : n.minFac = p := by rw [← hpk]; exact hmin_p hp hk
        have hfac : n.factorization p = k := by
          rw [← hpk, hp.factorization_pow, Finsupp.single_eq_same]
        rw [hmin, hfac]
        have hpsq : p ^ (k / 2) ≤ Nat.sqrt X := by
          rw [Nat.le_sqrt]
          calc p ^ (k / 2) * p ^ (k / 2) = p ^ (2 * (k / 2)) := by rw [← pow_add, two_mul]
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.mul_div_le k 2)
            _ = n := hpk
            _ ≤ X := hnX
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
          mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hpsq⟩⟩
      have hinj_pp : Set.InjOn f_pp A₂ := by
        intro n₁ h₁ n₂ h₂ heq
        obtain ⟨_, hpp₁, hnp₁⟩ := mem_filter.mp h₁
        obtain ⟨_, hpp₂, hnp₂⟩ := mem_filter.mp h₂
        dsimp only [f_pp] at heq
        rw [dif_pos hpp₁, dif_pos hpp₂] at heq
        obtain ⟨p₁, k₁, hp₁, hk₁, hpk₁⟩ := (isPrimePow_nat_iff n₁).mp hpp₁
        obtain ⟨p₂, k₂, hp₂, hk₂, hpk₂⟩ := (isPrimePow_nat_iff n₂).mp hpp₂
        have hk₁2 : 2 ≤ k₁ := by
          by_contra hlt; have : k₁ = 1 := by omega
          rw [← hpk₁, this, pow_one] at hnp₁; exact hnp₁ hp₁
        have hk₂2 : 2 ≤ k₂ := by
          by_contra hlt; have : k₂ = 1 := by omega
          rw [← hpk₂, this, pow_one] at hnp₂; exact hnp₂ hp₂
        have hm₁ : n₁.minFac = p₁ := by rw [← hpk₁]; exact hmin_p hp₁ hk₁
        have hm₂ : n₂.minFac = p₂ := by rw [← hpk₂]; exact hmin_p hp₂ hk₂
        have hf₁ : n₁.factorization p₁ = k₁ := by rw [← hpk₁, hp₁.factorization_pow, Finsupp.single_eq_same]
        have hf₂ : n₂.factorization p₂ = k₂ := by rw [← hpk₂, hp₂.factorization_pow, Finsupp.single_eq_same]
        rw [hm₁, hm₂, hf₁, hf₂, Prod.mk.injEq] at heq
        obtain ⟨hmod, hpow⟩ := heq
        have hd₁_pos : 1 ≤ k₁ / 2 := by omega
        have hp_eq : p₁ = p₂ := by
          have hdvd : p₁ ∣ p₂ ^ (k₂ / 2) := by
            rw [← hpow]; exact dvd_pow_self p₁ (by omega)
          exact (hp₂.eq_one_or_self_of_dvd p₁ (hp₁.dvd_of_dvd_pow hdvd)).resolve_left hp₁.ne_one
        subst hp_eq
        have hdiv_eq : k₁ / 2 = k₂ / 2 := Nat.pow_right_injective hp₁.two_le hpow
        have hk_eq : k₁ = k₂ := by omega
        rw [← hpk₁, ← hpk₂, hk_eq]
      rw [← card_image_of_injOn hinj_pp]
      exact (card_le_card himg_sub).trans (by simp [card_product, Nat.card_Icc])
    have hc_u : S_exc.card ≤ T_L + 2 * Nat.sqrt X :=
      (card_le_card hsub_u).trans ((card_union_le A₁ A₂).trans
        (Nat.add_le_add (by simp [A₁, Nat.card_Icc, show T_L + 1 - 1 = T_L by omega]) hA2_card))
    exact_mod_cast hc_u
  have hcs_exc := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq S_exc
    (fun n => (tau (X - n)) ^ 4)
  have hinj_exc : Set.InjOn (fun n => X - n) S_exc := by
    intro n₁ h₁ n₂ h₂ heq; dsimp at heq
    have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
    have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2
    omega
  have hsum8 : (∑ n ∈ S_exc, ((tau (X - n)) ^ 4) ^ 2) ≤ (X : ℝ) * (2 * Real.log X) ^ 256 := by
    have himg : (∑ n ∈ S_exc, ((tau (X - n)) ^ 4) ^ 2) ≤ ∑ m ∈ Icc 1 X, (tau m) ^ 8 := by
      have heq8 : (∑ n ∈ S_exc, ((tau (X - n)) ^ 4) ^ 2) = ∑ n ∈ S_exc, (tau (X - n)) ^ 8 :=
        sum_congr rfl fun _ _ => by ring
      rw [heq8, ← sum_image (f := fun m => (tau m) ^ 8) hinj_exc]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
      exact mem_Icc.mpr ⟨by omega, Nat.sub_le X n⟩
    exact himg.trans ((tau_pow_sum 8 X).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 256) (Nat.cast_nonneg X)))
  have hsq_bound : (25 * (Real.log X) ^ 2 * ∑ n ∈ S_exc, (tau (X - n)) ^ 4) ^ 2 ≤
      (25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
        (Real.log X) ^ 130) ^ 2 := by
    have h1 : (∑ n ∈ S_exc, (tau (X - n)) ^ 4) ^ 2 ≤
        ((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * ((X : ℝ) * (2 * Real.log X) ^ 256) :=
      hcs_exc.trans (mul_le_mul hcard_exc hsum8
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hsq_rt : (Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ))) ^ 2 =
        ((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hrhs_eq : (25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
        (Real.log X) ^ 130) ^ 2 =
        625 * (Real.log X) ^ 4 *
          (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * ((X : ℝ) * (2 * Real.log X) ^ 256)) := by
      rw [mul_pow, mul_pow, mul_pow, hsq_rt, mul_pow (2 : ℝ) (Real.log X) 256,
        ← pow_mul (2 : ℝ) 128 2, show 128 * 2 = 256 by norm_num]
      ring
    rw [hrhs_eq]
    calc (25 * (Real.log X) ^ 2 * ∑ n ∈ S_exc, (tau (X - n)) ^ 4) ^ 2
        = 625 * (Real.log X) ^ 4 * (∑ n ∈ S_exc, (tau (X - n)) ^ 4) ^ 2 := by ring
      _ ≤ 625 * (Real.log X) ^ 4 *
            (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * ((X : ℝ) * (2 * Real.log X) ^ 256)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hnn_l : 0 ≤ 25 * (Real.log X) ^ 2 * ∑ n ∈ S_exc, (tau (X - n)) ^ 4 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have hnn_r : 0 ≤ 25 * (2 : ℝ) ^ 128 *
      Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) * (Real.log X) ^ 130 := by
    positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [← mul_sum, ← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
  exact Real.sqrt_le_sqrt hsq_bound

/-- Explicit bilateral Type-I correlation annihilation premise (`Paper 7`, Theorem 1.4(v), `eq:bilateral-typeI-kill`). -/
def BilateralTypeIPremise (X U₁ V₁ U V Y : ℕ) (W : ℕ → ℝ) (E : ℝ) : Prop :=
  |∑ m ∈ (Icc 2 (X - 1)).filter
      (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card),
    lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m| ≤ E

/-- Exact algebraic reduction of `R(X) - S(X) X` to the mean-zero bilateral Type-II correlation
    on squarefree coprime `ω(m) ≥ 2` composites (`Paper 7`, Theorem 1.4(v), line 192). -/
theorem theorem14v_bilateral_typeII_reduction {X T U₁ V₁ U V Y : ℕ} {E₀ E₁ : ℝ}
    (hl : 1 ≤ Real.log X)
    (ρ : ℕ → ℝ) (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1)
    (hRX : |R X - ((X : ℝ) * singular X +
      ∑ n ∈ (Icc 1 (X - 2)).filter
          (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
        vonMangoldt n * boundedSqPresieve T ρ (X - n) * K_UVY U V Y (X - n))| ≤ E₀)
    (hTI : BilateralTypeIPremise X U₁ V₁ U V Y (boundedSqPresieve T ρ) E₁) :
    |R X - ((X : ℝ) * singular X +
      ∑ m ∈ (Icc 2 (X - 1)).filter
          (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card),
        lambdaTypeII U₁ V₁ (X - m) * boundedSqPresieve T ρ m * K_UVY U V Y m)| ≤
      E₀ + E₁ + 5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log X) ^ 130 := by
  let W := boundedSqPresieve T ρ
  have hlog_pos : 0 < Real.log X := by linarith
  have hre : (∑ n ∈ (Icc 1 (X - 2)).filter
        (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
      vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) =
      ∑ m ∈ (Icc 2 (X - 1)).filter
          (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card),
        vonMangoldt (X - m) * W m * K_UVY U V Y m := by
    refine sum_bij' (fun n _ => X - n) (fun m _ => X - m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      dsimp only
      obtain ⟨hI, hc⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hc⟩
    · intro m hm
      dsimp only
      obtain ⟨hI, hc⟩ := mem_filter.mp hm
      obtain ⟨hm2, hm1⟩ := mem_Icc.mp hI
      have hsub : X - (X - m) = m := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by simpa only [hsub] using hc⟩
    · intro n hn
      dsimp only
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1; omega
    · intro m hm
      dsimp only
      obtain ⟨hm2, hm1⟩ := mem_Icc.mp (mem_filter.mp hm).1; omega
    · intro n hn
      dsimp only
      have hsub : X - (X - n) = n := by
        obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1; omega
      rw [hsub]
  rw [hre] at hRX
  let M_good := (Icc 2 (X - 1)).filter
    (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card)
  have hsplit_v : (∑ m ∈ M_good, vonMangoldt (X - m) * W m * K_UVY U V Y m) =
      (∑ m ∈ M_good, lambdaSmall V₁ (X - m) * W m * K_UVY U V Y m) +
      (∑ m ∈ M_good, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m) +
      (∑ m ∈ M_good, lambdaTypeII U₁ V₁ (X - m) * W m * K_UVY U V Y m) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [vonMangoldt_vaughan_split U₁ V₁ (X - m)]; ring
  rw [hsplit_v] at hRX
  have hsm_bd : |∑ m ∈ M_good, lambdaSmall V₁ (X - m) * W m * K_UVY U V Y m| ≤
      5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log X) ^ 130 := by
    let M_sm := M_good.filter (fun m => X - m ≤ V₁)
    have hsupp : (∑ m ∈ M_good, lambdaSmall V₁ (X - m) * W m * K_UVY U V Y m) =
        ∑ m ∈ M_sm, lambdaSmall V₁ (X - m) * W m * K_UVY U V Y m := by
      symm; apply sum_subset (filter_subset _ _)
      intro m _ hnot; rw [mem_filter] at hnot
      have hgt : V₁ < X - m := by
        by_contra hle; exact hnot ⟨by assumption, not_lt.mp hle⟩
      unfold lambdaSmall smallLambda
      rw [VaughanIdentity.low_apply, if_neg (not_le.mpr hgt), zero_mul, zero_mul]
    rw [hsupp]
    have hpt : ∀ m ∈ M_sm,
        |lambdaSmall V₁ (X - m) * W m * K_UVY U V Y m| ≤
          5 * (Real.log X) ^ 2 * (tau m) ^ 4 := by
      intro m hm
      obtain ⟨hmg, _⟩ := mem_filter.mp hm
      obtain ⟨hI, _⟩ := mem_filter.mp hmg
      obtain ⟨hm2, hm1⟩ := mem_Icc.mp hI
      have hL1 : |lambdaSmall V₁ (X - m)| ≤ Real.log X :=
        (VaughanReduction.smalllambda_le V₁ (X - m)).trans
          (vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 1 ≤ X - m by omega))
              (by exact_mod_cast Nat.sub_le X m)))
      have hW_t : W m ≤ (tau m) ^ 2 := by
        unfold W boundedSqPresieve
        have hb : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ u| ≤ tau m := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hW_abs : |W m| = W m := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, abs_mul, hW_abs]
      calc |lambdaSmall V₁ (X - m)| * W m * |K_UVY U V Y m|
          ≤ Real.log X * (tau m) ^ 2 * (5 * (tau m) ^ 2 * Real.log X) :=
            mul_le_mul (mul_le_mul hL1 hW_t (sq_nonneg _) hlog_pos.le)
              (K_UVY_abs_le_tau_sq hl (by omega) (by omega)) (abs_nonneg _) (by positivity)
        _ = 5 * (Real.log X) ^ 2 * (tau m) ^ 4 := by ring
    have hcard_sm : (M_sm.card : ℝ) ≤ (V₁ : ℝ) := by
      have hinj : Set.InjOn (fun m => X - m) M_sm := by
        intro m₁ h₁ m₂ h₂ heq; dsimp at heq
        have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
        have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2
        omega
      have hsub_v : M_sm.image (fun m => X - m) ⊆ Icc 1 V₁ := by
        intro k hk; obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
        obtain ⟨hmg, hle⟩ := mem_filter.mp hm
        obtain ⟨hm2, hm1⟩ := mem_Icc.mp (mem_filter.mp hmg).1
        exact mem_Icc.mpr ⟨by omega, hle⟩
      have hnat : M_sm.card ≤ V₁ := by
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub_v).trans (by simp [Nat.card_Icc])
      exact_mod_cast hnat
    have hcs := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq M_sm (fun m => (tau m) ^ 4)
    have hsum8 : (∑ m ∈ M_sm, ((tau m) ^ 4) ^ 2) ≤ (X : ℝ) * (2 * Real.log X) ^ 256 := by
      have hsub_X : M_sm ⊆ Icc 1 X := fun m hm => by
        obtain ⟨hm2, hm1⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have heq8 : (∑ m ∈ M_sm, ((tau m) ^ 4) ^ 2) = ∑ m ∈ M_sm, (tau m) ^ 8 :=
        sum_congr rfl fun _ _ => by ring
      rw [heq8]
      exact (sum_le_sum_of_subset_of_nonneg hsub_X (fun _ _ _ => by positivity)).trans
        ((tau_pow_sum 8 X).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 256) (Nat.cast_nonneg X)))
    have hsq_b : (5 * (Real.log X) ^ 2 * ∑ m ∈ M_sm, (tau m) ^ 4) ^ 2 ≤
        (5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log X) ^ 130) ^ 2 := by
      have h1 : (∑ m ∈ M_sm, (tau m) ^ 4) ^ 2 ≤ (V₁ : ℝ) * ((X : ℝ) * (2 * Real.log X) ^ 256) :=
        hcs.trans (mul_le_mul hcard_sm hsum8 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hrt : (Real.sqrt ((V₁ : ℝ) * (X : ℝ))) ^ 2 = (V₁ : ℝ) * (X : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hrhs_eq : (5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log X) ^ 130) ^ 2 =
          25 * (Real.log X) ^ 4 * ((V₁ : ℝ) * ((X : ℝ) * (2 * Real.log X) ^ 256)) := by
        rw [mul_pow, mul_pow, mul_pow, hrt, mul_pow (2 : ℝ) (Real.log X) 256,
          ← pow_mul (2 : ℝ) 128 2, show 128 * 2 = 256 by norm_num]
        ring
      rw [hrhs_eq]
      calc (5 * (Real.log X) ^ 2 * ∑ m ∈ M_sm, (tau m) ^ 4) ^ 2
          = 25 * (Real.log X) ^ 4 * (∑ m ∈ M_sm, (tau m) ^ 4) ^ 2 := by ring
        _ ≤ 25 * (Real.log X) ^ 4 * ((V₁ : ℝ) * ((X : ℝ) * (2 * Real.log X) ^ 256)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hnn_l : 0 ≤ 5 * (Real.log X) ^ 2 * ∑ m ∈ M_sm, (tau m) ^ 4 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hnn_r : 0 ≤ 5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log X) ^ 130 := by
      positivity
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
    rw [← mul_sum, ← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
    exact Real.sqrt_le_sqrt hsq_b
  unfold BilateralTypeIPremise at hTI
  rw [abs_le] at hRX hTI hsm_bd ⊢
  constructor <;> linarith

/-- The left Type-I progression term `M_{I, L}(n) = W_L(n) (low(n, Y_L) - μ_I^{(U_L, V_L)}(n) log n)`
    isolated in `Paper 7`, Proof of Theorem 1.4(vii) (line 366). -/
def leftTypeIMain (U_L V_L Y_L : ℕ) (W_L : ℕ → ℝ) (n : ℕ) : ℝ :=
  W_L n * (WeightedPan.low n Y_L - muTypeI U_L V_L n * Real.log (n : ℝ))

/-- Exact pointwise decomposition `Λ(n) W_L(n) = M_{I, L}(n) + W_L(n) K_{U_L, V_L, Y_L}(n)`
    for all `n > Y_L` (`U_L ≤ Y_L`, `V_L ≤ Y_L`; `Paper 7`, Proof of Theorem 1.4(vii), line 366). -/
theorem left_presieved_pointwise_split {U_L V_L Y_L n : ℕ}
    (hUY : U_L ≤ Y_L) (hVY : V_L ≤ Y_L) (hYn : Y_L < n) (W_L : ℕ → ℝ) :
    vonMangoldt n * W_L n =
      leftTypeIMain U_L V_L Y_L W_L n + W_L n * K_UVY U_L V_L Y_L n := by
  unfold leftTypeIMain
  rw [K_UVY_gt_Y_eq hUY hVY hYn]
  ring

/-- Explicit left Type-I + left-squareful peel premise for `Paper 7`, Theorem 1.4(vii) (`line 366`). -/
def BilateralLeftPeelPremise
    (X U_L V_L Y_L U V Y : ℕ) (W_L W : ℕ → ℝ) (E_I E_sq : ℝ) : Prop :=
  let S_mid := (Icc 1 (X - 2)).filter
    (fun n => Y_L < n ∧ Nat.Coprime n X ∧
      Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  (|∑ n ∈ S_mid, leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)| ≤ E_I) ∧
  (|∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
      W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)| ≤ E_sq)

/-- Complete algebraic reduction to the Bilateral Pure-Composite Goldbach Representation
    (`Paper 7`, Theorem 1.4(vii), `eq:bilateral-pure-composite`, line 200):
    every prime summand on BOTH sides (`1 + k` and `k + 1` for all `k ≥ 1`) vanishes pointwise
    via `K_UVY_prime`, leaving strictly bilateral squarefree coprime `ω(n) ≥ 2 ∧ ω(m) ≥ 2`
    composites `n + m = X`. -/
theorem theorem14vii_bilateral_pure_composite_RX
    {X T_L U_L V_L Y_L T U V Y : ℕ} {E₀ E_I E_sq : ℝ}
    (hx1 : 1 ≤ X) (hl : 1 ≤ Real.log X) (hTL1 : 1 ≤ T_L) (hTL_X : T_L ≤ X)
    (hUL1 : 1 ≤ U_L) (hVL1 : 1 ≤ V_L) (hULY : U_L ≤ Y_L) (hVLY : V_L ≤ Y_L)
    (ρ_L ρ : ℕ → ℝ)
    (hρL1 : ρ_L 1 = 1)
    (hρL_sf : ∀ u, ¬ Squarefree u → ρ_L u = 0)
    (hρL_bd : ∀ u ∈ Icc 1 T_L, |ρ_L u| ≤ 1)
    (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1)
    (hRX : |R X - ((X : ℝ) * singular X +
      ∑ n ∈ (Icc 1 (X - 2)).filter
          (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card),
        vonMangoldt n * boundedSqPresieve T ρ (X - n) * K_UVY U V Y (X - n))| ≤ E₀)
    (hPeel : BilateralLeftPeelPremise X U_L V_L Y_L U V Y
      (boundedSqPresieve T_L ρ_L) (boundedSqPresieve T ρ) E_I E_sq) :
    let W_L := boundedSqPresieve T_L ρ_L
    let W := boundedSqPresieve T ρ
    |R X - ((X : ℝ) * singular X +
      ∑ n ∈ (Icc 2 (X - 2)).filter
          (fun n => Nat.Coprime (n * (X - n)) X ∧
            Squarefree n ∧ Squarefree (X - n) ∧
            2 ≤ n.primeFactors.card ∧ 2 ≤ (X - n).primeFactors.card),
        W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n))| ≤
      E₀ + E_I + E_sq +
        25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
          (Real.log X) ^ 130 +
        40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ)) *
          (Real.log X) ^ 130 +
        25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log X) ^ 258 := by
  intro W_L W
  have hlog_pos : 0 < Real.log X := by linarith
  let S_good := (Icc 1 (X - 2)).filter
    (fun n => Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  -- Step 1: Insert `W_L n` alongside `vonMangoldt n`
  have hstep_WL := left_presieve_prime_invariance (U := U) (V := V) (Y := Y)
    hl hTL1 hTL_X ρ_L ρ hρL1 hρL_sf hρL_bd hρ_bd
  -- Step 2: Restrict `S_good` to `S_mid := {n ∈ S_good : Y_L < n ∧ Nat.Coprime n X}`
  let S_mid := (Icc 1 (X - 2)).filter
    (fun n => Y_L < n ∧ Nat.Coprime n X ∧
      Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  have hmid_sub : S_mid ⊆ S_good := fun n hn => by
    obtain ⟨hI, _, _, hc⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hI, hc⟩
  have hstep_mid :
      |(∑ n ∈ S_good, (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)) -
       (∑ n ∈ S_mid, (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n))| ≤
      40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ)) *
        (Real.log X) ^ 130 := by
    rw [← sum_sdiff hmid_sub]
    have hcancel : ∀ a b : ℝ, (a + b) - b = a := fun _ _ => by ring
    rw [hcancel]
    let S_drop := (S_good \ S_mid).filter IsPrimePow
    have hred : (∑ n ∈ S_good \ S_mid, |(vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)|) ≤
        ∑ n ∈ S_drop, 20 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by
      have h1 : (∑ n ∈ S_good \ S_mid, |(vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)|) =
          ∑ n ∈ S_drop, |(vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)| := by
        symm; apply sum_subset (filter_subset _ _)
        intro n _ hnot; rw [mem_filter] at hnot
        have hnpp : ¬ IsPrimePow n := fun hp => hnot ⟨by assumption, hp⟩
        rw [vonMangoldt_eq_zero_iff.mpr hnpp]; simp
      rw [h1]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hsd, hpp⟩ := mem_filter.mp hn
      obtain ⟨hsg, _⟩ := mem_sdiff.mp hsd
      obtain ⟨hI, _⟩ := mem_filter.mp hsg
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
      obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
      have hWL4 : W_L n ≤ 4 := by
        rw [← hpk]; unfold W_L boundedSqPresieve
        have heq_sf : (∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T_L), ρ_L u) =
            ∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T_L ∧ Squarefree u), ρ_L u := by
          simp only [sum_filter]; refine sum_congr rfl fun u _ => ?_
          by_cases h1' : u ≤ T_L
          · by_cases hsf' : Squarefree u <;> simp [h1', hsf', hρL_sf]
          · simp [h1']
        have hsub : (p ^ k).divisors.filter (fun u => u ≤ T_L ∧ Squarefree u) ⊆ {1, p} := by
          intro u hu
          obtain ⟨hd, _, hsf_u⟩ := mem_filter.mp hu
          obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
          by_cases hj0 : j = 0
          · subst hj0; simp
          · by_cases hj1 : j = 1
            · subst hj1; simp
            · exfalso
              exact Nat.Prime.ne_one hp
                (Nat.isUnit_iff.mp (hsf_u p (by rw [← sq]; exact Nat.pow_dvd_pow p (by omega))))
        have h1' : |∑ u ∈ (p ^ k).divisors.filter (fun u => u ≤ T_L ∧ Squarefree u), ρ_L u| ≤ 2 := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρL_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2.1⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one]
          exact_mod_cast (card_le_card hsub).trans (card_insert_le 1 {p})
        rw [heq_sf, ← sq_abs]
        calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1' 2
          _ = 4 := by norm_num
      have hL1 : vonMangoldt n ≤ Real.log X :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
      have hW_t : W (X - n) ≤ (tau (X - n)) ^ 2 := by
        unfold W boundedSqPresieve
        have hb : |∑ u ∈ (X - n).divisors.filter (fun u => u ≤ T), ρ u| ≤ tau (X - n) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      calc vonMangoldt n * W_L n * W (X - n) * |K_UVY U V Y (X - n)|
          ≤ Real.log X * 4 * (tau (X - n)) ^ 2 * (5 * (tau (X - n)) ^ 2 * Real.log X) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hL1 hWL4 (sq_nonneg _) hlog_pos.le) hW_t (sq_nonneg _) (by positivity))
              (K_UVY_abs_le_tau_sq hl (by omega) (Nat.sub_le X n)) (abs_nonneg _) (by positivity)
        _ = 20 * (Real.log X) ^ 2 * (tau (X - n)) ^ 4 := by ring
    have hcard_drop : (S_drop.card : ℝ) ≤ (Y_L : ℝ) + 4 * (Real.log X) ^ 2 := by
      let B₁ := Icc 1 Y_L
      let B₂ := (Icc 1 (X - 2)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Coprime (X - n) X)
      have hsub_u : S_drop ⊆ B₁ ∪ B₂ := by
        intro n hn
        obtain ⟨hsd, hpp⟩ := mem_filter.mp hn
        obtain ⟨hsg, hnmid⟩ := mem_sdiff.mp hsd
        obtain ⟨hI, hc_m⟩ := mem_filter.mp hsg
        by_cases hY : n ≤ Y_L
        · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hI).1, hY⟩)
        · have hnc_n : ¬ Nat.Coprime n X := fun hcn =>
            hnmid (mem_filter.mpr ⟨hI, not_le.mp hY, hcn, hc_m⟩)
          -- `hsg` already has `Nat.Coprime (X - n) X`, which implies `Nat.Coprime n X`.
          -- So `¬ Nat.Coprime n X` is impossible when `Nat.Coprime (X - n) X`.
          exfalso
          have hleX : n ≤ X := (mem_Icc.mp hI).2.trans (Nat.sub_le X 2)
          have hgcd_eq : Nat.gcd n X = Nat.gcd (X - n) X := by
            apply Nat.dvd_antisymm
            · exact Nat.dvd_gcd
                (Nat.dvd_sub' (Nat.gcd_dvd_right n X) (Nat.gcd_dvd_left n X))
                (Nat.gcd_dvd_right _ _)
            · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
              have hsub_d := Nat.dvd_sub' (Nat.gcd_dvd_right (X - n) X) (Nat.gcd_dvd_left (X - n) X)
              rwa [Nat.sub_sub_self hleX] at hsub_d
          exact hnc_n (Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans hc_m.1.gcd_eq_one))
      have hc_nat : S_drop.card ≤ B₁.card + B₂.card :=
        (card_le_card hsub_u).trans (card_union_le B₁ B₂)
      have hB1 : (B₁.card : ℝ) ≤ (Y_L : ℝ) := by simp [B₁, Nat.card_Icc]
      have hB2 := noncoprime_primePow_card_le hx1 hl
      calc (S_drop.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast hc_nat
        _ ≤ (Y_L : ℝ) + 4 * (Real.log X) ^ 2 := add_le_add hB1 hB2
    have hcs := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq S_drop (fun n => (tau (X - n)) ^ 4)
    have hinj : Set.InjOn (fun n => X - n) S_drop := by
      intro n₁ h₁ n₂ h₂ heq; dsimp at heq
      have := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h₁).1).1).1).2
      have := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h₂).1).1).1).2
      omega
    have hsum8 : (∑ n ∈ S_drop, ((tau (X - n)) ^ 4) ^ 2) ≤ (X : ℝ) * (2 * Real.log X) ^ 256 := by
      have himg : (∑ n ∈ S_drop, ((tau (X - n)) ^ 4) ^ 2) ≤ ∑ m ∈ Icc 1 X, (tau m) ^ 8 := by
        have heq8 : (∑ n ∈ S_drop, ((tau (X - n)) ^ 4) ^ 2) = ∑ n ∈ S_drop, (tau (X - n)) ^ 8 :=
          sum_congr rfl fun _ _ => by ring
        rw [heq8, ← sum_image (f := fun m => (tau m) ^ 8) hinj]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hn).1).1).1
        exact mem_Icc.mpr ⟨by omega, Nat.sub_le X n⟩
      exact himg.trans ((tau_pow_sum 8 X).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 256) (Nat.cast_nonneg X)))
    have hsq_b : (20 * (Real.log X) ^ 2 * ∑ n ∈ S_drop, (tau (X - n)) ^ 4) ^ 2 ≤
        (40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ)) *
          (Real.log X) ^ 130) ^ 2 := by
      have h1 : (∑ n ∈ S_drop, (tau (X - n)) ^ 4) ^ 2 ≤
          ((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * ((X : ℝ) * (2 * Real.log X) ^ 256) :=
        hcs.trans (mul_le_mul hcard_drop hsum8 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hrt : (Real.sqrt (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ))) ^ 2 =
          ((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ) := Real.sq_sqrt (by positivity)
      have hrhs_eq : (40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ)) *
          (Real.log X) ^ 130) ^ 2 =
          1600 * (Real.log X) ^ 4 *
            (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * ((X : ℝ) * (2 * Real.log X) ^ 256)) := by
        rw [mul_pow, mul_pow, mul_pow, hrt, mul_pow (2 : ℝ) (Real.log X) 256,
          ← pow_mul (2 : ℝ) 128 2, show 128 * 2 = 256 by norm_num]
        ring
      rw [hrhs_eq]
      calc (20 * (Real.log X) ^ 2 * ∑ n ∈ S_drop, (tau (X - n)) ^ 4) ^ 2
          = 400 * (Real.log X) ^ 4 * (∑ n ∈ S_drop, (tau (X - n)) ^ 4) ^ 2 := by ring
        _ ≤ 400 * (Real.log X) ^ 4 *
              (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * ((X : ℝ) * (2 * Real.log X) ^ 256)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1600 * (Real.log X) ^ 4 *
              (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * ((X : ℝ) * (2 * Real.log X) ^ 256)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (400 : ℝ) ≤ 1600) (pow_nonneg hlog_pos.le 4))
              (mul_nonneg (by positivity)
                (mul_nonneg (Nat.cast_nonneg X)
                  (pow_nonneg (mul_nonneg zero_le_two hlog_pos.le) 256)))
    have hnn_l : 0 ≤ 20 * (Real.log X) ^ 2 * ∑ n ∈ S_drop, (tau (X - n)) ^ 4 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hnn_r : 0 ≤ 40 * (2 : ℝ) ^ 128 *
        Real.sqrt (((Y_L : ℝ) + 4 * (Real.log X) ^ 2) * (X : ℝ)) * (Real.log X) ^ 130 := by
      positivity
    refine (abs_sum_le_sum_abs _ _).trans (hred.trans ?_)
    rw [← mul_sum, ← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
    exact Real.sqrt_le_sqrt hsq_b
  -- Step 3: Split `Λ(n) W_L(n)` on `S_mid` (`Y_L < n`), peel `leftTypeIMain` and `¬ Squarefree n`,
  -- use `K_UVY_prime` (`= 0`) and `K_UVY_one` (`= 0`), and restore `n ≤ Y_L` into the bilateral composite sum
  have hsplit_mid :
      (∑ n ∈ S_mid, (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)) =
      (∑ n ∈ S_mid, leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) +
      (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
        W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) +
      (∑ n ∈ S_mid.filter (fun n => Squarefree n ∧ 2 ≤ n.primeFactors.card),
        W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) := by
    have h1 : (∑ n ∈ S_mid, (vonMangoldt n * W_L n) * W (X - n) * K_UVY U V Y (X - n)) =
        (∑ n ∈ S_mid, leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) +
        (∑ n ∈ S_mid, W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hYn : Y_L < n := (mem_filter.mp hn).2.1
      rw [left_presieved_pointwise_split hULY hVLY hYn W_L]; ring
    rw [h1, add_assoc]; congr 1
    have h2 : (∑ n ∈ S_mid, W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) =
        (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
          W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) +
        (∑ n ∈ S_mid.filter Squarefree,
          W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) := by
      simp only [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => by by_cases hsf : Squarefree n <;> simp [hsf]
    rw [h2]; congr 1
    symm
    apply sum_subset (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩)
    intro n hn hnot
    obtain ⟨hsm, hsf⟩ := mem_filter.mp hn
    rw [mem_filter] at hnot
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hsm).1).1
    by_cases heq1 : n = 1
    · subst heq1; rw [K_UVY_one]; ring
    · have hpr : n.Prime := by
        by_contra hnp
        exact hnot ⟨hsm, ⟨hsf, (squarefree_composite_iff.mp ⟨by omega, hnp, hsf⟩).2⟩⟩
      rw [K_UVY_prime hUL1 hVL1 hpr]; ring
  -- Step 4: Putting back `n ≤ Y_L` into the bilateral pure-composite sum costs at most
  -- `25 * 2^256 * √(Y_L * X) * (log X)^258` via Cauchy-Schwarz on `(tau n)^4 * (tau (X - n))^4`
  let S_bilat := (Icc 2 (X - 2)).filter
    (fun n => Nat.Coprime (n * (X - n)) X ∧
      Squarefree n ∧ Squarefree (X - n) ∧
      2 ≤ n.primeFactors.card ∧ 2 ≤ (X - n).primeFactors.card)
  have hmid_eq_gt : S_mid.filter (fun n => Squarefree n ∧ 2 ≤ n.primeFactors.card) =
      S_bilat.filter (fun n => Y_L < n) := by
    ext n; simp only [S_mid, S_bilat, mem_filter, mem_Icc, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨⟨⟨hn1, hn2⟩, hY, hcn, hcm, hsfm, h2m⟩, hsfn, h2n⟩
      have hn_ge2 : 2 ≤ n := (squarefree_composite_iff.mpr ⟨hsfn, h2n⟩).1
      exact ⟨⟨⟨hn_ge2, hn2⟩, ⟨hcn, hcm⟩, hsfn, hsfm, h2n, h2m⟩, hY⟩
    · rintro ⟨⟨⟨hn2, hnX2⟩, ⟨hcn, hcm⟩, hsfn, hsfm, h2n, h2m⟩, hY⟩
      exact ⟨⟨⟨by omega, hnX2⟩, hY, hcn, hcm, hsfm, h2m⟩, hsfn, h2n⟩
  have hrestore_short :
      |(∑ n ∈ S_bilat, W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) -
       (∑ n ∈ S_mid.filter (fun n => Squarefree n ∧ 2 ≤ n.primeFactors.card),
         W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n))| ≤
      25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log X) ^ 258 := by
    rw [hmid_eq_gt]
    let S_le := S_bilat.filter (fun n => n ≤ Y_L)
    have hdiff_le :
        (∑ n ∈ S_bilat, W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) -
        (∑ n ∈ S_bilat.filter (fun n => Y_L < n),
          W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) =
        ∑ n ∈ S_le, W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n) := by
      dsimp only [S_le]
      simp only [sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hY : Y_L < n
      · rw [if_pos hY, if_neg (not_le.mpr hY)]; ring
      · rw [if_neg hY, if_pos (not_lt.mp hY)]; ring
    rw [hdiff_le]
    have hpt : ∀ n ∈ S_le,
        |W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)| ≤
          25 * (Real.log X) ^ 2 * ((tau n) ^ 4 * (tau (X - n)) ^ 4) := by
      intro n hn
      obtain ⟨hsb, _⟩ := mem_filter.mp hn
      obtain ⟨hI, _⟩ := mem_filter.mp hsb
      obtain ⟨hn2, hnX2⟩ := mem_Icc.mp hI
      have hWL_t : W_L n ≤ (tau n) ^ 2 := by
        unfold W_L boundedSqPresieve
        have hb : |∑ u ∈ n.divisors.filter (fun u => u ≤ T_L), ρ_L u| ≤ tau n := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρL_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hW_t : W (X - n) ≤ (tau (X - n)) ^ 2 := by
        unfold W boundedSqPresieve
        have hb : |∑ u ∈ (X - n).divisors.filter (fun u => u ≤ T), ρ u| ≤ tau (X - n) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hKL := K_UVY_abs_le_tau_sq hl (by omega : 1 ≤ n) (by omega : n ≤ X)
        (U := U_L) (V := V_L) (Y := Y_L)
      have hKR := K_UVY_abs_le_tau_sq hl (by omega : 1 ≤ X - n) (Nat.sub_le X n)
        (U := U) (V := V) (Y := Y)
      have hWL_abs : |W_L n| = W_L n := abs_of_nonneg (sq_nonneg _)
      have hW_abs : |W (X - n)| = W (X - n) := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, abs_mul, abs_mul, hWL_abs, hW_abs]
      calc W_L n * |K_UVY U_L V_L Y_L n| * W (X - n) * |K_UVY U V Y (X - n)|
          ≤ (tau n) ^ 2 * (5 * (tau n) ^ 2 * Real.log X) *
              (tau (X - n)) ^ 2 * (5 * (tau (X - n)) ^ 2 * Real.log X) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hWL_t hKL (abs_nonneg _) (sq_nonneg _)) hW_t (sq_nonneg _) (by positivity))
              hKR (abs_nonneg _) (by positivity)
        _ = 25 * (Real.log X) ^ 2 * ((tau n) ^ 4 * (tau (X - n)) ^ 4) := by ring
    -- Cauchy-Schwarz between `f(n) = (tau n)^4` and `g(n) = (tau (X - n))^4` via `2ab`-expansion / Lagrange
    have hcs_fg : (∑ n ∈ S_le, (tau n) ^ 4 * (tau (X - n)) ^ 4) ^ 2 ≤
        (∑ n ∈ S_le, (tau n) ^ 8) * (∑ n ∈ S_le, (tau (X - n)) ^ 8) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_le
        (fun n => (tau n) ^ 4) (fun n => (tau (X - n)) ^ 4)
      have he1 : (∑ n ∈ S_le, ((tau n) ^ 4) ^ 2) = ∑ n ∈ S_le, (tau n) ^ 8 :=
        sum_congr rfl fun _ _ => by ring
      have he2 : (∑ n ∈ S_le, ((tau (X - n)) ^ 4) ^ 2) = ∑ n ∈ S_le, (tau (X - n)) ^ 8 :=
        sum_congr rfl fun _ _ => by ring
      rwa [he1, he2] at h1
    have hsum_L : (∑ n ∈ S_le, (tau n) ^ 8) ≤ (Y_L : ℝ) * (2 * Real.log X) ^ 256 := by
      by_cases hY_X : Y_L ≤ X
      · have hsub_Y : S_le ⊆ Icc 1 Y_L := fun n hn => by
          obtain ⟨hsb, hle⟩ := mem_filter.mp hn
          have hn2 := (mem_Icc.mp (mem_filter.mp hsb).1).1
          exact mem_Icc.mpr ⟨by omega, hle⟩
        have hHY : H Y_L ≤ 2 * Real.log X := (hmono hY_X).trans (by unfold H; linarith)
        exact (sum_le_sum_of_subset_of_nonneg hsub_Y (fun _ _ _ => by positivity)).trans
          ((tau_pow_sum 8 Y_L).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hpos Y_L) hHY 256) (Nat.cast_nonneg Y_L)))
      · have hX_lt_Y : (X : ℝ) ≤ (Y_L : ℝ) := by exact_mod_cast (not_le.mp hY_X).le
        have hsub_X : S_le ⊆ Icc 1 X := fun n hn => by
          obtain ⟨hn2, hnX2⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub_X (fun _ _ _ => by positivity)).trans
          ((tau_pow_sum 8 X).trans (mul_le_mul hX_lt_Y
            (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 256)
            (pow_nonneg (hpos X) 256) (Nat.cast_nonneg Y_L)))
    have hinj_le : Set.InjOn (fun n => X - n) S_le := by
      intro n₁ h₁ n₂ h₂ heq; dsimp at heq
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2
      omega
    have hsum_R : (∑ n ∈ S_le, (tau (X - n)) ^ 8) ≤ (X : ℝ) * (2 * Real.log X) ^ 256 := by
      rw [← sum_image (f := fun m => (tau m) ^ 8) hinj_le]
      have hsub_X : S_le.image (fun n => X - n) ⊆ Icc 1 X := by
        intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
        exact mem_Icc.mpr ⟨by omega, Nat.sub_le X n⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub_X (fun _ _ _ => by positivity)).trans
        ((tau_pow_sum 8 X).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 256) (Nat.cast_nonneg X)))
    have hsq_b : (25 * (Real.log X) ^ 2 * ∑ n ∈ S_le, (tau n) ^ 4 * (tau (X - n)) ^ 4) ^ 2 ≤
        (25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log X) ^ 258) ^ 2 := by
      have h1 : (∑ n ∈ S_le, (tau n) ^ 4 * (tau (X - n)) ^ 4) ^ 2 ≤
          ((Y_L : ℝ) * (2 * Real.log X) ^ 256) * ((X : ℝ) * (2 * Real.log X) ^ 256) :=
        hcs_fg.trans (mul_le_mul hsum_L hsum_R (sum_nonneg fun _ _ => by positivity)
          (mul_nonneg (Nat.cast_nonneg Y_L) (pow_nonneg (by positivity) 256)))
      have hrt : (Real.sqrt ((Y_L : ℝ) * (X : ℝ))) ^ 2 = (Y_L : ℝ) * (X : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hrhs_eq : (25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log X) ^ 258) ^ 2 =
          625 * (Real.log X) ^ 4 *
            (((Y_L : ℝ) * (2 * Real.log X) ^ 256) * ((X : ℝ) * (2 * Real.log X) ^ 256)) := by
        rw [mul_pow, mul_pow, mul_pow, hrt, mul_pow (2 : ℝ) (Real.log X) 256,
          ← pow_mul (2 : ℝ) 256 2, show 256 * 2 = 256 + 256 by norm_num, pow_add (2 : ℝ) 256 256]
        ring
      rw [hrhs_eq]
      calc (25 * (Real.log X) ^ 2 * ∑ n ∈ S_le, (tau n) ^ 4 * (tau (X - n)) ^ 4) ^ 2
          = 625 * (Real.log X) ^ 4 * (∑ n ∈ S_le, (tau n) ^ 4 * (tau (X - n)) ^ 4) ^ 2 := by ring
        _ ≤ 625 * (Real.log X) ^ 4 *
              (((Y_L : ℝ) * (2 * Real.log X) ^ 256) * ((X : ℝ) * (2 * Real.log X) ^ 256)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hnn_l : 0 ≤ 25 * (Real.log X) ^ 2 * ∑ n ∈ S_le, (tau n) ^ 4 * (tau (X - n)) ^ 4 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have hnn_r : 0 ≤ 25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log X) ^ 258 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg zero_le_two 256)) (Real.sqrt_nonneg _))
        (pow_nonneg hlog_pos.le 258)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
    rw [← mul_sum, ← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
    exact Real.sqrt_le_sqrt hsq_b
  unfold BilateralLeftPeelPremise at hPeel
  obtain ⟨hPeel_I, hPeel_sq⟩ := hPeel
  dsimp only [S_good, W_L, W] at hRX hstep_WL
  rw [hsplit_mid] at hstep_mid
  rw [abs_le] at hRX hstep_WL hstep_mid hPeel_I hPeel_sq hrestore_short ⊢
  constructor <;> linarith

end

#print axioms muSmall_eq_zero_of_gt
#print axioms K_UVY_gt_Y_eq
#print axioms K_UVY_abs_le_tau_sq
#print axioms K_UVY_rough_semiprime_neg
#print axioms K_UVY_bilateral_rough_semiprime_pos
#print axioms K_UVY_ultra_skew_semiprime
#print axioms lcm_sq_of_squarefree_dvd
#print axioms localFactor_lcm_sq_squarefree
#print axioms localFactor_quad_sq_squarefree
#print axioms presieved_gammaUV_sq_local_identity
#print axioms quint_lcm_sum_le
#print axioms squareful_high_a0_tail
#print axioms squareful_K_UVY_unconditional
#print axioms squarefree_composite_iff
#print axioms noncoprime_primePow_card_le
#print axioms squarefree_coprime_composite_RX_unconditional
#print axioms vonMangoldt_vaughan_split
#print axioms lambdaTypeII_abs_le
#print axioms semiprime_representation_card_le_two
#print axioms gram_diagonal_trace_zfc_bound
#print axioms projective_gram_diagonal_X78_zfc
#print axioms cross_ratio_phase_hasDerivAt
#print axioms power_profile_energy_integral
#print axioms power_profile_skew_integral
#print axioms continuous_heisenberg_uncertainty_strict
#print axioms bilateral_degree_equalization_convexity
#print axioms left_presieve_prime_invariance
#print axioms theorem14v_bilateral_typeII_reduction
#print axioms left_presieved_pointwise_split
#print axioms theorem14vii_bilateral_pure_composite_RX
end GoldbachZfcReduction.Paper7BilateralComposite

