import Paper7BilateralProgression

/- Paper 7, Theorem 1.4 (`thm:presieved`), Clauses (v) and (vii) — Master Progression Aggregator
   and Premiseless ZFC Closure of Bilateral Type-I and Left-Peel Reductions:
   - `aggregate_sieved_K_UVY_progressions`
   - `bilateral_typeI_premise_unconditional` and `theorem14v_bilateral_typeII_RX_unconditional`
   - `right_factor_tau5_peel_bound`
   - `bilateral_left_typeI_peel_unconditional`, `bilateral_left_nonsqfree_peel_unconditional`,
     `bilateral_left_peel_premise_unconditional`, and `theorem14vii_bilateral_pure_composite_RX_unconditional` -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GoldbachZfcReduction.Paper7BilateralUnconditional
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales SquareCoordinates SquareMain LogMoment
open KernelSupport KernelMass KernelTransfer ExceptionalCount OrdinaryRange
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open OddProgressions Paper7VaughanMu Paper7PartICop PresievedFormula Paper7Square
open Paper7PresievedKernel Paper7BilateralComposite Paper7FullSiegelWalfisz
open Paper7KernelContinuum BVCharacter
open scoped ArithmeticFunction Classical Topology

/- ### 5. Master Progression Aggregator and Premiseless ZFC Closure of Theorems 1.4(v) & 1.4(vii) -/

theorem noncoprime_mod_coprime_filter_empty {X q Y s : ℕ} (hnc : ¬ Nat.Coprime q X) :
    (Ioc Y s).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro m _ ⟨hmod, hcm⟩
  have hmq : Nat.gcd m q = Nat.gcd X q := by
    calc Nat.gcd m q = Nat.gcd q m := Nat.gcd_comm m q
      _ = Nat.gcd (m % q) q := Nat.gcd_rec q m
      _ = Nat.gcd (X % q) q := by rw [show m % q = X % q from hmod]
      _ = Nat.gcd q X := (Nat.gcd_rec q X).symm
      _ = Nat.gcd X q := Nat.gcd_comm q X
  have hdvd_g : Nat.gcd q X ∣ Nat.gcd m X :=
    Nat.dvd_gcd (by rw [Nat.gcd_comm q X, ← hmq]; exact Nat.gcd_dvd_left m q)
      (Nat.gcd_dvd_right q X)
  rw [hcm.gcd_eq_one] at hdvd_g
  exact hnc (Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hdvd_g))

/-- Master aggregator across all moduli `1 ≤ q ≤ Q` (`(Q : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η_Q)`):
    bounds both unweighted and `log(X - m)`-weighted progression sums of `K_right_sieved`
    weighted by `(tau q)^5 * Real.log X` to `O(scale X A)` unconditionally in ZFC. -/
theorem aggregate_sieved_K_UVY_progressions
    {δ α_U η_Q A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ)
    (hηQ0 : 0 < η_Q) (hηQ1 : η_Q < 1 / 2) (ha : 0 < A) :
    let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
    let η₀ : ℝ := min η_Q η_R
    ∃ K_agg : ℝ, 0 < K_agg ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ρ : ℕ → ℝ) (Q t_hi : ℕ),
        ρ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ), |ρ u| ≤ 1) →
        (Q : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η_Q) →
        asymYDeltaSq X δ A ≤ t_hi →
        t_hi ≤ X - 1 →
        let T := presieveCut X δ
        let Y := asymYDeltaSq X δ A
        let U := asymCutU X α_U
        let V := asymCutVSq X δ α_U A
        let Z₀ := ⌊root X (η₀ / 8)⌋₊
        (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * Real.log (X : ℝ) *
          |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A) ∧
        (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * Real.log (X : ℝ) *
          |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A) := by
  intro η_R η₀
  have _ := hδ1
  have hηR : 0 < η_R := by dsimp [η_R]; linarith
  have hη₀ : 0 < η₀ := lt_min hηQ0 hηR
  have hη₀_le_Q : η₀ ≤ η_Q := min_le_left _ _
  have hη₀_le_R : η₀ ≤ (1 / 2 - 2 * δ - α_U) / 2 := min_le_right _ _
  have hη₀_lt_half : η₀ < 1 / 2 := lt_of_le_of_lt hη₀_le_Q hηQ1
  obtain ⟨B_bv, hB_bv, hbv⟩ := Paper7FullSiegelWalfisz.unconditional_full_bv
    (b := 2 * A + 1060) (by linarith)
  obtain ⟨M_log, hM_log, hlog_unif⟩ := Paper7KernelContinuum.logInv_uniform_any_eta
    (η := η₀ / 2) (A := A + 60) (by positivity) (by linarith)
  obtain ⟨M_pl, hM_pl, hpl_unif⟩ := Paper7KernelContinuum.plainInv_uniform_any_eta
    (η := η₀ / 2) (A := A + 60) (by positivity) (by linarith)
  obtain ⟨C_exc, hC_exc, hexc⟩ := Paper7KernelContinuum.exceptional_scaled_pow4
    (η := 4 * η₀) (by positivity)
  obtain ⟨K5, hK5, htau5_cs⟩ : ∃ K5 : ℝ, 0 < K5 ∧
      ∀ {Q X : ℕ}, 1 ≤ Real.log (X : ℝ) → Q ≤ X →
        (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q) ^ 2 ≤
          K5 * (X : ℝ) * (Real.log (X : ℝ)) ^ 1025 * ∑ q ∈ Icc 1 Q, BVCharacter.family X q :=
    ⟨5 * (2 : ℝ) ^ (2 ^ (2 * 5)), mul_pos (by norm_num) (pow_pos zero_lt_two _),
     fun hl' hQX' => by
       have h := tau_pow_fullProgErr_cauchy (k := 5) hl' hQX'
       rwa [show 2 ^ (2 * 5) + 1 = 1025 by norm_num] at h⟩
  let C_cs : ℝ := 2 * Real.sqrt (K5 * (B_bv + 1))
  let C_main : ℝ := (2 : ℝ) ^ 32 * (M_log + 8 * (2 : ℝ) ^ 20 * M_pl)
  let C_rem : ℝ := (2 : ℝ) ^ 32 * (3 + 144 * (C_exc + 1))
  refine ⟨C_cs + C_main + C_rem + 1, by positivity, ?_⟩
  have hT_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hZ_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hVTZ_lo : ∀ᶠ X : ℕ in atTop,
      root X (η₀ / 2) ≤
        (((asymCutVSq X δ α_U A /
          (presieveCut X δ * presieveCut X δ * ⌊root X (η₀ / 8)⌋₊)) : ℕ) : ℝ) := by
    have hr_big := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin (4 * (A + 450) + 270) (η₀ / 2) (by positivity),
      hr_big, hT_ge2, hU_ge2, hZ_ge2, absorb A] with X hm hr4 hT2 hU2 hZ2 hxA
    obtain ⟨_, hl, _⟩ := hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hlog_pos := Real.log_pos h1
    let T := presieveCut X δ
    let U := asymCutU X α_U
    let Y := asymYDeltaSq X δ A
    let Z₀ := ⌊root X (η₀ / 8)⌋₊
    have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
    have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root] at hZ2 ⊢; linarith)
    have hmaxU : max 1 U = U := max_eq_right hU1
    have hdiv_eq : asymCutVSq X δ α_U A / (T * T * Z₀) = Y / (U * (T * T * Z₀)) := by
      unfold asymCutVSq asymCutV; rw [hmaxU, Nat.div_div_eq_div_mul]; rfl
    rw [hdiv_eq]
    have hD_pos : 0 < U * (T * T * Z₀) := Nat.mul_pos hU1 (Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1)
    have hD_le : ((U * (T * T * Z₀) : ℕ) : ℝ) ≤ (X : ℝ) ^ (α_U + δ + η₀ / 8) := by
      push_cast
      have hTT : (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ δ := by
        calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
              mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
                (by positivity) (by positivity)
          _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
      have hZ_le : (Z₀ : ℝ) ≤ (X : ℝ) ^ (η₀ / 8) := Nat.floor_le (by unfold root; positivity)
      calc (U : ℝ) * ((T : ℝ) * (T : ℝ) * (Z₀ : ℝ))
          ≤ (X : ℝ) ^ α_U * ((X : ℝ) ^ δ * (X : ℝ) ^ (η₀ / 8)) :=
            mul_le_mul (Nat.floor_le (by positivity))
              (mul_le_mul hTT hZ_le (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + δ + η₀ / 8) := by
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
    have hr_ge1 : 1 ≤ root X (η₀ / 2) := Real.one_le_rpow h1.le (by positivity)
    have hY_ge : 2 * ((root X (η₀ / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ)) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      have h2r : 2 * (root X (η₀ / 2) + 1) ≤ 4 * root X (η₀ / 2) := by linarith
      calc 2 * ((root X (η₀ / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ)) *
              (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270)
          = ((2 * (root X (η₀ / 2) + 1)) * ((U * (T * T * Z₀) : ℕ) : ℝ)) *
              (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270) := by ring
        _ ≤ (4 * root X (η₀ / 2)) * (X : ℝ) ^ (α_U + δ + η₀ / 8) *
              (root X (η₀ / 2) / 2) :=
            mul_le_mul (mul_le_mul h2r hD_le (Nat.cast_nonneg _) (by unfold root; positivity))
              hm (by positivity) (by unfold root; positivity)
        _ = 2 * (root X (η₀ / 2) * (X : ℝ) ^ (α_U + δ + η₀ / 8) * root X (η₀ / 2)) := by ring
        _ ≤ root X (η₀ / 2) * (root X (η₀ / 2) * (X : ℝ) ^ (α_U + δ + η₀ / 8) * root X (η₀ / 2)) :=
            mul_le_mul_of_nonneg_right (by dsimp [root] at hr4 ⊢; linarith) (by unfold root; positivity)
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]
            exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270))
    have hD_ge1 : (1 : ℝ) ≤ ((U * (T * T * Z₀) : ℕ) : ℝ) := by exact_mod_cast hD_pos
    have hY_mul : (⌊root X (η₀ / 2)⌋₊ + 1 : ℕ) * (U * (T * T * Z₀)) ≤ Y := by
      have hcast : (((⌊root X (η₀ / 2)⌋₊ + 1) * (U * (T * T * Z₀)) : ℕ) : ℝ) ≤ (Y : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfl_r : (⌊root X (η₀ / 2)⌋₊ : ℝ) ≤ root X (η₀ / 2) :=
          Nat.floor_le (by unfold root; positivity)
        have hprod1 : ((⌊root X (η₀ / 2)⌋₊ : ℝ) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ) ≤
            (root X (η₀ / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hfl_r]) (by positivity)
        have hprod2 : 2 * ((root X (η₀ / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ)) ≤ (Y : ℝ) + 1 := by
          change _ ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270)⌋₊ : ℝ) + 1
          linarith only [hY_ge, hfl]
        have hge2 : (1 : ℝ) ≤ (root X (η₀ / 2) + 1) * ((U * (T * T * Z₀) : ℕ) : ℝ) :=
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ _ := mul_le_mul (by linarith only [hr_ge1]) hD_ge1 zero_le_one (by linarith only [hr_ge1])
        linarith only [hprod1, hprod2, hge2]
      exact_mod_cast hcast
    have hdiv_nat : ⌊root X (η₀ / 2)⌋₊ + 1 ≤ Y / (U * (T * T * Z₀)) :=
      (Nat.le_div_iff_mul_le hD_pos).mpr hY_mul
    calc root X (η₀ / 2) ≤ (⌊root X (η₀ / 2)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      _ ≤ _ := by exact_mod_cast hdiv_nat
  filter_upwards [hbv, hlog_unif, hpl_unif, hT_ge2, hU_ge2, hZ_ge2, hVTZ_lo,
    margin (2 * A + 1068) η₀ hη₀,
    margin (A + 45) (3 * η₀ / 4) (by positivity),
    absorb A]
    with X hbv_X hlog_X hpl_X hT2 hU2 hZ2 hVTZ hQ_marg hrem_marg hxA
      ρ Q t_hi hρ1 hρ_sf hρ_bd hQ_pow hY_thi hthi_X1
  obtain ⟨h9, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hx1 : 1 ≤ X := by omega
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  let T := presieveCut X δ
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  let Z₀ := ⌊root X (η₀ / 8)⌋₊
  have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root] at hZ2 ⊢; linarith)
  have hmaxU : max 1 U = U := max_eq_right hU1
  have hUV_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [hmaxU]; exact Nat.mul_div_le Y U
  have hVTZ_ge1 : 1 ≤ V / (T * T * Z₀) := by
    have : (1 : ℝ) ≤ ((V / (T * T * Z₀) : ℕ) : ℝ) :=
      (Real.one_le_rpow h1X (by positivity)).trans hVTZ
    exact_mod_cast this
  have hV1 : 1 ≤ V := hVTZ_ge1.trans (Nat.div_le_self V _)
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hYTZ_lo : root X (η₀ / 2) ≤ ((Y / (T * T * Z₀) : ℕ) : ℝ) :=
    hVTZ.trans (by exact_mod_cast Nat.div_le_div_right hV_le_Y)
  have hYTZ_ge1 : 1 ≤ Y / (T * T * Z₀) := by
    have : (1 : ℝ) ≤ ((Y / (T * T * Z₀) : ℕ) : ℝ) :=
      (Real.one_le_rpow h1X (by positivity)).trans hYTZ_lo
    exact_mod_cast this
  have hY1 : 1 ≤ Y := hU1.trans hU_le_Y
  have hYX : Y ≤ X := hY_thi.trans (hthi_X1.trans (Nat.sub_le X 1))
  have hUX : U ≤ X := hU_le_Y.trans hYX
  have hVX : V ≤ X := hV_le_Y.trans hYX
  have hTTZ_le_Y : T * T * Z₀ ≤ Y := by
    have hmul := Nat.mul_le_mul_right (T * T * Z₀) hYTZ_ge1
    rw [one_mul] at hmul
    exact hmul.trans (Nat.div_mul_le_self Y _)
  have hTTZ_X : T * T * Z₀ ≤ X := hTTZ_le_Y.trans hYX
  have hTY : T ≤ Y := (Nat.le_mul_of_pos_right T hT1).trans
    ((Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_le_Y)
  have hQ_bv : (Q : ℝ) ≤ Real.sqrt X / (Real.log (X : ℝ)) ^ (2 * A + 1060 + 8) := by
    have h1 : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₀) :=
      hQ_pow.trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    refine h1.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _), show 2 * A + 1060 + 8 = 2 * A + 1068 by ring]
    calc (X : ℝ) ^ (1 / 2 - η₀) * (Real.log (X : ℝ)) ^ (2 * A + 1068)
        ≤ (X : ℝ) ^ (1 / 2 - η₀) * (root X η₀ / 2) :=
          mul_le_mul_of_nonneg_left hQ_marg (by positivity)
      _ ≤ (X : ℝ) ^ (1 / 2 - η₀) * root X η₀ :=
          mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
      _ = Real.sqrt X := by
          unfold root; rw [← Real.rpow_add hXp, show 1 / 2 - η₀ + η₀ = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  have hQX : Q ≤ X := by
    have hQr : (Q : ℝ) ≤ (X : ℝ) :=
      (hQ_bv.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))).trans
        (by rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow_of_exponent_le h1X (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast hQr
  let ε_log : ℝ := M_log / (Real.log (X : ℝ)) ^ (A + 62)
  let ε_pl : ℝ := M_pl / (Real.log (X : ℝ)) ^ (A + 63)
  let E_mod (q : ℕ) : ℝ :=
    2 * fullProgErr X q +
    ((X : ℝ) / (q : ℝ)) * (ε_log + 8 * (2 : ℝ) ^ 20 * ε_pl * (Real.log (X : ℝ)) ^ 22) +
    3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
    144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7
  have hEmod_nn : ∀ q ∈ Icc 1 Q, 0 ≤ E_mod q := fun q _ => by
    dsimp [E_mod, ε_log, ε_pl]
    have := fullProgErr_nonneg hl q
    positivity
  have hper_q_s : ∀ q ∈ Icc 1 Q, ∀ s ∈ Icc Y t_hi,
      |∑ m ∈ (Ioc Y s).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
        K_right_sieved T U V Y Z₀ ρ m| ≤ E_mod q := by
    intro q hq s hs
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    obtain ⟨hYs, hst⟩ := mem_Icc.mp hs
    by_cases hcq : Nat.Coprime q X
    · refine per_modulus_composite_K_UVY_bound hx1 hl hT1 hTY hUV_Y hUX hVX hYX hY1
        hYs (hst.trans hthi_X1) hZ1 hTTZ_X hYTZ_ge1 hq1 (hqQ.trans hQX) hcq
        ρ hρ1 hρ_sf hρ_bd (by dsimp [ε_log]; positivity) (by dsimp [ε_pl]; positivity) ?_ ?_ ?_
      · have hqX4 : q * X ≤ X ^ 4 := by
          calc q * X ≤ X * X := Nat.mul_le_mul_right X (hqQ.trans hQX)
            _ ≤ X * X * (X * X) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hx1 hx1)
            _ = X ^ 4 := by ring
        have hY_lo : root X (η₀ / 2) ≤ (Y : ℝ) :=
          hYTZ_lo.trans (by exact_mod_cast Nat.div_le_self Y (T * T * Z₀))
        simpa only [ε_log, show (A + 60) + 2 = A + 62 by ring] using
          hlog_X (q * X) Y (Nat.mul_pos hq1 hx1) hqX4 hY_lo hYX
      · intro R hR u hu
        obtain ⟨hR2, hR_hi⟩ := mem_Icc.mp hR
        obtain ⟨hu_lo, hu_hi⟩ := mem_Icc.mp hu
        have hRqX4 : R * (q * X) ≤ X ^ 4 := by
          calc R * (q * X) ≤ X * (X * X) :=
                Nat.mul_le_mul (hR_hi.trans hTTZ_X) (Nat.mul_le_mul_right X (hqQ.trans hQX))
            _ ≤ X * (X * X) * X := Nat.le_mul_of_pos_right _ hx1
            _ = X ^ 4 := by ring
        have hdivR : ((Y / (T * T * Z₀) : ℕ) : ℝ) ≤ ((Y / R : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_le_div_left hR_hi (by omega : 0 < R)
        have hu_root : root X (η₀ / 2) ≤ (u : ℝ) :=
          hYTZ_lo.trans (hdivR.trans (by exact_mod_cast hu_lo))
        simpa only [ε_pl, show (A + 60) + 3 = A + 63 by ring] using
          hpl_X (R * (q * X)) u (Nat.mul_pos (by omega) (Nat.mul_pos hq1 hx1))
            hRqX4 hu_root (hu_hi.trans hYX)
      · intro R hR R₂ hR₂
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        have hR₂_le : R₂ ≤ T * T * Z₀ :=
          (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₂).1).trans hR_hi
        have hRqX4 : R * (q * X) ≤ X ^ 4 := by
          calc R * (q * X) ≤ X * (X * X) :=
                Nat.mul_le_mul (hR_hi.trans hTTZ_X) (Nat.mul_le_mul_right X (hqQ.trans hQX))
            _ ≤ X * (X * X) * X := Nat.le_mul_of_pos_right _ hx1
            _ = X ^ 4 := by ring
        have hVR₂_root : root X (η₀ / 2) ≤ ((V / R₂ : ℕ) : ℝ) :=
          hVTZ.trans (by exact_mod_cast Nat.div_le_div_left hR₂_le (Nat.pos_of_mem_divisors hR₂))
        simpa only [ε_pl, show (A + 60) + 3 = A + 63 by ring] using
          hpl_X (R * (q * X)) (V / R₂) (Nat.mul_pos hR1 (Nat.mul_pos hq1 hx1))
            hRqX4 hVR₂_root ((Nat.div_le_self V R₂).trans hVX)
    · rw [noncoprime_mod_coprime_filter_empty hcq, sum_empty, abs_zero]
      exact hEmod_nn q hq
  -- Bound `(Real.log X)^2 * ∑ q ∈ Icc 1 Q, (tau q)^5 * E_mod q ≤ (C_cs + C_main + C_rem) * scale X A`
  have htot_E : (Real.log (X : ℝ)) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * E_mod q) ≤
      (C_cs + C_main + C_rem) * scale X A := by
    have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
    have hHQ : H Q ≤ 2 * Real.log (X : ℝ) := (hmono hQX).trans hHX
    have hsplit_E : (Real.log (X : ℝ)) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * E_mod q) =
        (2 * (Real.log (X : ℝ)) ^ 2) * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q) +
        ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          (ε_log + 8 * (2 : ℝ) ^ 20 * ε_pl * (Real.log (X : ℝ)) ^ 22)) *
          (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * (q : ℝ)⁻¹) +
        ((Real.log (X : ℝ)) ^ 2 *
          (3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
            144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7)) *
          (∑ q ∈ Icc 1 Q, (tau q) ^ 5) := by
      have hpt_E : ∀ q ∈ Icc 1 Q, (Real.log (X : ℝ)) ^ 2 * ((tau q) ^ 5 * E_mod q) =
          (2 * (Real.log (X : ℝ)) ^ 2) * ((tau q) ^ 5 * fullProgErr X q) +
          ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
            (ε_log + 8 * (2 : ℝ) ^ 20 * ε_pl * (Real.log (X : ℝ)) ^ 22)) *
            ((tau q) ^ 5 * (q : ℝ)⁻¹) +
          ((Real.log (X : ℝ)) ^ 2 *
            (3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
              144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7)) *
            (tau q) ^ 5 := fun q _ => by dsimp [E_mod]; ring
      rw [mul_sum, sum_congr rfl hpt_E, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    rw [hsplit_E]
    -- Piece A: BV Cauchy-Schwarz
    have hA_bd : (2 * (Real.log (X : ℝ)) ^ 2) * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q) ≤
        C_cs * scale X A := by
      have hbv_Q := hbv_X Q hQ_bv
      have hcs := htau5_cs hl hQX
      have hsum_nn : 0 ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q :=
        sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nonneg q) 5) (fullProgErr_nonneg hl q)
      have hBbv1_pos : 0 < B_bv + 1 := by linarith
      have hsq : ((2 * (Real.log (X : ℝ)) ^ 2) * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q) ^ 2 ≤
          (C_cs * scale X A) ^ 2 := by
        have hLA := Real.rpow_pos_of_pos hlog_pos A
        have hpow : (Real.log (X : ℝ)) ^ (2 * A + 1060) =
            ((Real.log (X : ℝ)) ^ A) ^ 2 * (Real.log (X : ℝ)) ^ 1060 := by
          rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, mul_comm A 2,
            show 2 * A + 1060 = 2 * A + ((1060 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_add hlog_pos, Real.rpow_natCast]
        have hB1 : B_bv ≤ B_bv + 1 := by linarith
        have hbv_Q1 : (∑ q ∈ Icc 1 Q, BVCharacter.family X q) ≤ (B_bv + 1) * scale X (2 * A + 1060) :=
          hbv_Q.trans (mul_le_mul_of_nonneg_right hB1 (by unfold scale; positivity))
        calc ((2 * (Real.log (X : ℝ)) ^ 2) * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q) ^ 2
            = 4 * (Real.log (X : ℝ)) ^ 4 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * fullProgErr X q) ^ 2 := by ring
          _ ≤ 4 * (Real.log (X : ℝ)) ^ 4 *
                (K5 * (X : ℝ) * (Real.log (X : ℝ)) ^ 1025 * ((B_bv + 1) * scale X (2 * A + 1060))) :=
              mul_le_mul_of_nonneg_left
                (hcs.trans (mul_le_mul_of_nonneg_left hbv_Q1 (by positivity))) (by positivity)
          _ ≤ (C_cs * scale X A) ^ 2 := by
              dsimp [C_cs]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              unfold scale; rw [hpow, div_pow]
              have hLA2 : 0 < ((Real.log (X : ℝ)) ^ A) ^ 2 := sq_pos_of_pos hLA
              have hL1060 : 0 < (Real.log (X : ℝ)) ^ 1060 := pow_pos hlog_pos 1060
              simp only [mul_div_assoc']
              rw [div_le_div_iff₀ (mul_pos hLA2 hL1060) hLA2]
              have h1060 : (Real.log (X : ℝ)) ^ 1060 =
                  (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ 1025 * (Real.log (X : ℝ)) ^ 31 := by
                rw [← pow_add, ← pow_add]
              rw [h1060]
              have h1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 31 := one_le_pow₀ hl
              have hL1025_nn : 0 ≤ (Real.log (X : ℝ)) ^ 1025 := by positivity
              generalize (Real.log (X : ℝ)) ^ 1025 = L1025 at hL1025_nn ⊢
              have hpre : 0 ≤ 4 * K5 * (B_bv + 1) * (X : ℝ) ^ 2 *
                  ((Real.log (X : ℝ)) ^ A) ^ 2 * ((Real.log (X : ℝ)) ^ 4 * L1025) := by positivity
              have hlhs : 4 * (Real.log (X : ℝ)) ^ 4 *
                  (K5 * (X : ℝ) * L1025 * ((B_bv + 1) * (X : ℝ))) * ((Real.log (X : ℝ)) ^ A) ^ 2 =
                  (4 * K5 * (B_bv + 1) * (X : ℝ) ^ 2 *
                    ((Real.log (X : ℝ)) ^ A) ^ 2 * ((Real.log (X : ℝ)) ^ 4 * L1025)) * 1 := by ring
              have hrhs : 2 ^ 2 * (K5 * (B_bv + 1)) * (X : ℝ) ^ 2 *
                  (((Real.log (X : ℝ)) ^ A) ^ 2 * ((Real.log (X : ℝ)) ^ 4 * L1025 * (Real.log (X : ℝ)) ^ 31)) =
                  (4 * K5 * (B_bv + 1) * (X : ℝ) ^ 2 *
                    ((Real.log (X : ℝ)) ^ A) ^ 2 * ((Real.log (X : ℝ)) ^ 4 * L1025)) *
                    (Real.log (X : ℝ)) ^ 31 := by ring
              rw [hlhs, hrhs]
              exact mul_le_mul_of_nonneg_left h1 hpre
      have hrhs_nn : 0 ≤ C_cs * scale X A := by dsimp [C_cs]; unfold scale; positivity
      rw [← Real.sqrt_sq (mul_nonneg (by positivity) hsum_nn), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq
    -- Piece B: `logInv` + `plainInv` main error
    have hB_bd : ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
        (ε_log + 8 * (2 : ℝ) ^ 20 * ε_pl * (Real.log (X : ℝ)) ^ 22)) *
        (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * (q : ℝ)⁻¹) ≤ C_main * scale X A := by
      have hq_inv5 : (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * (q : ℝ)⁻¹) ≤
          (2 : ℝ) ^ 32 * (Real.log (X : ℝ)) ^ 32 :=
        (tau_pow_inv_sum 5 Q).trans
          ((pow_le_pow_left₀ (hpos Q) hHQ 32).trans_eq (mul_pow 2 _ 32))
      have hLA := Real.rpow_pos_of_pos hlog_pos A
      have h1 : ε_log * (Real.log (X : ℝ)) ^ 34 ≤ M_log / (Real.log (X : ℝ)) ^ A := by
        dsimp [ε_log]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) hLA]
        have hp : (Real.log (X : ℝ)) ^ 34 * (Real.log (X : ℝ)) ^ A ≤
            (Real.log (X : ℝ)) ^ (A + 62) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 34, ← Real.rpow_add hlog_pos]
          exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
        calc M_log * (Real.log (X : ℝ)) ^ 34 * (Real.log (X : ℝ)) ^ A
            = M_log * ((Real.log (X : ℝ)) ^ 34 * (Real.log (X : ℝ)) ^ A) := by ring
          _ ≤ M_log * (Real.log (X : ℝ)) ^ (A + 62) := mul_le_mul_of_nonneg_left hp hM_log
      have h2 : ε_pl * (Real.log (X : ℝ)) ^ 56 ≤ M_pl / (Real.log (X : ℝ)) ^ A := by
        dsimp [ε_pl]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) hLA]
        have hp : (Real.log (X : ℝ)) ^ 56 * (Real.log (X : ℝ)) ^ A ≤
            (Real.log (X : ℝ)) ^ (A + 63) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 56, ← Real.rpow_add hlog_pos]
          exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
        calc M_pl * (Real.log (X : ℝ)) ^ 56 * (Real.log (X : ℝ)) ^ A
            = M_pl * ((Real.log (X : ℝ)) ^ 56 * (Real.log (X : ℝ)) ^ A) := by ring
          _ ≤ M_pl * (Real.log (X : ℝ)) ^ (A + 63) := mul_le_mul_of_nonneg_left hp hM_pl
      calc ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
              (ε_log + 8 * (2 : ℝ) ^ 20 * ε_pl * (Real.log (X : ℝ)) ^ 22)) *
              (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * (q : ℝ)⁻¹)
          ≤ ((X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
              (ε_log + 8 * (2 : ℝ) ^ 20 * ε_pl * (Real.log (X : ℝ)) ^ 22)) *
              ((2 : ℝ) ^ 32 * (Real.log (X : ℝ)) ^ 32) :=
            mul_le_mul_of_nonneg_left hq_inv5 (by dsimp [ε_log, ε_pl]; positivity)
        _ = (2 : ℝ) ^ 32 * (X : ℝ) * (ε_log * (Real.log (X : ℝ)) ^ 34 +
              8 * (2 : ℝ) ^ 20 * (ε_pl * (Real.log (X : ℝ)) ^ 56)) := by ring
        _ ≤ (2 : ℝ) ^ 32 * (X : ℝ) * (M_log / (Real.log (X : ℝ)) ^ A +
              8 * (2 : ℝ) ^ 20 * (M_pl / (Real.log (X : ℝ)) ^ A)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
        _ = C_main * scale X A := by dsimp [C_main]; unfold scale; ring
    -- Piece C: Prime-power + lattice-counting remainder
    have hC_bd : ((Real.log (X : ℝ)) ^ 2 *
        (3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
          144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7)) *
        (∑ q ∈ Icc 1 Q, (tau q) ^ 5) ≤ C_rem * scale X A := by
      have hq_sum5 : (∑ q ∈ Icc 1 Q, (tau q) ^ 5) ≤
          (2 : ℝ) ^ 32 * (X : ℝ) ^ (1 / 2 - η₀) * (Real.log (X : ℝ)) ^ 32 := by
        have h1 : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₀) :=
          hQ_pow.trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
        calc (∑ q ∈ Icc 1 Q, (tau q) ^ 5)
            ≤ (Q : ℝ) * (H Q) ^ 32 := tau_pow_sum 5 Q
          _ ≤ (X : ℝ) ^ (1 / 2 - η₀) * (2 * Real.log (X : ℝ)) ^ 32 :=
              mul_le_mul h1 (pow_le_pow_left₀ (hpos Q) hHQ 32) (pow_nonneg (hpos Q) 32) (by positivity)
          _ = (2 : ℝ) ^ 32 * (X : ℝ) ^ (1 / 2 - η₀) * (Real.log (X : ℝ)) ^ 32 := by
              rw [mul_pow 2 _ 32]; ring
      have hsqrt_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le X)
      have hTTZY_le : ((T * T * Z₀ * Y : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 + η₀ / 8) := by
        push_cast
        have hTT : (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ δ := by
          calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
                mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
                  (by positivity) (by positivity)
            _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
        have hZr : (Z₀ : ℝ) ≤ (X : ℝ) ^ (η₀ / 8) := Nat.floor_le (by unfold root; positivity)
        have hYr : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) :=
          (Nat.floor_le (by positivity)).trans
            (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))
        calc (T : ℝ) * (T : ℝ) * (Z₀ : ℝ) * (Y : ℝ)
            ≤ (X : ℝ) ^ δ * (X : ℝ) ^ (η₀ / 8) * (X : ℝ) ^ (1 / 2 - δ) :=
              mul_le_mul (mul_le_mul hTT hZr (by positivity) (by positivity)) hYr
                (by positivity) (by positivity)
          _ = (X : ℝ) ^ (1 / 2 + η₀ / 8) := by
              rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
      have hexc_X : ((exceptional X).card : ℝ) ≤ (C_exc + 1) * (X : ℝ) ^ (η₀ / 8) := by
        have hX4 : X ≤ X ^ 4 := by
          calc X = X * 1 := (mul_one X).symm
            _ ≤ X * (X * (X * X)) := Nat.mul_le_mul_left X (Nat.mul_pos hx1 (Nat.mul_pos hx1 hx1))
            _ = X ^ 4 := by ring
        have hc := hexc X X (by omega) hx1 hX4
        rw [root, show 4 * η₀ / 32 = η₀ / 8 by ring] at hc
        exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hbrack : 3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
          144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7 ≤
          (3 + 144 * (C_exc + 1)) * (X : ℝ) ^ (1 / 2 + η₀ / 4) * (Real.log (X : ℝ)) ^ 7 := by
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 + η₀ / 4) :=
          Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
        have hL17 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 7 := by
          simpa using pow_le_pow_right₀ hl (show 1 ≤ 7 by decide)
        have hterm1 : 3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) ≤
            3 * (X : ℝ) ^ (1 / 2 + η₀ / 4) * (Real.log (X : ℝ)) ^ 7 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hsqrt_le.trans h1) (by norm_num))
            hL17 hlog_pos.le (by positivity)
        have hterm2 : 144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) *
            (Real.log (X : ℝ)) ^ 7 ≤
            144 * (C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₀ / 4) * (Real.log (X : ℝ)) ^ 7 := by
          have hm : ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) ≤
              (C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₀ / 4) := by
            calc ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ)
                ≤ (X : ℝ) ^ (1 / 2 + η₀ / 8) * ((C_exc + 1) * (X : ℝ) ^ (η₀ / 8)) :=
                  mul_le_mul hTTZY_le hexc_X (Nat.cast_nonneg _) (by positivity)
              _ = (C_exc + 1) * ((X : ℝ) ^ (1 / 2 + η₀ / 8) * (X : ℝ) ^ (η₀ / 8)) := by ring
              _ = (C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₀ / 4) := by
                  rw [← Real.rpow_add hXp]; congr 2; ring
          calc 144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7
              = 144 * (((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ)) * (Real.log (X : ℝ)) ^ 7 := by ring
            _ ≤ 144 * ((C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₀ / 4)) * (Real.log (X : ℝ)) ^ 7 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)
            _ = _ := by ring
        linarith
      have hpow_sc : (X : ℝ) ^ (1 - 3 * η₀ / 4) * (Real.log (X : ℝ)) ^ 41 ≤ scale X A := by
        unfold scale
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
        have hp : (Real.log (X : ℝ)) ^ 41 * (Real.log (X : ℝ)) ^ A ≤
            (Real.log (X : ℝ)) ^ (A + 45) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 41, ← Real.rpow_add hlog_pos]
          exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
        calc (X : ℝ) ^ (1 - 3 * η₀ / 4) * (Real.log (X : ℝ)) ^ 41 * (Real.log (X : ℝ)) ^ A
            = (X : ℝ) ^ (1 - 3 * η₀ / 4) * ((Real.log (X : ℝ)) ^ 41 * (Real.log (X : ℝ)) ^ A) := by ring
          _ ≤ (X : ℝ) ^ (1 - 3 * η₀ / 4) * (Real.log (X : ℝ)) ^ (A + 45) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ (X : ℝ) ^ (1 - 3 * η₀ / 4) * (root X (3 * η₀ / 4) / 2) :=
              mul_le_mul_of_nonneg_left hrem_marg (by positivity)
          _ ≤ (X : ℝ) ^ (1 - 3 * η₀ / 4) * root X (3 * η₀ / 4) :=
              mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
          _ = (X : ℝ) := by
              unfold root
              rw [← Real.rpow_add hXp, show 1 - 3 * η₀ / 4 + 3 * η₀ / 4 = 1 by ring, Real.rpow_one]
      calc ((Real.log (X : ℝ)) ^ 2 *
              (3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
                144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7)) *
              (∑ q ∈ Icc 1 Q, (tau q) ^ 5)
          ≤ ((Real.log (X : ℝ)) ^ 2 *
              ((3 + 144 * (C_exc + 1)) * (X : ℝ) ^ (1 / 2 + η₀ / 4) * (Real.log (X : ℝ)) ^ 7)) *
              ((2 : ℝ) ^ 32 * (X : ℝ) ^ (1 / 2 - η₀) * (Real.log (X : ℝ)) ^ 32) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hbrack (sq_nonneg _)) hq_sum5
              (sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) 5) (by positivity)
        _ = C_rem * ((X : ℝ) ^ (1 - 3 * η₀ / 4) * (Real.log (X : ℝ)) ^ 41) := by
            dsimp [C_rem]
            have hexp : (X : ℝ) ^ (1 / 2 + η₀ / 4) * (X : ℝ) ^ (1 / 2 - η₀) =
                (X : ℝ) ^ (1 - 3 * η₀ / 4) := by
              rw [← Real.rpow_add hXp]; congr 1; ring
            calc ((Real.log (X : ℝ)) ^ 2 *
                    ((3 + 144 * (C_exc + 1)) * (X : ℝ) ^ (1 / 2 + η₀ / 4) * (Real.log (X : ℝ)) ^ 7)) *
                    ((2 : ℝ) ^ 32 * (X : ℝ) ^ (1 / 2 - η₀) * (Real.log (X : ℝ)) ^ 32)
                = (2 : ℝ) ^ 32 * (3 + 144 * (C_exc + 1)) *
                    ((X : ℝ) ^ (1 / 2 + η₀ / 4) * (X : ℝ) ^ (1 / 2 - η₀)) *
                    (Real.log (X : ℝ)) ^ 41 := by ring
              _ = _ := by rw [hexp]; ring
        _ ≤ C_rem * scale X A := mul_le_mul_of_nonneg_left hpow_sc (by dsimp [C_rem]; positivity)
    exact (add_le_add (add_le_add hA_bd hB_bd) hC_bd).trans_eq (by ring)
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  dsimp only
  refine ⟨?_, ?_⟩
  · -- Unweighted progression sum
    have h1 : (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * Real.log (X : ℝ) *
        |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
          K_right_sieved T U V Y Z₀ ρ m|) ≤
        (Real.log (X : ℝ)) ^ 2 * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * E_mod q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      have hq_bd := hper_q_s q hq t_hi (mem_Icc.mpr ⟨hY_thi, le_rfl⟩)
      have hL12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      calc (tau q) ^ 5 * Real.log (X : ℝ) * |∑ m ∈ _, _|
          ≤ (tau q) ^ 5 * (Real.log (X : ℝ)) ^ 2 * E_mod q :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hL12 (pow_nonneg (tau_nonneg q) 5))
              hq_bd (abs_nonneg _) (mul_nonneg (pow_nonneg (tau_nonneg q) 5) (sq_nonneg _))
        _ = (Real.log (X : ℝ)) ^ 2 * ((tau q) ^ 5 * E_mod q) := by ring
    exact h1.trans (htot_E.trans (mul_le_mul_of_nonneg_right (by linarith) hsc_nn))
  · -- `Real.log (X - m)`-weighted progression sum
    have h2 : (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * Real.log (X : ℝ) *
        |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
          Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m|) ≤
        (Real.log (X : ℝ)) ^ 2 * ∑ q ∈ Icc 1 Q, (tau q) ^ 5 * E_mod q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      have hlog_q : |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
          Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤
          E_mod q * Real.log (X : ℝ) := by
        let t₂ := min t_hi (X - 2)
        have hY_t2 : Y ≤ t₂ := le_min hY_thi (by
          have hYr : (Y : ℝ) ≤ Real.sqrt X :=
            ((Nat.floor_le (by positivity)).trans
              (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))).trans
              (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
          have hY_sq : Y ≤ Nat.sqrt X := by
            rw [Nat.le_sqrt]
            have hsq := mul_le_mul hYr hYr (Nat.cast_nonneg Y) (Real.sqrt_nonneg X)
            rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq
            exact_mod_cast hsq
          have hsq3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ X)
          have hmul_sq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
          have hY2_X : Y + 2 ≤ X := by nlinarith
          omega)
        have htrim : (∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m) =
            ∑ m ∈ (Ioc Y t₂).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
              Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m := by
          symm; apply sum_subset (filter_subset_filter _ (Ioc_subset_Ioc le_rfl (min_le_left _ _)))
          intro m hm hnot
          obtain ⟨hIo, hmc⟩ := mem_filter.mp hm
          rw [mem_filter] at hnot
          have hm_gt : X - 2 < m := by
            by_contra hle
            exact hnot ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hIo).1, le_min (mem_Ioc.mp hIo).2 (not_lt.mp hle)⟩, hmc⟩
          have hm_eq : m = X - 1 := by have := (mem_Ioc.mp hIo).2; omega
          have hXm1 : X - m = 1 := by omega
          rw [hXm1, Nat.cast_one, Real.log_one, zero_mul]
        rw [htrim]
        let c_q (m : ℕ) : ℝ :=
          if Nat.ModEq q m X ∧ Nat.Coprime m X then K_right_sieved T U V Y Z₀ ρ m else 0
        have heq_c : (∑ m ∈ (Ioc Y t₂).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m) =
            ∑ m ∈ Ioc Y t₂, c_q m * Real.log ((X - m : ℕ) : ℝ) := by
          rw [sum_filter]
          exact sum_congr rfl fun m _ => by dsimp [c_q]; split_ifs <;> ring
        rw [heq_c]
        refine abel_reflected_log_Ioc hY_t2 (min_le_right _ _) c_q (hEmod_nn q hq) fun s hs => ?_
        have hs_eq : (∑ m ∈ Ioc Y s, c_q m) =
            ∑ m ∈ (Ioc Y s).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
              K_right_sieved T U V Y Z₀ ρ m := by
          dsimp [c_q]; rw [sum_filter]
        rw [hs_eq]
        exact hper_q_s q hq s (Icc_subset_Icc le_rfl (min_le_left _ _) hs)
      calc (tau q) ^ 5 * Real.log (X : ℝ) * |∑ m ∈ _, _|
          ≤ (tau q) ^ 5 * (Real.log (X : ℝ)) * (E_mod q * Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_q (mul_nonneg (pow_nonneg (tau_nonneg q) 5) hlog_pos.le)
        _ = (Real.log (X : ℝ)) ^ 2 * ((tau q) ^ 5 * E_mod q) := by ring
    exact h2.trans (htot_E.trans (mul_le_mul_of_nonneg_right (by linarith) hsc_nn))

/-- Short-range `m ≤ Y` correlation bound against any `F_L` with `|F_L (X - m)| ≤ C_L * log X * τ(X - m)^4`. -/
theorem short_range_K_UVY_corr_le {X T U V Y : ℕ} {C_L : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hYX : Y ≤ X) (hC_L : 0 ≤ C_L)
    (ρ : ℕ → ℝ) (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 (min Y (X - 1)))
    (F_L : ℕ → ℝ)
    (hFL : ∀ m ∈ s, |F_L (X - m)| ≤ C_L * Real.log (X : ℝ) * (tau (X - m)) ^ 4) :
    |∑ m ∈ s, F_L (X - m) * boundedSqPresieve T ρ m * K_UVY U V Y m| ≤
      5 * C_L * (2 : ℝ) ^ 256 * Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258 := by
  have hX2 : 2 ≤ X := by
    by_contra hlt
    interval_cases X <;> simp at hl <;> linarith
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hHY : H Y ≤ 2 * Real.log (X : ℝ) := (hmono hYX).trans hHX
  let W := boundedSqPresieve T ρ
  have hpt : ∀ m ∈ s,
      |F_L (X - m) * W m * K_UVY U V Y m| ≤
        5 * C_L * (Real.log (X : ℝ)) ^ 2 * ((tau (X - m)) ^ 4 * (tau m) ^ 4) := by
    intro m hm
    obtain ⟨hm1, hm_hi⟩ := mem_Icc.mp (hs hm)
    have hmX1 : m ≤ X - 1 := hm_hi.trans (min_le_right _ _)
    have hmX : m ≤ X := hmX1.trans (Nat.sub_le X 1)
    have hW_t : W m ≤ (tau m) ^ 2 := by
      unfold W boundedSqPresieve
      have hb : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ u| ≤ tau m := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
          hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
        rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hK := K_UVY_abs_le_tau_sq hl hm1 hmX (U := U) (V := V) (Y := Y)
    have hW_nn : 0 ≤ W m := sq_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg hW_nn]
    calc |F_L (X - m)| * W m * |K_UVY U V Y m|
        ≤ (C_L * Real.log (X : ℝ) * (tau (X - m)) ^ 4) * (tau m) ^ 2 *
            (5 * (tau m) ^ 2 * Real.log (X : ℝ)) :=
          mul_le_mul (mul_le_mul (hFL m hm) hW_t hW_nn (by positivity)) hK
            (abs_nonneg _) (by positivity)
      _ = 5 * C_L * (Real.log (X : ℝ)) ^ 2 * ((tau (X - m)) ^ 4 * (tau m) ^ 4) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun m => (tau (X - m)) ^ 4) (fun m => (tau m) ^ 4)
  have hsumL : (∑ m ∈ s, ((tau (X - m)) ^ 4) ^ 2) ≤ (X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256 := by
    have hinj : Set.InjOn (fun m => X - m) s := by
      intro a ha b hb h; dsimp at h
      have := (mem_Icc.mp (hs ha)).2.trans (min_le_right _ _)
      have := (mem_Icc.mp (hs hb)).2.trans (min_le_right _ _)
      omega
    have heq : (∑ m ∈ s, ((tau (X - m)) ^ 4) ^ 2) = ∑ m ∈ s, (tau (X - m)) ^ 8 :=
      sum_congr rfl fun _ _ => by ring
    rw [heq, ← sum_image (f := fun k => (tau k) ^ 8) hinj]
    have hsubX : s.image (fun m => X - m) ⊆ Icc 1 X := by
      intro k hk; obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      have hmX1 : m ≤ X - 1 := (mem_Icc.mp (hs hm)).2.trans (min_le_right _ _)
      exact mem_Icc.mpr ⟨by omega, Nat.sub_le X m⟩
    exact (sum_le_sum_of_subset_of_nonneg hsubX (fun _ _ _ => pow_nonneg (tau_nonneg _) 8)).trans
      ((tau_pow_sum 8 X).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hpos X) hHX 256) (Nat.cast_nonneg X)))
  have hsumR : (∑ m ∈ s, ((tau m) ^ 4) ^ 2) ≤ (Y : ℝ) * (2 * Real.log (X : ℝ)) ^ 256 := by
    have heq : (∑ m ∈ s, ((tau m) ^ 4) ^ 2) = ∑ m ∈ s, (tau m) ^ 8 :=
      sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hsubY : s ⊆ Icc 1 Y := fun m hm =>
      mem_Icc.mpr ⟨(mem_Icc.mp (hs hm)).1, (mem_Icc.mp (hs hm)).2.trans (min_le_left _ _)⟩
    exact (sum_le_sum_of_subset_of_nonneg hsubY (fun _ _ _ => pow_nonneg (tau_nonneg _) 8)).trans
      ((tau_pow_sum 8 Y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hpos Y) hHY 256) (Nat.cast_nonneg Y)))
  have hsq_b : (5 * C_L * (Real.log (X : ℝ)) ^ 2 * ∑ m ∈ s, (tau (X - m)) ^ 4 * (tau m) ^ 4) ^ 2 ≤
      (5 * C_L * (2 : ℝ) ^ 256 * Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul hsumL hsumR (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hrt : (Real.sqrt ((Y : ℝ) * (X : ℝ))) ^ 2 = (Y : ℝ) * (X : ℝ) := Real.sq_sqrt (by positivity)
    have hrhs : (5 * C_L * (2 : ℝ) ^ 256 * Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258) ^ 2 =
        25 * C_L ^ 2 * (Real.log (X : ℝ)) ^ 4 *
          (((X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256) * ((Y : ℝ) * (2 * Real.log (X : ℝ)) ^ 256)) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hrt, mul_pow (2 : ℝ) (Real.log (X : ℝ)) 256,
        ← pow_mul (2 : ℝ) 256 2, show 256 * 2 = 256 + 256 by norm_num, pow_add (2 : ℝ) 256 256]
      ring
    rw [hrhs]
    calc (5 * C_L * (Real.log (X : ℝ)) ^ 2 * ∑ m ∈ s, (tau (X - m)) ^ 4 * (tau m) ^ 4) ^ 2
        = 25 * C_L ^ 2 * (Real.log (X : ℝ)) ^ 4 *
            (∑ m ∈ s, (tau (X - m)) ^ 4 * (tau m) ^ 4) ^ 2 := by ring
      _ ≤ 25 * C_L ^ 2 * (Real.log (X : ℝ)) ^ 4 *
            (((X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256) * ((Y : ℝ) * (2 * Real.log (X : ℝ)) ^ 256)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hnn1 : 0 ≤ 5 * C_L * (Real.log (X : ℝ)) ^ 2 * ∑ m ∈ s, (tau (X - m)) ^ 4 * (tau m) ^ 4 :=
    mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 4) (pow_nonneg (tau_nonneg _) 4))
  have hnn2 : 0 ≤ 5 * C_L * (2 : ℝ) ^ 256 * Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258 := by
    positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [← mul_sum, ← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]
  exact Real.sqrt_le_sqrt hsq_b

/-- Unconditional ZFC proof of `BilateralTypeIPremise` (`Paper 7`, Theorem 1.4(v), `eq:bilateral-typeI-kill`). -/
theorem bilateral_typeI_premise_unconditional
    {δ α_U η₁ A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ)
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 2) (ha : 0 < A) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ρ : ℕ → ℝ) (U₁ V₁ : ℕ),
        ρ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ), |ρ u| ≤ 1) →
        1 ≤ U₁ → 1 ≤ V₁ →
        ((U₁ * V₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁) →
        BilateralTypeIPremise X U₁ V₁
          (asymCutU X α_U) (asymCutVSq X δ α_U A) (asymYDeltaSq X δ A)
          (boundedSqPresieve (presieveCut X δ) ρ) (K₁ * scale X A) := by
  let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  let η₀ : ℝ := min η₁ η_R
  have hη₀ : 0 < η₀ := lt_min hη₁0 (by dsimp [η_R]; linarith)
  obtain ⟨K_agg, hK_agg, hagg⟩ := aggregate_sieved_K_UVY_progressions
    hδ0 hδ1 hα0 hα1 hη₁0 hη₁1 ha
  obtain ⟨C_tau, hC_tau, N_tau, htau10⟩ := tau_pow_10_corr_sum_le
  refine ⟨3 * K_agg + 10 * (2 : ℝ) ^ 256 + 4 * Real.sqrt C_tau + 1, by positivity, ?_⟩
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hV_ge2 : ∀ᶠ X : ℕ in atTop, 1 ≤ asymCutVSq X δ α_U A := by
    have hexp : 0 < 1 / 2 - δ - α_U := by linarith
    filter_upwards [margin (4 * (A + 450) + 270) ((1 / 2 - δ - α_U) / 2) (by positivity),
      hU_ge2, absorb A] with X hm hU2 hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1X : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hl : 1 ≤ Real.log (X : ℝ) := hxA.2.1
    have hU1 : 1 ≤ asymCutU X α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    unfold asymCutVSq asymCutV
    rw [max_eq_right hU1, Nat.le_div_iff_mul_le hU1, one_mul]
    have h2U : 2 * (asymCutU X α_U : ℝ) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      calc 2 * (asymCutU X α_U : ℝ) * (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270)
          ≤ 2 * (X : ℝ) ^ α_U * (root X ((1 / 2 - δ - α_U) / 2) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
              hm (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + (1 / 2 - δ - α_U) / 2) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ α_U * ((X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) / 2) =
                (X : ℝ) ^ α_U * (X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) by ring,
              ← Real.rpow_add hXp]
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270))
    have hU1r : (1 : ℝ) ≤ asymCutU X α_U := by exact_mod_cast hU1
    have hYr : (asymCutU X α_U : ℝ) ≤ (asymYDeltaSq X δ A : ℝ) := by
      unfold asymYDeltaSq asymYDelta yDeltaGen; linarith
    exact_mod_cast hYr
  have hZ_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hagg, hU_ge2, hV_ge2, hZ_ge4,
    margin (A + 260) (δ / 2) (by positivity),
    margin (A + (N_tau : ℝ) + 5) (η₀ / 16) (by positivity),
    absorb A]
    with X hagg_X hU2 hV1 hZ4 hshort_marg hhi_marg hxA
      ρ U₁ V₁ hρ1 hρ_sf hρ_bd hU₁1 hV₁1 hUV1_pow
  obtain ⟨h9, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hx1 : 1 ≤ X := by omega
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  let T := presieveCut X δ
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  let Z₀ := ⌊root X (η₀ / 8)⌋₊
  let W := boundedSqPresieve T ρ
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hUV_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [max_eq_right hU1]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  have hYr_le : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))
  have hY_X1 : Y ≤ X - 1 := by
    have hY_sq : (Y : ℝ) ≤ Real.sqrt X :=
      hYr_le.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hY_nsq : Y ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have hsq := mul_le_mul hY_sq hY_sq (Nat.cast_nonneg Y) (Real.sqrt_nonneg X)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq; exact_mod_cast hsq
    have hsq3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ X)
    have hmul_sq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    have hY1_X : Y + 1 ≤ X := by nlinarith
    omega
  have hYX : Y ≤ X := hY_X1.trans (Nat.sub_le X 1)
  have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root] at hZ4 ⊢; linarith)
  have hZX : Z₀ ≤ X := by
    have hZr : (Z₀ : ℝ) ≤ (X : ℝ) := by
      calc (Z₀ : ℝ) ≤ root X (η₀ / 8) := Nat.floor_le (by unfold root; positivity)
        _ ≤ (X : ℝ) ^ (1 : ℝ) := by
            unfold root
            exact Real.rpow_le_rpow_of_exponent_le h1X
              (by linarith [show η₀ < 1 / 2 from lt_of_le_of_lt (min_le_left _ _) hη₁1])
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hZr
  unfold BilateralTypeIPremise
  let M_good := (Icc 2 (X - 1)).filter
    (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card)
  let M_short := M_good.filter (fun m => m ≤ Y)
  let M_long := (Ioc Y (X - 1)).filter (fun m => Nat.Coprime m X)
  have hsplit_good : (∑ m ∈ M_good, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m) =
      (∑ m ∈ M_short, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m) +
      (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) *
        (if Squarefree m then W m * K_UVY U V Y m else 0)) := by
    have h1 : (∑ m ∈ M_good, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m) =
        (∑ m ∈ M_short, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m) +
        (∑ m ∈ M_good.filter (fun m => Y < m), lambdaTypeI U₁ V₁ (X - m) * (W m * K_UVY U V Y m)) := by
      dsimp [M_short]; simp only [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => by by_cases h : m ≤ Y <;> (simp [h, not_le.mp]; try ring)
    rw [h1]; congr 1
    have hrhs_f : (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) *
        (if Squarefree m then W m * K_UVY U V Y m else 0)) =
        ∑ m ∈ M_long.filter Squarefree, lambdaTypeI U₁ V₁ (X - m) * (W m * K_UVY U V Y m) := by
      conv_rhs => rw [sum_filter]
      exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrhs_f]
    have hsub_l : M_good.filter (fun m => Y < m) ⊆ M_long.filter Squarefree := by
      intro m hm
      obtain ⟨hmg, hYm⟩ := mem_filter.mp hm
      obtain ⟨hI, hcm, hsf, _⟩ := mem_filter.mp hmg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hYm, (mem_Icc.mp hI).2⟩, hcm⟩, hsf⟩
    apply sum_subset hsub_l
    intro m hm hnot
    obtain ⟨hml, hsf⟩ := mem_filter.mp hm
    obtain ⟨hIo, hcm⟩ := mem_filter.mp hml
    obtain ⟨hYm, hmX1⟩ := mem_Ioc.mp hIo
    have hm2 : 2 ≤ m := lt_of_le_of_lt (hU1.trans hU_le_Y) hYm
    rw [mem_filter] at hnot
    have hpr : m.Prime := by
      by_contra hnp
      exact hnot ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm2, hmX1⟩, hcm, hsf,
        (squarefree_composite_iff.mp ⟨hm2, hnp, hsf⟩).2⟩, hYm⟩
    rw [K_UVY_prime hU1 hV1 hpr, mul_zero, mul_zero]
  rw [hsplit_good]
  -- 1. Short range `M_short` (`m ≤ Y`)
  have hshort_bd : |∑ m ∈ M_short, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m| ≤
      10 * (2 : ℝ) ^ 256 * scale X A := by
    have hsub_s : M_short ⊆ Icc 1 (min Y (X - 1)) := fun m hm => by
      obtain ⟨hmg, hleY⟩ := mem_filter.mp hm
      obtain ⟨hm2, hmX1⟩ := mem_Icc.mp (mem_filter.mp hmg).1
      exact mem_Icc.mpr ⟨by omega, le_min hleY hmX1⟩
    have hFL : ∀ m ∈ M_short,
        |lambdaTypeI U₁ V₁ (X - m)| ≤ 2 * Real.log (X : ℝ) * (tau (X - m)) ^ 4 := by
      intro m hm
      obtain ⟨hm1, hm_hi⟩ := mem_Icc.mp (hsub_s hm)
      have hmX1 : m ≤ X - 1 := hm_hi.trans (min_le_right _ _)
      have hn1 : 1 ≤ X - m := by omega
      have htau1 : (1 : ℝ) ≤ tau (X - m) := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have htau_p : tau (X - m) ≤ (tau (X - m)) ^ 4 := by
        have : (1 : ℝ) ≤ (tau (X - m)) ^ 3 := one_le_pow₀ htau1
        nlinarith
      unfold lambdaTypeI
      change |(smallMu U₁ * ArithmeticFunction.log) (X - m) - (mixed U₁ V₁ * (ζ : AF)) (X - m)| ≤ _
      have h1 : |(smallMu U₁ * ArithmeticFunction.log) (X - m)| ≤ tau (X - m) * Real.log (X : ℝ) := by
        rw [mul_apply]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ z ∈ (X - m).divisorsAntidiagonal, |smallMu U₁ z.1 * ArithmeticFunction.log z.2|)
            ≤ ∑ _z ∈ (X - m).divisorsAntidiagonal, Real.log (X : ℝ) := by
              refine sum_le_sum fun z hz => ?_
              have hmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
              have hz2_pos : 1 ≤ z.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ hn1)
              have hz2_le : z.2 ≤ X := (Nat.le_of_dvd hn1 ⟨z.1, by rw [mul_comm, hmul]⟩).trans (Nat.sub_le X m)
              rw [abs_mul, ArithmeticFunction.log_apply,
                abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hz2_pos))]
              exact (mul_le_mul (VaughanReduction.smallmu_le U₁ z.1)
                (Real.log_le_log (by exact_mod_cast hz2_pos) (by exact_mod_cast hz2_le))
                (Real.log_nonneg (by exact_mod_cast hz2_pos)) zero_le_one).trans_eq (one_mul _)
          _ = tau (X - m) * Real.log (X : ℝ) := by
              rw [Nat.sum_divisorsAntidiagonal fun _ _ => Real.log (X : ℝ), sum_const, nsmul_eq_mul, tau]
      have h2 : |(mixed U₁ V₁ * (ζ : AF)) (X - m)| ≤ tau (X - m) * Real.log (X : ℝ) := by
        rw [coe_mul_zeta_apply]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ d ∈ (X - m).divisors, |mixed U₁ V₁ d|)
            ≤ ∑ _d ∈ (X - m).divisors, Real.log (X : ℝ) := by
              refine sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
              have hdX : d ≤ X := (Nat.le_of_dvd hn1 (Nat.mem_divisors.mp hd).1).trans (Nat.sub_le X m)
              exact (VaughanReduction.mixed_le U₁ V₁ d).trans
                (Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdX))
          _ = tau (X - m) * Real.log (X : ℝ) := by rw [sum_const, nsmul_eq_mul, tau]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      nlinarith
    have hsb := short_range_K_UVY_corr_le (U := U) (V := V) hl hYX zero_le_two ρ hρ_bd M_short hsub_s
      (lambdaTypeI U₁ V₁) hFL
    refine hsb.trans ?_
    have hrt_le : Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258 ≤ scale X A := by
      have hrt : Real.sqrt ((Y : ℝ) * (X : ℝ)) ≤ (X : ℝ) ^ (1 - δ / 2) := by
        calc Real.sqrt ((Y : ℝ) * (X : ℝ))
            ≤ Real.sqrt ((X : ℝ) ^ (1 / 2 - δ) * (X : ℝ) ^ (1 : ℝ)) :=
              Real.sqrt_le_sqrt (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hYr_le hXp.le)
          _ = (X : ℝ) ^ (3 / 4 - δ / 2) := by
              rw [← Real.rpow_add hXp, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; ring
          _ ≤ (X : ℝ) ^ (1 - δ / 2) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
      unfold scale
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
      have hp : (Real.log (X : ℝ)) ^ 258 * (Real.log (X : ℝ)) ^ A ≤
          (Real.log (X : ℝ)) ^ (A + 260) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 258, ← Real.rpow_add hlog_pos]
        exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
      calc Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258 * (Real.log (X : ℝ)) ^ A
          ≤ (X : ℝ) ^ (1 - δ / 2) * ((Real.log (X : ℝ)) ^ 258 * (Real.log (X : ℝ)) ^ A) := by
            have := mul_le_mul_of_nonneg_right hrt
              (mul_nonneg (pow_nonneg hlog_pos.le 258) (Real.rpow_pos_of_pos hlog_pos A).le)
            linarith
        _ ≤ (X : ℝ) ^ (1 - δ / 2) * (Real.log (X : ℝ)) ^ (A + 260) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ (X : ℝ) ^ (1 - δ / 2) * (root X (δ / 2) / 2) :=
            mul_le_mul_of_nonneg_left hshort_marg (by positivity)
        _ ≤ (X : ℝ) ^ (1 - δ / 2) * root X (δ / 2) :=
            mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
        _ = (X : ℝ) := by
            unfold root; rw [← Real.rpow_add hXp, show 1 - δ / 2 + δ / 2 = 1 by ring, Real.rpow_one]
    calc 5 * 2 * (2 : ℝ) ^ 256 * Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258
        = 10 * (2 : ℝ) ^ 256 * (Real.sqrt ((Y : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258) := by ring
      _ ≤ 10 * (2 : ℝ) ^ 256 * scale X A := mul_le_mul_of_nonneg_left hrt_le (by positivity)
  -- 2. Split `M_long` into high-`a₀ > Z₀` (`high_sqfactor_corr_tail`) and `K_right_sieved`
  have hlong_split :
      (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) *
        (if Squarefree m then W m * K_UVY U V Y m else 0)) =
      (∑ m ∈ M_long, (lambdaTypeI U₁ V₁ (X - m) * W m *
          (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
        ((if Squarefree m then (1 : ℝ) else 0) -
          ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)) +
      (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) * K_right_sieved T U V Y Z₀ ρ m) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hYm : Y < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
    have hdiff := K_UVY_sieved_diff_eq (T := T) (Z₀ := Z₀) hU_le_Y hV_le_Y hYm ρ
    dsimp [W] at hdiff ⊢
    linarith [congrArg (lambdaTypeI U₁ V₁ (X - m) * ·) hdiff]
  rw [hlong_split]
  have hhi_bd : |∑ m ∈ M_long, (lambdaTypeI U₁ V₁ (X - m) * W m *
        (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
      ((if Squarefree m then (1 : ℝ) else 0) -
        ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)| ≤
      4 * Real.sqrt C_tau * scale X A := by
    have hsub_l : M_long ⊆ Icc 1 (X - 1) := fun m hm => by
      obtain ⟨hYm, hmX1⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_Icc.mpr ⟨by omega, hmX1⟩
    have hΨ_bd : ∀ m ∈ M_long,
        |lambdaTypeI U₁ V₁ (X - m) * W m *
          (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))| ≤
        4 * (Real.log (X : ℝ)) ^ 3 * (tau (X - m)) ^ 5 * (tau m) ^ 4 := by
      intro m hm
      obtain ⟨hm1, hmX1⟩ := mem_Icc.mp (hsub_l hm)
      have hmX : m ≤ X := hmX1.trans (Nat.sub_le X 1)
      have hn1 : 1 ≤ X - m := by omega
      have htau_n1 : (1 : ℝ) ≤ tau (X - m) := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have htau_m1 : (1 : ℝ) ≤ tau m := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hL_TI : |lambdaTypeI U₁ V₁ (X - m)| ≤ 2 * (tau (X - m)) ^ 5 * Real.log (X : ℝ) := by
        unfold lambdaTypeI
        change |(smallMu U₁ * ArithmeticFunction.log) (X - m) - (mixed U₁ V₁ * (ζ : AF)) (X - m)| ≤ _
        have h1 : |(smallMu U₁ * ArithmeticFunction.log) (X - m)| ≤ tau (X - m) * Real.log (X : ℝ) := by
          rw [mul_apply]; refine (abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ z ∈ (X - m).divisorsAntidiagonal, |smallMu U₁ z.1 * ArithmeticFunction.log z.2|)
              ≤ ∑ _z ∈ (X - m).divisorsAntidiagonal, Real.log (X : ℝ) := by
                refine sum_le_sum fun z hz => ?_
                have hmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
                have hz2_pos : 1 ≤ z.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ hn1)
                have hz2_le : z.2 ≤ X := (Nat.le_of_dvd hn1 ⟨z.1, by rw [mul_comm, hmul]⟩).trans (Nat.sub_le X m)
                rw [abs_mul, ArithmeticFunction.log_apply, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hz2_pos))]
                exact (mul_le_mul (VaughanReduction.smallmu_le U₁ z.1)
                  (Real.log_le_log (by exact_mod_cast hz2_pos) (by exact_mod_cast hz2_le))
                  (Real.log_nonneg (by exact_mod_cast hz2_pos)) zero_le_one).trans_eq (one_mul _)
            _ = tau (X - m) * Real.log (X : ℝ) := by
                rw [Nat.sum_divisorsAntidiagonal fun _ _ => Real.log (X : ℝ), sum_const, nsmul_eq_mul, tau]
        have h2 : |(mixed U₁ V₁ * (ζ : AF)) (X - m)| ≤ tau (X - m) * Real.log (X : ℝ) := by
          rw [coe_mul_zeta_apply]; refine (abs_sum_le_sum_abs _ _).trans ?_
          calc (∑ d ∈ (X - m).divisors, |mixed U₁ V₁ d|)
              ≤ ∑ _d ∈ (X - m).divisors, Real.log (X : ℝ) := by
                refine sum_le_sum fun d hd => ?_
                have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
                have hdX : d ≤ X := (Nat.le_of_dvd hn1 (Nat.mem_divisors.mp hd).1).trans (Nat.sub_le X m)
                exact (VaughanReduction.mixed_le U₁ V₁ d).trans
                  (Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdX))
            _ = tau (X - m) * Real.log (X : ℝ) := by rw [sum_const, nsmul_eq_mul, tau]
        have hp5 : tau (X - m) ≤ (tau (X - m)) ^ 5 := by
          have : (1 : ℝ) ≤ (tau (X - m)) ^ 4 := one_le_pow₀ htau_n1
          nlinarith
        refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
        nlinarith
      have hW_t : W m ≤ (tau m) ^ 2 := by
        unfold W boundedSqPresieve
        have hb : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ u| ≤ tau m := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hlow_m : |WeightedPan.low m Y| ≤ (tau m) ^ 2 * Real.log (X : ℝ) := by
        unfold WeightedPan.low
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have heq : (∑ d ∈ Icc 2 Y, |if d ∣ m then weight d else 0|) =
            ∑ d ∈ (Icc 2 Y).filter (fun d => d ∣ m), |weight d| := by
          rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
        rw [heq]
        refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ)) fun d hd => ?_).trans ?_
        · obtain ⟨hdI, hdvd⟩ := mem_filter.mp hd
          exact BadModulus.weight_bound (by have := (mem_Icc.mp hdI).1; omega)
            ((Nat.le_of_dvd hm1 hdvd).trans hmX)
        · rw [nsmul_eq_mul]
          have h1 : (((Icc 2 Y).filter (fun d => d ∣ m)).card : ℝ) ≤ tau m := by
            rw [tau]; refine Nat.cast_le.mpr (card_le_card fun d hd => ?_)
            exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
          have h2 : tau m ≤ (tau m) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (h1.trans h2) hlog_pos.le
      have hI_m : |muTypeI U V m * Real.log (m : ℝ)| ≤ (tau m) ^ 2 * Real.log (X : ℝ) := by
        have hmuI : |muTypeI U V m| ≤ (tau m) ^ 2 := by
          unfold muTypeI; rw [abs_neg]; refine (abs_sum_le_sum_abs _ _).trans ?_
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
        rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
        exact mul_le_mul hmuI (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX))
          (Real.log_nonneg (by exact_mod_cast hm1)) (sq_nonneg _)
      have hbr : |-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ)| ≤
          2 * (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
        have ha1 := (abs_add_le (-WeightedPan.low m Y) (muTypeI U V m * Real.log (m : ℝ)))
        rw [abs_neg] at ha1
        have hL12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hL12 (sq_nonneg (tau m))
        linarith
      have hW_nn : 0 ≤ W m := sq_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg hW_nn]
      calc |lambdaTypeI U₁ V₁ (X - m)| * W m * |-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ)|
          ≤ (2 * (tau (X - m)) ^ 5 * Real.log (X : ℝ)) * (tau m) ^ 2 *
              (2 * (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul hL_TI hW_t hW_nn (by positivity)) hbr
              (abs_nonneg _) (by positivity)
        _ = 4 * (Real.log (X : ℝ)) ^ 3 * (tau (X - m)) ^ 5 * (tau m) ^ 4 := by ring
    have htail := high_sqfactor_corr_tail hl hZ1 hZX (by norm_num) hC_tau (htau10 hl)
      M_long hsub_l _ hΨ_bd
    refine htail.trans ?_
    have hZ_lo : root X (η₀ / 8) / 2 ≤ (Z₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (root X (η₀ / 8))
      have hr4 : 4 ≤ root X (η₀ / 8) := hZ4
      linarith
    have hsqZ : root X (η₀ / 16) / 2 ≤ Real.sqrt (Z₀ : ℝ) := by
      have h1 : Real.sqrt (root X (η₀ / 8) / 2) ≤ Real.sqrt (Z₀ : ℝ) := Real.sqrt_le_sqrt hZ_lo
      refine le_trans ?_ h1
      rw [Real.sqrt_div (by unfold root; positivity)]
      have hrt : Real.sqrt (root X (η₀ / 8)) = root X (η₀ / 16) := by
        unfold root; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; ring
      rw [hrt]
      exact div_le_div_of_nonneg_left (by unfold root; positivity) (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
    have hsc_Z : ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) ≤ scale X A := by
      unfold scale
      have hr16_pos : 0 < root X (η₀ / 16) := by unfold root; positivity
      have hdiv_le : (X : ℝ) / Real.sqrt (Z₀ : ℝ) ≤ 2 * (X : ℝ) / root X (η₀ / 16) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hZ1)) hr16_pos]
        nlinarith [hsqZ, hXp]
      refine (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hlog_pos.le _)).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hr16_pos (Real.rpow_pos_of_pos hlog_pos A)]
      have hp : (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A ≤
          (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) (N_tau + 3), ← Real.rpow_add hlog_pos]
        exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
      calc 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A
          = 2 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A) := by
            generalize (Real.log (X : ℝ)) ^ (N_tau + 3) = L; ring
        _ ≤ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ 2 * (X : ℝ) * (root X (η₀ / 16) / 2) :=
            mul_le_mul_of_nonneg_left hhi_marg (by positivity)
        _ = (X : ℝ) * root X (η₀ / 16) := by ring
    calc 4 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)
        = 4 * Real.sqrt C_tau * (((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)) := by ring
      _ ≤ 4 * Real.sqrt C_tau * scale X A := mul_le_mul_of_nonneg_left hsc_Z (by positivity)
  -- 3. `∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) * K_right_sieved m ≤ 3 * K_agg * scale X A`
  have hsieved_bd : |∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) * K_right_sieved T U V Y Z₀ ρ m| ≤
      3 * K_agg * scale X A := by
    let Q := U₁ * V₁
    have hQ1 : 1 ≤ Q := Nat.mul_pos hU₁1 hV₁1
    have hU₁_le_Q : U₁ ≤ Q := Nat.le_mul_of_pos_right U₁ hV₁1
    have hexp_L : ∀ m ∈ M_long,
        lambdaTypeI U₁ V₁ (X - m) =
          (∑ q ∈ Icc 1 Q,
            (if q ≤ U₁ then (moebius q : ℝ) else 0) *
              (if Nat.ModEq q m X then Real.log ((X - m : ℕ) : ℝ) else 0)) +
          (∑ q ∈ Icc 1 Q,
            (-(if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0) - mixed U₁ V₁ q) *
              (if Nat.ModEq q m X then (1 : ℝ) else 0)) := by
      intro m hm
      have hmX1 : m ≤ X - 1 := (mem_Ioc.mp (mem_filter.mp hm).1).2
      have hn1 : 1 ≤ X - m := by omega
      have hmod_iff : ∀ q : ℕ, q ∣ X - m ↔ Nat.ModEq q m X := fun q =>
        (Nat.modEq_iff_dvd' (by omega : m ≤ X)).symm
      unfold lambdaTypeI
      change (smallMu U₁ * ArithmeticFunction.log) (X - m) - (mixed U₁ V₁ * (ζ : AF)) (X - m) = _
      have hpart1 : (smallMu U₁ * ArithmeticFunction.log) (X - m) =
          ∑ q ∈ Icc 1 Q,
            if q ∣ X - m then
              (if q ≤ U₁ then (moebius q : ℝ) else 0) *
                (Real.log ((X - m : ℕ) : ℝ) - Real.log (q : ℝ))
            else 0 := by
        rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun q k => smallMu U₁ q * ArithmeticFunction.log k)]
        have hset1 : (X - m).divisors.filter (fun q => q ≤ Q) =
            (Icc 1 Q).filter (fun q => q ∣ X - m) := by
          ext q; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn1, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, by omega⟩, h.1.2⟩⟩
        have hsupp1 : (∑ q ∈ (X - m).divisors, smallMu U₁ q * ArithmeticFunction.log ((X - m) / q)) =
            ∑ q ∈ (X - m).divisors.filter (fun q => q ≤ Q),
              smallMu U₁ q * ArithmeticFunction.log ((X - m) / q) := by
          symm; apply sum_subset (filter_subset _ _)
          intro q _ hnot; rw [mem_filter] at hnot
          have hgt : U₁ < q := by
            by_contra hle; exact hnot ⟨by assumption, (not_lt.mp hle).trans hU₁_le_Q⟩
          unfold smallMu; rw [VaughanIdentity.low_apply, if_neg (not_le.mpr hgt), zero_mul]
        rw [hsupp1, hset1, sum_filter]
        refine sum_congr rfl fun q _ => ?_
        by_cases hqd : q ∣ X - m
        · rw [if_pos hqd]
          have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqd hn1
          have hk_pos : 0 < (X - m) / q := Nat.div_pos (Nat.le_of_dvd hn1 hqd) hq_pos
          have hlog_div : ArithmeticFunction.log ((X - m) / q) =
              Real.log ((X - m : ℕ) : ℝ) - Real.log (q : ℝ) := by
            rw [ArithmeticFunction.log_apply]
            have hmul : (q : ℝ) * (((X - m) / q : ℕ) : ℝ) = ((X - m : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' hqd
            rw [← hmul, Real.log_mul (by positivity) (by positivity)]; ring
          rw [hlog_div]; unfold smallMu; rw [VaughanIdentity.low_apply, intCoe_apply]
          split_ifs <;> ring
        · simp [hqd]
      have hpart2 : (mixed U₁ V₁ * (ζ : AF)) (X - m) =
          ∑ q ∈ Icc 1 Q, if q ∣ X - m then mixed U₁ V₁ q else 0 := by
        rw [coe_mul_zeta_apply]
        have hset2 : (X - m).divisors.filter (fun q => q ≤ Q) =
            (Icc 1 Q).filter (fun q => q ∣ X - m) := by
          ext q; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn1, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, by omega⟩, h.1.2⟩⟩
        have hsupp2 : (∑ q ∈ (X - m).divisors, mixed U₁ V₁ q) =
            ∑ q ∈ (X - m).divisors.filter (fun q => q ≤ Q), mixed U₁ V₁ q := by
          symm; apply sum_subset (filter_subset _ _)
          intro q _ hnot; rw [mem_filter] at hnot
          have hgt : U₁ * V₁ < q := not_le.mp fun hle => hnot ⟨by assumption, hle⟩
          exact VaughanIdentity.mixed_support hgt
        rw [hsupp2, hset2, sum_filter]
      rw [hpart1, hpart2, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      simp only [hmod_iff q]
      by_cases hm_mod : Nat.ModEq q m X <;> by_cases hqU : q ≤ U₁ <;>
        (simp [hm_mod, hqU]; try ring)
    have hfub_L : (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) * K_right_sieved T U V Y Z₀ ρ m) =
        (∑ q ∈ Icc 1 Q, (if q ≤ U₁ then (moebius q : ℝ) else 0) *
          ∑ m ∈ (Ioc Y (X - 1)).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m) +
        (∑ q ∈ Icc 1 Q, (-(if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0) - mixed U₁ V₁ q) *
          ∑ m ∈ (Ioc Y (X - 1)).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            K_right_sieved T U V Y Z₀ ρ m) := by
      have h1 : ∀ m ∈ M_long,
          lambdaTypeI U₁ V₁ (X - m) * K_right_sieved T U V Y Z₀ ρ m =
          (∑ q ∈ Icc 1 Q, (if q ≤ U₁ then (moebius q : ℝ) else 0) *
            (if Nat.ModEq q m X then Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m else 0)) +
          (∑ q ∈ Icc 1 Q, (-(if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0) - mixed U₁ V₁ q) *
            (if Nat.ModEq q m X then K_right_sieved T U V Y Z₀ ρ m else 0)) := by
        intro m hm; rw [hexp_L m hm, add_mul, sum_mul, sum_mul]
        congr 1 <;> (refine sum_congr rfl fun q _ => by split_ifs <;> ring)
      rw [sum_congr rfl h1, sum_add_distrib, sum_comm, sum_comm (s := M_long)]
      congr 1 <;>
      · refine sum_congr rfl fun q _ => ?_
        dsimp [M_long]
        rw [← mul_sum, ← sum_filter, filter_filter]
        congr 2; ext m; simp only [mem_filter]; tauto
    rw [hfub_L]
    obtain ⟨hagg_unw, hagg_log⟩ := hagg_X ρ Q (X - 1) hρ1 hρ_sf hρ_bd hUV1_pow hY_X1 le_rfl
    have hQX : Q ≤ X := by
      have hQr : (Q : ℝ) ≤ (X : ℝ) :=
        hUV1_pow.trans ((Real.rpow_le_rpow_of_exponent_le h1X (by linarith)).trans_eq (Real.rpow_one _))
      exact_mod_cast hQr
    have hlog_sum_le : |∑ q ∈ Icc 1 Q, (if q ≤ U₁ then (moebius q : ℝ) else 0) *
        ∑ m ∈ (Ioc Y (X - 1)).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
          Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A := by
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)).trans hagg_log
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have htau1 : (1 : ℝ) ≤ (tau q) ^ 5 := one_le_pow₀ (by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
      have hc_le : |if q ≤ U₁ then (moebius q : ℝ) else 0| ≤ (tau q) ^ 5 * Real.log (X : ℝ) := by
        have h1 : |if q ≤ U₁ then (moebius q : ℝ) else 0| ≤ 1 := by
          split_ifs
          · exact_mod_cast abs_moebius_le_one
          · norm_num
        nlinarith
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
    have hunw_sum_le : |∑ q ∈ Icc 1 Q,
        (-(if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0) - mixed U₁ V₁ q) *
          ∑ m ∈ (Ioc Y (X - 1)).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            K_right_sieved T U V Y Z₀ ρ m| ≤ 2 * K_agg * scale X A := by
      have h2agg : 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 5 * Real.log (X : ℝ) *
          |∑ m ∈ (Ioc Y (X - 1)).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            K_right_sieved T U V Y Z₀ ρ m|) ≤ 2 * K_agg * scale X A := by
        linarith
      rw [mul_sum] at h2agg
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)).trans h2agg
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      have htau1 : (1 : ℝ) ≤ (tau q) ^ 5 := one_le_pow₀ (by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
      have hlogq : Real.log (q : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqQ.trans hQX)
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      have hc1 : |if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0| ≤ Real.log (X : ℝ) := by
        split_ifs
        · rw [abs_mul, abs_of_nonneg hlogq_nn]
          have hmu : |(moebius q : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          calc |(moebius q : ℝ)| * Real.log (q : ℝ) ≤ 1 * Real.log (X : ℝ) :=
                mul_le_mul hmu hlogq hlogq_nn zero_le_one
            _ = Real.log (X : ℝ) := one_mul _
        · rw [abs_zero]; exact hlog_pos.le
      have hc2 : |mixed U₁ V₁ q| ≤ Real.log (X : ℝ) :=
        (VaughanReduction.mixed_le U₁ V₁ q).trans hlogq
      have hcoeff : |-(if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0) - mixed U₁ V₁ q| ≤
          2 * ((tau q) ^ 5 * Real.log (X : ℝ)) := by
        have htri := abs_sub (-(if q ≤ U₁ then (moebius q : ℝ) * Real.log (q : ℝ) else 0)) (mixed U₁ V₁ q)
        rw [abs_neg] at htri
        nlinarith
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add hlog_sum_le hunw_sum_le).trans_eq (by ring))
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  have htri_all := (abs_add_le
    (∑ m ∈ M_short, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m)
    ((∑ m ∈ M_long, (lambdaTypeI U₁ V₁ (X - m) * W m *
        (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
      ((if Squarefree m then (1 : ℝ) else 0) -
        ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)) +
     (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) * K_right_sieved T U V Y Z₀ ρ m))).trans
    (add_le_add le_rfl (abs_add_le _ _))
  calc |∑ m ∈ M_short, lambdaTypeI U₁ V₁ (X - m) * W m * K_UVY U V Y m +
          ((∑ m ∈ M_long, (lambdaTypeI U₁ V₁ (X - m) * W m *
              (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
            ((if Squarefree m then (1 : ℝ) else 0) -
              ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)) +
           (∑ m ∈ M_long, lambdaTypeI U₁ V₁ (X - m) * K_right_sieved T U V Y Z₀ ρ m))|
      ≤ 10 * (2 : ℝ) ^ 256 * scale X A + (4 * Real.sqrt C_tau * scale X A + 3 * K_agg * scale X A) :=
        htri_all.trans (add_le_add hshort_bd (add_le_add hhi_bd hsieved_bd))
    _ = (3 * K_agg + 10 * (2 : ℝ) ^ 256 + 4 * Real.sqrt C_tau) * scale X A := by ring
    _ ≤ (3 * K_agg + 10 * (2 : ℝ) ^ 256 + 4 * Real.sqrt C_tau + 1) * scale X A :=
        mul_le_mul_of_nonneg_right (by linarith) hsc_nn

/-- Complete unconditional ZFC proof of Theorem 1.4(v) (`eq:bilateral-typeI-kill` + mean-zero
    bilateral Type-II Goldbach reduction, zero premises). -/
theorem theorem14v_bilateral_typeII_RX_unconditional
    {δ α_U α_U1 α_V1 η₁ A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ)
    (hαU1 : 0 < α_U1) (hαV1 : 0 < α_V1) (hη₁0 : 0 < η₁)
    (hsum1 : α_U1 + α_V1 ≤ 1 / 2 - η₁) (ha : 0 < A) :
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
        let U₁ := ⌊(X : ℝ) ^ α_U1⌋₊
        let V₁ := ⌊(X : ℝ) ^ α_V1⌋₊
        |R X - ((X : ℝ) * singular X +
          ∑ m ∈ (Icc 2 (X - 1)).filter
              (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card),
            lambdaTypeII U₁ V₁ (X - m) * W m * K_UVY U V Y m)| ≤ K * scale X A := by
  have hη₁1 : η₁ < 1 / 2 := by linarith
  obtain ⟨K₀, hK₀, hRX⟩ := squarefree_coprime_composite_RX_unconditional hδ0 hδ1 hα0 hα1 ha
  obtain ⟨K₁, hK₁, hTI⟩ := bilateral_typeI_premise_unconditional hδ0 hδ1 hα0 hα1 hη₁0 hη₁1 ha
  refine ⟨K₀ + K₁ + 5 * (2 : ℝ) ^ 128 + 1, by positivity, ?_⟩
  have hU1_ge1 := ((tendsto_rpow_atTop hαU1).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hV1_ge1 := ((tendsto_rpow_atTop hαV1).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hRX, hTI, hU1_ge1, hV1_ge1,
    margin (A + 132) ((1 - α_V1) / 2) (by linarith),
    absorb A] with X hRX_X hTI_X hU1_2 hV1_2 hV1_marg hxA he ρ hρ
  obtain ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  obtain ⟨h9, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  let U₁ := ⌊(X : ℝ) ^ α_U1⌋₊
  let V₁ := ⌊(X : ℝ) ^ α_V1⌋₊
  have hU₁1 : 1 ≤ U₁ := Nat.le_floor (by dsimp at hU1_2; norm_num; linarith)
  have hV₁1 : 1 ≤ V₁ := Nat.le_floor (by dsimp at hV1_2; norm_num; linarith)
  have hUV1_pow : ((U₁ * V₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁) := by
    push_cast
    calc (U₁ : ℝ) * (V₁ : ℝ) ≤ (X : ℝ) ^ α_U1 * (X : ℝ) ^ α_V1 :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
      _ = (X : ℝ) ^ (α_U1 + α_V1) := (Real.rpow_add hXp α_U1 α_V1).symm
      _ ≤ (X : ℝ) ^ (1 / 2 - η₁) := Real.rpow_le_rpow_of_exponent_le h1X hsum1
  have hred := theorem14v_bilateral_typeII_reduction hl (ρ X) hρ_bd
    (hRX_X he ρ ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩)
    (hTI_X (ρ X) U₁ V₁ hρ1 hρ_sf hρ_bd hU₁1 hV₁1 hUV1_pow)
  refine hred.trans ?_
  have hsm_sc : Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130 ≤ scale X A := by
    have hrt : Real.sqrt ((V₁ : ℝ) * (X : ℝ)) ≤ (X : ℝ) ^ ((1 + α_V1) / 2) := by
      calc Real.sqrt ((V₁ : ℝ) * (X : ℝ))
          ≤ Real.sqrt ((X : ℝ) ^ α_V1 * (X : ℝ) ^ (1 : ℝ)) :=
            Real.sqrt_le_sqrt (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hXp.le)
        _ = (X : ℝ) ^ ((1 + α_V1) / 2) := by
            rw [← Real.rpow_add hXp, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; ring
    unfold scale
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    have hp : (Real.log (X : ℝ)) ^ 130 * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ (A + 132) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 130, ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
    calc Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130 * (Real.log (X : ℝ)) ^ A
        ≤ (X : ℝ) ^ ((1 + α_V1) / 2) * ((Real.log (X : ℝ)) ^ 130 * (Real.log (X : ℝ)) ^ A) := by
          have := mul_le_mul_of_nonneg_right hrt
            (mul_nonneg (pow_nonneg hlog_pos.le 130) (Real.rpow_pos_of_pos hlog_pos A).le)
          linarith
      _ ≤ (X : ℝ) ^ ((1 + α_V1) / 2) * (Real.log (X : ℝ)) ^ (A + 132) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ (X : ℝ) ^ ((1 + α_V1) / 2) * (root X ((1 - α_V1) / 2) / 2) :=
          mul_le_mul_of_nonneg_left hV1_marg (by positivity)
      _ ≤ (X : ℝ) ^ ((1 + α_V1) / 2) * root X ((1 - α_V1) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
      _ = (X : ℝ) := by
          unfold root
          rw [← Real.rpow_add hXp, show (1 + α_V1) / 2 + (1 - α_V1) / 2 = 1 by ring, Real.rpow_one]
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  have h5 : 5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130 ≤
      5 * (2 : ℝ) ^ 128 * scale X A := by
    calc 5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130
        = 5 * (2 : ℝ) ^ 128 * (Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130) := by ring
      _ ≤ 5 * (2 : ℝ) ^ 128 * scale X A := mul_le_mul_of_nonneg_left hsm_sc (by positivity)
  calc (K₀ * scale X A + K₁ * scale X A) +
          5 * (2 : ℝ) ^ 128 * Real.sqrt ((V₁ : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130
      ≤ (K₀ * scale X A + K₁ * scale X A) + 5 * (2 : ℝ) ^ 128 * scale X A := add_le_add_left h5 _
    _ = (K₀ + K₁ + 5 * (2 : ℝ) ^ 128) * scale X A := by ring
    _ ≤ (K₀ + K₁ + 5 * (2 : ℝ) ^ 128 + 1) * scale X A :=
        mul_le_mul_of_nonneg_right (by linarith) hsc_nn

def leftYCut (X : ℕ) (η₁ δ_L : ℝ) : ℕ := ⌊(X : ℝ) ^ (1 / 2 - η₁ - δ_L)⌋₊

def leftVCut (X : ℕ) (η₁ δ_L α_UL : ℝ) : ℕ :=
  leftYCut X η₁ δ_L / max 1 (asymCutU X α_UL)

/-- Finite-`X` right-factor peeling reduction for any left weight `F_L` satisfying
    `|F_L n| ≤ 2 * log X * (tau n)^5` on `n ∈ [1, X - 1]`: replaces `W (X - n) * K_UVY U V Y (X - n)`
    on `S_mid` by `K_right_sieved T U V Y Z₀ ρ m` on `M_long_L` up to `14 * √C_tau * (X / √Z₀) * (log X)^(N_tau + 3)`. -/
theorem right_factor_tau5_peel_bound
    {X T U V Y Y_L Z₀ N_tau : ℕ} {C_tau : ℝ}
    (h9 : 9 ≤ X) (hl : 1 ≤ Real.log (X : ℝ))
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUY : U ≤ Y) (hVY : V ≤ Y)
    (hY_YL_X : Y + Y_L + 2 ≤ X)
    (hZ1 : 1 ≤ Z₀) (hZX : Z₀ ≤ X)
    (hYZ_le : (Y : ℝ) ≤ (X : ℝ) / (Z₀ : ℝ))
    (hC_tau : 0 < C_tau)
    (htau10_X : (∑ m ∈ Icc 1 (X - 1), (tau (X - m)) ^ 10 * (tau m) ^ 10) ≤
      C_tau * (X : ℝ) * (Real.log (X : ℝ)) ^ N_tau)
    (ρ : ℕ → ℝ) (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1)
    (F_L : ℕ → ℝ)
    (hFL_bd : ∀ n ∈ Icc 1 (X - 1), |F_L n| ≤ 2 * Real.log (X : ℝ) * (tau n) ^ 5) :
    let S_mid := (Icc 1 (X - 2)).filter
      (fun n => Y_L < n ∧ Nat.Coprime n X ∧
        Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
    let M_long_L := (Ioc Y (X - Y_L - 1)).filter (fun m => Nat.Coprime m X)
    |(∑ n ∈ S_mid, F_L n * boundedSqPresieve T ρ (X - n) * K_UVY U V Y (X - n)) -
     (∑ m ∈ M_long_L, F_L (X - m) * K_right_sieved T U V Y Z₀ ρ m)| ≤
      14 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) := by
  dsimp only
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  let t_hi := X - Y_L - 1
  have hthi_X1 : t_hi ≤ X - 1 := by dsimp only [t_hi]; omega
  let W := boundedSqPresieve T ρ
  have hW_t : ∀ m : ℕ, W m ≤ (tau m) ^ 2 := by
    intro m; unfold W boundedSqPresieve
    have hb : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ u| ≤ tau m := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
        hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
      rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  let S_mid := (Icc 1 (X - 2)).filter
    (fun n => Y_L < n ∧ Nat.Coprime n X ∧
      Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  let M_mid := (Icc 2 t_hi).filter
    (fun m => Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card)
  let M_long_L := (Ioc Y t_hi).filter (fun m => Nat.Coprime m X)
  have hre : (∑ n ∈ S_mid, F_L n * W (X - n) * K_UVY U V Y (X - n)) =
      ∑ m ∈ M_mid, F_L (X - m) * W m * K_UVY U V Y m := by
    refine sum_bij' (fun n _ => X - n) (fun m _ => X - m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      dsimp only
      obtain ⟨hI, hYLn, _, hcm, hsfm, h2m⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnX2⟩ := mem_Icc.mp hI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by dsimp only [t_hi]; omega⟩, hcm, hsfm, h2m⟩
    · intro m hm
      dsimp only
      obtain ⟨hI, hcm, hsfm, h2m⟩ := mem_filter.mp hm
      obtain ⟨hm2, hm_thi⟩ := mem_Icc.mp hI
      dsimp only [t_hi] at hm_thi
      have hsub : X - (X - m) = m := by omega
      have hcn : Nat.Coprime (X - m) X := by
        have hmX : m ≤ X := by omega
        have hgcd : Nat.gcd (X - m) X = Nat.gcd m X := by
          apply Nat.dvd_antisymm
          · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have hd := Nat.dvd_sub' (Nat.gcd_dvd_right (X - m) X) (Nat.gcd_dvd_left (X - m) X)
            rwa [Nat.sub_sub_self hmX] at hd
          · exact Nat.dvd_gcd
              (Nat.dvd_sub' (Nat.gcd_dvd_right m X) (Nat.gcd_dvd_left m X))
              (Nat.gcd_dvd_right _ _)
        exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd.trans hcm.gcd_eq_one)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega, hcn, by simpa only [hsub] using ⟨hcm, hsfm, h2m⟩⟩
    · intro n hn; dsimp only; obtain ⟨hn1, hnX2⟩ := mem_Icc.mp (mem_filter.mp hn).1; omega
    · intro m hm; dsimp only; obtain ⟨hm2, hm_thi⟩ := mem_Icc.mp (mem_filter.mp hm).1; dsimp only [t_hi] at hm_thi; omega
    · intro n hn
      have hsub : X - (X - n) = n := by obtain ⟨hn1, hnX2⟩ := mem_Icc.mp (mem_filter.mp hn).1; omega
      dsimp only; rw [hsub]
  change |(∑ n ∈ S_mid, F_L n * W (X - n) * K_UVY U V Y (X - n)) -
    (∑ m ∈ M_long_L, F_L (X - m) * K_right_sieved T U V Y Z₀ ρ m)| ≤ _
  rw [hre]
  let M_sh := M_mid.filter (fun m => m ≤ Y)
  have hsp_sq : (∑ m ∈ M_mid, F_L (X - m) * W m * K_UVY U V Y m) =
      (∑ m ∈ M_sh, F_L (X - m) * W m * K_UVY U V Y m) +
      (∑ m ∈ M_long_L, (F_L (X - m) * W m *
          (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
        ((if Squarefree m then (1 : ℝ) else 0) -
          ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)) +
      (∑ m ∈ M_long_L, F_L (X - m) * K_right_sieved T U V Y Z₀ ρ m) := by
    have h1 : (∑ m ∈ M_mid, F_L (X - m) * W m * K_UVY U V Y m) =
        (∑ m ∈ M_sh, F_L (X - m) * W m * K_UVY U V Y m) +
        (∑ m ∈ M_long_L, F_L (X - m) * (if Squarefree m then W m * K_UVY U V Y m else 0)) := by
      have ha : (∑ m ∈ M_mid, F_L (X - m) * W m * K_UVY U V Y m) =
          (∑ m ∈ M_sh, F_L (X - m) * W m * K_UVY U V Y m) +
          (∑ m ∈ M_mid.filter (fun m => Y < m), F_L (X - m) * (W m * K_UVY U V Y m)) := by
        dsimp [M_sh]; simp only [sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun m _ => by by_cases h : m ≤ Y <;> (simp [h, not_le.mp]; try ring)
      rw [ha]; congr 1
      have hrhs_f : (∑ m ∈ M_long_L, F_L (X - m) * (if Squarefree m then W m * K_UVY U V Y m else 0)) =
          ∑ m ∈ M_long_L.filter Squarefree, F_L (X - m) * (W m * K_UVY U V Y m) := by
        conv_rhs => rw [sum_filter]
        exact sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hrhs_f]
      apply sum_subset
      · intro m hm
        obtain ⟨hmm, hYm⟩ := mem_filter.mp hm
        obtain ⟨hI, hcm, hsf, _⟩ := mem_filter.mp hmm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hYm, (mem_Icc.mp hI).2⟩, hcm⟩, hsf⟩
      · intro m hm hnot
        obtain ⟨hml, hsf⟩ := mem_filter.mp hm
        obtain ⟨hIo, hcm⟩ := mem_filter.mp hml
        obtain ⟨hYm, hm_thi⟩ := mem_Ioc.mp hIo
        have hm2 : 2 ≤ m := lt_of_le_of_lt (hU1.trans hUY) hYm
        rw [mem_filter] at hnot
        have hpr : m.Prime := by
          by_contra hnp
          exact hnot ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm2, hm_thi⟩, hcm, hsf,
            (squarefree_composite_iff.mp ⟨hm2, hnp, hsf⟩).2⟩, hYm⟩
        rw [K_UVY_prime hU1 hV1 hpr, mul_zero, mul_zero]
    rw [h1, add_assoc]; congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hYm : Y < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
    have hdf := K_UVY_sieved_diff_eq (T := T) (Z₀ := Z₀) hUY hVY hYm ρ
    dsimp [W] at hdf ⊢
    linarith [congrArg (F_L (X - m) * ·) hdf]
  rw [hsp_sq, add_sub_cancel_right]
  have hsh_sq_bd : |∑ m ∈ M_sh, F_L (X - m) * W m * K_UVY U V Y m| ≤
      10 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) := by
    have hsub1 : M_sh ⊆ Icc 1 (X - 1) := fun m hm => by
      obtain ⟨hm2, hm_thi⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1
      exact mem_Icc.mpr ⟨by omega, hm_thi.trans hthi_X1⟩
    have hpt_s : ∀ m ∈ M_sh,
        |F_L (X - m) * W m * K_UVY U V Y m| ≤
          10 * (Real.log (X : ℝ)) ^ 2 * ((tau (X - m)) ^ 5 * (tau m) ^ 5) := by
      intro m hm
      obtain ⟨hm1, hmX1⟩ := mem_Icc.mp (hsub1 hm)
      have hmX : m ≤ X := hmX1.trans (Nat.sub_le X 1)
      have hF := hFL_bd (X - m) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hK := K_UVY_abs_le_tau_sq hl hm1 hmX (U := U) (V := V) (Y := Y)
      have htm1 : (1 : ℝ) ≤ tau m := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hp45 : (tau m) ^ 4 ≤ (tau m) ^ 5 := by
        calc (tau m) ^ 4 = (tau m) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (tau m) ^ 4 * tau m := mul_le_mul_of_nonneg_left htm1 (pow_nonneg (tau_nonneg m) 4)
          _ = (tau m) ^ 5 := by ring
      have hW_nn : 0 ≤ W m := sq_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg hW_nn]
      calc |F_L (X - m)| * W m * |K_UVY U V Y m|
          ≤ (2 * Real.log (X : ℝ) * (tau (X - m)) ^ 5) * (tau m) ^ 2 *
              (5 * (tau m) ^ 2 * Real.log (X : ℝ)) :=
            mul_le_mul (mul_le_mul hF (hW_t m) hW_nn (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg _) 5))) hK
              (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg _) 5)) (sq_nonneg _))
        _ = 10 * (Real.log (X : ℝ)) ^ 2 * (tau (X - m)) ^ 5 * (tau m) ^ 4 := by ring
        _ ≤ 10 * (Real.log (X : ℝ)) ^ 2 * ((tau (X - m)) ^ 5 * (tau m) ^ 5) := by
            have hpre : 0 ≤ 10 * (Real.log (X : ℝ)) ^ 2 * (tau (X - m)) ^ 5 :=
              mul_nonneg (by positivity) (pow_nonneg (tau_nonneg _) 5)
            nlinarith [mul_le_mul_of_nonneg_left hp45 hpre]
    have hcard_sh : (M_sh.card : ℝ) ≤ (Y : ℝ) := by
      have hsubY : M_sh ⊆ Icc 1 Y := fun m hm =>
        mem_Icc.mpr ⟨(mem_Icc.mp (hsub1 hm)).1, (mem_filter.mp hm).2⟩
      exact_mod_cast (card_le_card hsubY).trans (by simp [Nat.card_Icc])
    have hcs := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq M_sh
      (fun m => (tau (X - m)) ^ 5 * (tau m) ^ 5)
    have hsum_t10 : (∑ m ∈ M_sh, ((tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2) ≤
        C_tau * (X : ℝ) * (Real.log (X : ℝ)) ^ N_tau := by
      have heq : (∑ m ∈ M_sh, ((tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2) =
          ∑ m ∈ M_sh, (tau (X - m)) ^ 10 * (tau m) ^ 10 :=
        sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact (sum_le_sum_of_subset_of_nonneg hsub1
        (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 10) (pow_nonneg (tau_nonneg _) 10))).trans htau10_X
    have hprod_sq : (∑ m ∈ M_sh, (tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2 ≤
        (Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau) ^ 2 := by
      have h1 := hcs.trans (mul_le_mul (hcard_sh.trans hYZ_le) hsum_t10
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      refine h1.trans ?_
      have h1L : (Real.log (X : ℝ)) ^ N_tau ≤ ((Real.log (X : ℝ)) ^ N_tau) ^ 2 := by
        have := one_le_pow₀ (n := N_tau) hl; nlinarith
      have hLN_nn : 0 ≤ (Real.log (X : ℝ)) ^ N_tau := pow_nonneg hlog_pos.le N_tau
      generalize (Real.log (X : ℝ)) ^ N_tau = LN at h1L hLN_nn ⊢
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hC_tau.le,
        Real.sq_sqrt (Nat.cast_nonneg Z₀)]
      calc ((X : ℝ) / (Z₀ : ℝ)) * (C_tau * (X : ℝ) * LN)
          = (C_tau * ((X : ℝ) ^ 2 / (Z₀ : ℝ))) * LN := by ring
        _ ≤ (C_tau * ((X : ℝ) ^ 2 / (Z₀ : ℝ))) * LN ^ 2 :=
            mul_le_mul_of_nonneg_left h1L (by positivity)
        _ = C_tau * ((X : ℝ) ^ 2 / (Z₀ : ℝ)) * LN ^ 2 := by ring
    have hnn1 : 0 ≤ ∑ m ∈ M_sh, (tau (X - m)) ^ 5 * (tau m) ^ 5 :=
      sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 5) (pow_nonneg (tau_nonneg _) 5)
    have hnn2 : 0 ≤ Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) *
        (Real.log (X : ℝ)) ^ N_tau := by positivity
    have hrt : (∑ m ∈ M_sh, (tau (X - m)) ^ 5 * (tau m) ^ 5) ≤
        Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau := by
      rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]; exact Real.sqrt_le_sqrt hprod_sq
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt_s).trans ?_)
    rw [← mul_sum]
    have hL23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 :=
      pow_le_pow_right₀ hl (by decide)
    calc 10 * (Real.log (X : ℝ)) ^ 2 * (∑ m ∈ M_sh, (tau (X - m)) ^ 5 * (tau m) ^ 5)
        ≤ 10 * (Real.log (X : ℝ)) ^ 2 *
            (Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau) :=
          mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = (10 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau) *
            (Real.log (X : ℝ)) ^ 2 := by ring
      _ ≤ (10 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau) *
            (Real.log (X : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hL23 (by positivity)
      _ = 10 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) := by
          rw [pow_add]; ring
  have hml_sub : M_long_L ⊆ Icc 1 (X - 1) := fun m hm => by
    obtain ⟨hYm, hm_thi⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega, hm_thi.trans hthi_X1⟩
  have hhiZ0_sq_bd :
      |∑ m ∈ M_long_L, (F_L (X - m) * W m *
          (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
        ((if Squarefree m then (1 : ℝ) else 0) -
          ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)| ≤
      4 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) := by
    refine high_sqfactor_corr_tail hl hZ1 hZX (by norm_num : (0 : ℝ) ≤ 4) hC_tau htau10_X
      M_long_L hml_sub _ fun m hm => ?_
    obtain ⟨hm1, hmX1⟩ := mem_Icc.mp (hml_sub hm)
    have hmX : m ≤ X := hmX1.trans (Nat.sub_le X 1)
    have hFL_5 := hFL_bd (X - m) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hlow_m : |WeightedPan.low m Y| ≤ (tau m) ^ 2 * Real.log (X : ℝ) := by
      unfold WeightedPan.low; refine (abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ d ∈ Icc 2 Y, |if d ∣ m then weight d else 0|) =
          ∑ d ∈ (Icc 2 Y).filter (fun d => d ∣ m), |weight d| := by
        rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
      rw [heq]
      refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ)) fun d hd =>
        BadModulus.weight_bound (by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega)
          ((Nat.le_of_dvd hm1 (mem_filter.mp hd).2).trans hmX)).trans ?_
      rw [nsmul_eq_mul]
      have hc : (((Icc 2 Y).filter (fun d => d ∣ m)).card : ℝ) ≤ tau m := by
        rw [tau]; refine Nat.cast_le.mpr (card_le_card fun d hd =>
          Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩)
      have htm1 : (1 : ℝ) ≤ tau m := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact mul_le_mul_of_nonneg_right (hc.trans (by nlinarith)) hlog_pos.le
    have hmuI_m : |muTypeI U V m| ≤ (tau m) ^ 2 := by
      unfold muTypeI; rw [abs_neg]; refine (abs_sum_le_sum_abs _ _).trans ?_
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
    have hI_m : |muTypeI U V m * Real.log (m : ℝ)| ≤ (tau m) ^ 2 * Real.log (X : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
      exact mul_le_mul hmuI_m (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX))
        (Real.log_nonneg (by exact_mod_cast hm1)) (sq_nonneg _)
    have hbr : |-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ)| ≤
        2 * (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
      have ha1 := abs_add_le (-WeightedPan.low m Y) (muTypeI U V m * Real.log (m : ℝ))
      rw [abs_neg] at ha1
      have hL12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hL12 (sq_nonneg (tau m))
      linarith
    have hW_nn : 0 ≤ W m := sq_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg hW_nn]
    calc |F_L (X - m)| * W m * |-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ)|
        ≤ (2 * Real.log (X : ℝ) * (tau (X - m)) ^ 5) * (tau m) ^ 2 *
            (2 * (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul hFL_5 (hW_t m) hW_nn
            (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg _) 5))) hbr
            (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg _) 5)) (sq_nonneg _))
      _ = 4 * (Real.log (X : ℝ)) ^ 3 * (tau (X - m)) ^ 5 * (tau m) ^ 4 := by ring
  exact (abs_add_le _ _).trans ((add_le_add hsh_sq_bd hhiZ0_sq_bd).trans_eq (by ring))

theorem leftTypeIMain_abs_le_tau4 {X T_L U_L V_L Y_L n : ℕ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hn1 : 1 ≤ n) (hnX : n ≤ X)
    (ρ_L : ℕ → ℝ) (hρL_bd : ∀ u ∈ Icc 1 T_L, |ρ_L u| ≤ 1) :
    |leftTypeIMain U_L V_L Y_L (boundedSqPresieve T_L ρ_L) n| ≤
      2 * Real.log (X : ℝ) * (tau n) ^ 4 := by
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hWL_t : boundedSqPresieve T_L ρ_L n ≤ (tau n) ^ 2 := by
    unfold boundedSqPresieve
    have hb : |∑ u ∈ n.divisors.filter (fun u => u ≤ T_L), ρ_L u| ≤ tau n := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
        hρL_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
      rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hlowL_bd : |WeightedPan.low n Y_L| ≤ (tau n) ^ 2 * Real.log (X : ℝ) := by
    unfold WeightedPan.low
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have heq : (∑ d ∈ Icc 2 Y_L, |if d ∣ n then weight d else 0|) =
        ∑ d ∈ (Icc 2 Y_L).filter (fun d => d ∣ n), |weight d| := by
      rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
    rw [heq]
    refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ)) fun d hd =>
      BadModulus.weight_bound (by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega)
        ((Nat.le_of_dvd hn1 (mem_filter.mp hd).2).trans hnX)).trans ?_
    rw [nsmul_eq_mul]
    have h1 : (((Icc 2 Y_L).filter (fun d => d ∣ n)).card : ℝ) ≤ tau n := by
      rw [tau]; refine Nat.cast_le.mpr (card_le_card fun d hd =>
        Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩)
    have htau1 : (1 : ℝ) ≤ tau n := by
      unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    exact mul_le_mul_of_nonneg_right (h1.trans (by nlinarith)) hlog_pos.le
  have hmuIL_bd : |muTypeI U_L V_L n| ≤ (tau n) ^ 2 := by
    unfold muTypeI; rw [abs_neg]; refine (abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ d ∈ n.divisors.filter (fun d => d ≤ U_L * V_L), |gammaUV U_L V_L d|)
        ≤ ∑ _d ∈ n.divisors, tau n := by
          refine (sum_le_sum fun d hd => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => tau_nonneg n))
          have hd_div := (mem_filter.mp hd).1
          refine (gammaUV_abs_le_tau U_L V_L d).trans ?_
          unfold tau; refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
          rw [Nat.mem_divisors] at hx hd_div ⊢
          exact ⟨dvd_trans hx.1 hd_div.1, hd_div.2⟩
      _ = (tau n) ^ 2 := by rw [sum_const, nsmul_eq_mul, tau]; ring
  unfold leftTypeIMain
  have hWL_nn : 0 ≤ boundedSqPresieve T_L ρ_L n := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hWL_nn]
  have hlogn : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hI : |muTypeI U_L V_L n * Real.log (n : ℝ)| ≤ (tau n) ^ 2 * Real.log (X : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlogn_nn]
    exact mul_le_mul hmuIL_bd hlogn hlogn_nn (sq_nonneg _)
  have hsub := (abs_sub (WeightedPan.low n Y_L) (muTypeI U_L V_L n * Real.log (n : ℝ))).trans
    (add_le_add hlowL_bd hI)
  calc boundedSqPresieve T_L ρ_L n * |WeightedPan.low n Y_L - muTypeI U_L V_L n * Real.log (n : ℝ)|
      ≤ (tau n) ^ 2 * (2 * (tau n) ^ 2 * Real.log (X : ℝ)) :=
        mul_le_mul hWL_t (hsub.trans_eq (by ring)) (abs_nonneg _) (sq_nonneg _)
    _ = 2 * Real.log (X : ℝ) * (tau n) ^ 4 := by ring

/-- Clause 1 (`E_I`) of `BilateralLeftPeelPremise`: `leftTypeIMain` vanishes against `W * K_UVY` on `S_mid`. -/
theorem bilateral_left_typeI_peel_unconditional
    {η₁ δ_L α_UL δ α_U A : ℝ}
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 8)
    (hδL0 : 0 < δ_L) (hδL1 : δ_L < 1 / 4 - η₁ / 2)
    (hαUL0 : 0 < α_UL) (hαUL1 : α_UL < 1 / 2 - η₁ - 2 * δ_L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K_I : ℝ, 0 < K_I ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ρ_L ρ : ℕ → ℝ),
        ρ_L 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ_L u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ_L), |ρ_L u| ≤ 1) →
        ρ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ), |ρ u| ≤ 1) →
        let S_mid := (Icc 1 (X - 2)).filter
          (fun n => leftYCut X η₁ δ_L < n ∧ Nat.Coprime n X ∧
            Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
        |∑ n ∈ S_mid,
          leftTypeIMain (asymCutU X α_UL) (leftVCut X η₁ δ_L α_UL) (leftYCut X η₁ δ_L)
            (boundedSqPresieve (presieveCut X δ_L) ρ_L) n *
          boundedSqPresieve (presieveCut X δ) ρ (X - n) *
          K_UVY (asymCutU X α_U) (asymCutVSq X δ α_U A) (asymYDeltaSq X δ A) (X - n)| ≤
          K_I * scale X A := by
  have _ := hδL0; have _ := hδL1
  let η_Q : ℝ := 3 * η₁ / 4
  have hηQ0 : 0 < η_Q := by dsimp [η_Q]; positivity
  have hηQ1 : η_Q < 1 / 2 := by dsimp [η_Q]; linarith
  let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  let η₀ : ℝ := min η_Q η_R
  have hη₀ : 0 < η₀ := lt_min hηQ0 (by dsimp [η_R]; linarith)
  obtain ⟨K_agg, hK_agg, hagg⟩ := aggregate_sieved_K_UVY_progressions
    hδ0 hδ1 hα0 hα1 hηQ0 hηQ1 ha
  obtain ⟨C_tau, hC_tau, N_tau, htau10⟩ := tau_pow_10_corr_sum_le
  refine ⟨2 * K_agg + 14 * Real.sqrt C_tau + 1, by positivity, ?_⟩
  have hUL_ge2 := ((tendsto_rpow_atTop hαUL0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hV_ge2 : ∀ᶠ X : ℕ in atTop, 1 ≤ asymCutVSq X δ α_U A := by
    filter_upwards [margin (4 * (A + 450) + 270) ((1 / 2 - δ - α_U) / 2) (by linarith),
      hU_ge2, absorb A] with X hm hU2 hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1X : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hU1 : 1 ≤ asymCutU X α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    unfold asymCutVSq asymCutV
    rw [max_eq_right hU1, Nat.le_div_iff_mul_le hU1, one_mul]
    have h2U : 2 * (asymCutU X α_U : ℝ) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [hxA.2.1]) _)]
      calc 2 * (asymCutU X α_U : ℝ) * (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270)
          ≤ 2 * (X : ℝ) ^ α_U * (root X ((1 / 2 - δ - α_U) / 2) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
              hm (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + (1 / 2 - δ - α_U) / 2) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ α_U * ((X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) / 2) =
                (X : ℝ) ^ α_U * (X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) by ring,
              ← Real.rpow_add hXp]
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270))
    have hU1r : (1 : ℝ) ≤ asymCutU X α_U := by exact_mod_cast hU1
    have hYr : (asymCutU X α_U : ℝ) ≤ (asymYDeltaSq X δ A : ℝ) := by
      unfold asymYDeltaSq asymYDelta yDeltaGen; linarith
    exact_mod_cast hYr
  have hZ_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hagg, hUL_ge2, hU_ge2, hV_ge2, hZ_ge4,
    margin (A + (N_tau : ℝ) + 5) (η₀ / 16) (by positivity),
    absorb A]
    with X hagg_X hUL2 hU2 hV1 hZ4 hhi_marg hxA
      ρ_L ρ _hρL1 _hρL_sf hρL_bd hρ1 hρ_sf hρ_bd
  dsimp only
  obtain ⟨h9, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hx1 : 1 ≤ X := by omega
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  let T_L := presieveCut X δ_L
  let Y_L := leftYCut X η₁ δ_L
  let U_L := asymCutU X α_UL
  let V_L := leftVCut X η₁ δ_L α_UL
  let T := presieveCut X δ
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  let Z₀ := ⌊root X (η₀ / 8)⌋₊
  let W_L := boundedSqPresieve T_L ρ_L
  let W := boundedSqPresieve T ρ
  have hUL1 : 1 ≤ U_L := Nat.le_floor (by dsimp at hUL2; norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hULVL_YL : U_L * V_L ≤ Y_L := by
    unfold V_L leftVCut; rw [max_eq_right hUL1]; exact Nat.mul_div_le Y_L U_L
  have hUV_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [max_eq_right hU1]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  have hYr_le : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))
  have hYLr_le : (Y_L : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L) := Nat.floor_le (by positivity)
  have hY_nsq : Y ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Y : ℝ) ≤ Real.sqrt X :=
      hYr_le.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hsq := mul_le_mul h1 h1 (Nat.cast_nonneg Y) (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq; exact_mod_cast hsq
  have hYL_nsq : Y_L ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Y_L : ℝ) ≤ Real.sqrt X :=
      hYLr_le.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hsq := mul_le_mul h1 h1 (Nat.cast_nonneg Y_L) (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq; exact_mod_cast hsq
  have hsq3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ X)
  have hmul_sq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
  have hY_YL_X : Y + Y_L + 2 ≤ X := by nlinarith
  let t_hi := X - Y_L - 1
  have hY_thi : Y ≤ t_hi := by dsimp only [t_hi]; omega
  have hthi_X1 : t_hi ≤ X - 1 := by dsimp only [t_hi]; omega
  have hYL_X : Y_L ≤ X := by omega
  have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root] at hZ4 ⊢; linarith)
  have hZX : Z₀ ≤ X := by
    have : (Z₀ : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (by unfold root; positivity)).trans
        ((show root X (η₀ / 8) ≤ (X : ℝ) ^ (1 : ℝ) by
            unfold root; exact Real.rpow_le_rpow_of_exponent_le h1X
              (by linarith [hηQ1, show η₀ ≤ η_Q from min_le_left _ _])).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hYZ_le : (Y : ℝ) ≤ (X : ℝ) / (Z₀ : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hZ1 : (0 : ℝ) < Z₀)]
    calc (Y : ℝ) * (Z₀ : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) * (X : ℝ) ^ (η₀ / 8) :=
          mul_le_mul hYr_le (Nat.floor_le (by unfold root; positivity))
            (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (1 / 2 - δ + η₀ / 8) := (Real.rpow_add hXp _ _).symm
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X
          (by linarith [hηQ1, show η₀ ≤ η_Q from min_le_left _ _])
      _ = (X : ℝ) := Real.rpow_one _
  have hZ0_sc : ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) ≤ scale X A := by
    have hZ_lo : root X (η₀ / 8) / 2 ≤ (Z₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (root X (η₀ / 8)); have hr4 : 4 ≤ root X (η₀ / 8) := hZ4; linarith
    have hsqZ : root X (η₀ / 16) / 2 ≤ Real.sqrt (Z₀ : ℝ) := by
      refine le_trans ?_ (Real.sqrt_le_sqrt hZ_lo)
      rw [Real.sqrt_div (by unfold root; positivity)]
      have hrt : Real.sqrt (root X (η₀ / 8)) = root X (η₀ / 16) := by
        unfold root; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; ring
      rw [hrt]
      exact div_le_div_of_nonneg_left (by unfold root; positivity) (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
    unfold scale
    have hr16_pos : 0 < root X (η₀ / 16) := by unfold root; positivity
    have hdiv_le : (X : ℝ) / Real.sqrt (Z₀ : ℝ) ≤ 2 * (X : ℝ) / root X (η₀ / 16) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hZ1)) hr16_pos]
      nlinarith [hsqZ, hXp]
    refine (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hlog_pos.le _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr16_pos (Real.rpow_pos_of_pos hlog_pos A)]
    have hp : (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) (N_tau + 3), ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
    calc 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A
        = 2 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A) := by
          generalize (Real.log (X : ℝ)) ^ (N_tau + 3) = L; ring
      _ ≤ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 2 * (X : ℝ) * (root X (η₀ / 16) / 2) := mul_le_mul_of_nonneg_left hhi_marg (by positivity)
      _ = (X : ℝ) * root X (η₀ / 16) := by ring
  have hQ_I_pow : ((Y_L * (T_L * T_L) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η_Q) := by
    push_cast
    have hTT_L : (T_L : ℝ) * (T_L : ℝ) ≤ (X : ℝ) ^ δ_L := by
      calc (T_L : ℝ) * (T_L : ℝ) ≤ (X : ℝ) ^ (δ_L / 2) * (X : ℝ) ^ (δ_L / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ_L := by rw [← Real.rpow_add hXp]; congr 1; ring
    calc (Y_L : ℝ) * ((T_L : ℝ) * (T_L : ℝ))
        ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L) * (X : ℝ) ^ δ_L :=
          mul_le_mul hYLr_le hTT_L (by positivity) (by positivity)
      _ = (X : ℝ) ^ (1 / 2 - η₁) := by rw [← Real.rpow_add hXp]; congr 1; ring
      _ ≤ (X : ℝ) ^ (1 / 2 - η_Q) := Real.rpow_le_rpow_of_exponent_le h1X (by dsimp [η_Q]; linarith)
  have hp1 := (right_factor_tau5_peel_bound h9 hl hU1 hV1 hU_le_Y hV_le_Y hY_YL_X hZ1 hZX hYZ_le
    hC_tau (htau10 hl) ρ hρ_bd (leftTypeIMain U_L V_L Y_L W_L) fun n hn => by
      obtain ⟨hn1, hnX1⟩ := mem_Icc.mp hn
      have h4 := leftTypeIMain_abs_le_tau4 (U_L := U_L) (V_L := V_L) (Y_L := Y_L)
        hl hn1 (hnX1.trans (Nat.sub_le X 1)) ρ_L hρL_bd
      have htn1 : (1 : ℝ) ≤ tau n := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hp45 : (tau n) ^ 4 ≤ (tau n) ^ 5 := by
        calc (tau n) ^ 4 = (tau n) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (tau n) ^ 4 * tau n := mul_le_mul_of_nonneg_left htn1 (pow_nonneg (tau_nonneg n) 4)
          _ = (tau n) ^ 5 := by ring
      nlinarith).trans
    (by
      calc 14 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)
          = 14 * Real.sqrt C_tau * (((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)) := by ring
        _ ≤ 14 * Real.sqrt C_tau * scale X A := mul_le_mul_of_nonneg_left hZ0_sc (by positivity))
  let M_long_L := (Ioc Y t_hi).filter (fun m => Nat.Coprime m X)
  have hsiev1 : |∑ m ∈ M_long_L,
      leftTypeIMain U_L V_L Y_L W_L (X - m) * K_right_sieved T U V Y Z₀ ρ m| ≤
      2 * K_agg * scale X A := by
    let Q₁ := Y_L * (T_L * T_L)
    obtain ⟨hagg_unw, hagg_log⟩ := hagg_X ρ Q₁ t_hi hρ1 hρ_sf hρ_bd hQ_I_pow hY_thi hthi_X1
    have hexp1 : (∑ m ∈ M_long_L,
        leftTypeIMain U_L V_L Y_L W_L (X - m) * K_right_sieved T U V Y Z₀ ρ m) =
        (∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
          ∑ d_L ∈ Icc 2 Y_L, weight d_L *
            ∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq (Nat.lcm d_L r_L) m X ∧ Nat.Coprime m X),
              K_right_sieved T U V Y Z₀ ρ m) +
        (∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
          ∑ d_L ∈ Icc 1 (U_L * V_L), gammaUV U_L V_L d_L *
            ∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq (Nat.lcm d_L r_L) m X ∧ Nat.Coprime m X),
              Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m) := by
      have hpt : ∀ m ∈ M_long_L,
          leftTypeIMain U_L V_L Y_L W_L (X - m) * K_right_sieved T U V Y Z₀ ρ m =
          (∑ r_L ∈ Icc 1 (T_L * T_L), ∑ d_L ∈ Icc 2 Y_L,
            if Nat.ModEq (Nat.lcm d_L r_L) m X then
              selbergLambda T_L ρ_L r_L * (weight d_L * K_right_sieved T U V Y Z₀ ρ m)
            else 0) +
          (∑ r_L ∈ Icc 1 (T_L * T_L), ∑ d_L ∈ Icc 1 (U_L * V_L),
            if Nat.ModEq (Nat.lcm d_L r_L) m X then
              selbergLambda T_L ρ_L r_L *
                (gammaUV U_L V_L d_L * (Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m))
            else 0) := by
        intro m hm
        have hm_thi : m ≤ t_hi := (mem_Ioc.mp (mem_filter.mp hm).1).2
        have hn0 : 0 < X - m := by dsimp only [t_hi] at hm_thi; omega
        have hmX : m ≤ X := by dsimp only [t_hi] at hm_thi; omega
        unfold leftTypeIMain WeightedPan.low muTypeI
        dsimp [W_L]
        rw [presieve_divisor_expansion hn0 ρ_L]
        have hset_r : (X - m).divisors.filter (fun r_L => r_L ≤ T_L * T_L) =
            (Icc 1 (T_L * T_L)).filter (fun r_L => r_L ∣ X - m) := by
          ext r_L; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn0, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, hn0.ne'⟩, h.1.2⟩⟩
        have hset_d : (X - m).divisors.filter (fun d_L => d_L ≤ U_L * V_L) =
            (Icc 1 (U_L * V_L)).filter (fun d_L => d_L ∣ X - m) := by
          ext d_L; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn0, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, hn0.ne'⟩, h.1.2⟩⟩
        rw [hset_r, hset_d, sum_filter, sum_filter]
        have halg : (∑ r_L ∈ Icc 1 (T_L * T_L), if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0) *
            ((∑ d_L ∈ Icc 2 Y_L, if d_L ∣ X - m then weight d_L else 0) -
              -(∑ d_L ∈ Icc 1 (U_L * V_L), if d_L ∣ X - m then gammaUV U_L V_L d_L else 0) *
                Real.log ((X - m : ℕ) : ℝ)) * K_right_sieved T U V Y Z₀ ρ m =
            (∑ r_L ∈ Icc 1 (T_L * T_L), (if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0) *
              ∑ d_L ∈ Icc 2 Y_L, (if d_L ∣ X - m then weight d_L else 0) *
                K_right_sieved T U V Y Z₀ ρ m) +
            (∑ r_L ∈ Icc 1 (T_L * T_L), (if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0) *
              ∑ d_L ∈ Icc 1 (U_L * V_L), (if d_L ∣ X - m then gammaUV U_L V_L d_L else 0) *
                (Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m)) := by
          rw [neg_mul, sub_neg_eq_add, mul_add, add_mul]
          congr 1
          · rw [sum_mul, sum_mul]
            refine sum_congr rfl fun r_L _ => ?_
            rw [mul_assoc, sum_mul]
          · rw [sum_mul, sum_mul]
            refine sum_congr rfl fun r_L _ => ?_
            rw [mul_assoc]
            congr 1
            rw [sum_mul, sum_mul]
            exact sum_congr rfl fun _ _ => by ring
        rw [halg]
        congr 1
        · refine sum_congr rfl fun r_L _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun d_L _ => ?_
          simp only [Nat.modEq_iff_dvd' hmX, Nat.lcm_dvd_iff]
          by_cases hr : r_L ∣ X - m <;> by_cases hd : d_L ∣ X - m <;> (simp [hr, hd]; try ring)
        · refine sum_congr rfl fun r_L _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun d_L _ => ?_
          simp only [Nat.modEq_iff_dvd' hmX, Nat.lcm_dvd_iff]
          by_cases hr : r_L ∣ X - m <;> by_cases hd : d_L ∣ X - m <;> (simp [hr, hd]; try ring)
      rw [sum_congr rfl hpt, sum_add_distrib]
      congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun r_L _ => ?_
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun d_L _ => ?_
        simp only [M_long_L, mul_sum, sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases h1 : Nat.ModEq (Nat.lcm d_L r_L) m X <;> by_cases h2 : Nat.Coprime m X <;>
          simp [h1, h2]
      · rw [sum_comm]
        refine sum_congr rfl fun r_L _ => ?_
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun d_L _ => ?_
        simp only [M_long_L, mul_sum, sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases h1 : Nat.ModEq (Nat.lcm d_L r_L) m X <;> by_cases h2 : Nat.Coprime m X <;>
          simp [h1, h2]
    rw [hexp1]
    have hb1 : |∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
        ∑ d_L ∈ Icc 2 Y_L, weight d_L *
          ∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq (Nat.lcm d_L r_L) m X ∧ Nat.Coprime m X),
            K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A := by
      let g₁ (q : ℕ) : ℝ := Real.log (X : ℝ) *
        |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
          K_right_sieved T U V Y Z₀ ρ m|
      have hg₁_nn : ∀ q ∈ Icc 1 (1 * Y_L * (T_L * T_L)), 0 ≤ g₁ q := fun _ _ => by dsimp [g₁]; positivity
      have hstep := quad_lcm_sum_le (T := T_L) (U := 1) (V := Y_L) g₁ hg₁_nn
      rw [one_mul] at hstep
      refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hagg_unw
      refine ((sum_le_sum fun r_L _ => ?_).trans hstep).trans ?_
      · rw [abs_mul]
        have hlam_le : |selbergLambda T_L ρ_L r_L| ≤
            ∑ _p ∈ (Icc 1 T_L ×ˢ Icc 1 T_L).filter (fun p => Nat.lcm p.1 p.2 = r_L), (1 : ℝ) := by
          unfold selbergLambda
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
          obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
          rw [abs_mul]; exact mul_le_one₀ (hρL_bd p.1 h1) (abs_nonneg _) (hρL_bd p.2 h2)
        have hd_le : |∑ d_L ∈ Icc 2 Y_L, weight d_L *
            ∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq (Nat.lcm d_L r_L) m X ∧ Nat.Coprime m X),
              K_right_sieved T U V Y Z₀ ρ m| ≤
            ∑ d_L ∈ Icc 1 Y_L, tau d_L * g₁ (Nat.lcm d_L r_L) := by
          refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d_L hd_L => ?_)).trans
            (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
              (fun d_L _ _ => mul_nonneg (tau_nonneg d_L) (by dsimp [g₁]; positivity)))
          obtain ⟨hd2, hdYL⟩ := mem_Icc.mp hd_L
          have htau1 : (1 : ℝ) ≤ tau d_L := by
            unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          rw [abs_mul]
          refine (mul_le_mul
            ((BadModulus.weight_bound (by omega) (hdYL.trans hYL_X)).trans
              (le_mul_of_one_le_left hlog_pos.le htau1))
            le_rfl (abs_nonneg _) (mul_nonneg (tau_nonneg d_L) hlog_pos.le)).trans_eq ?_
          dsimp [g₁]; ring
        calc |selbergLambda T_L ρ_L r_L| * _
            ≤ (∑ _p ∈ _, (1 : ℝ)) * ∑ d_L ∈ Icc 1 Y_L, tau d_L * g₁ (Nat.lcm d_L r_L) :=
              mul_le_mul hlam_le hd_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
          _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
      · refine sum_le_sum fun q hq => ?_
        have hq1 := (mem_Icc.mp hq).1
        have htau1 : (1 : ℝ) ≤ tau q := by
          unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have hp45 : (tau q) ^ 4 ≤ (tau q) ^ 5 := by
          calc (tau q) ^ 4 = (tau q) ^ 4 * 1 := (mul_one _).symm
            _ ≤ (tau q) ^ 4 * tau q := mul_le_mul_of_nonneg_left htau1 (pow_nonneg (tau_nonneg q) 4)
            _ = (tau q) ^ 5 := by ring
        dsimp [g₁]
        calc (tau q) ^ 4 * (Real.log (X : ℝ) * _)
            ≤ (tau q) ^ 5 * (Real.log (X : ℝ) * _) :=
              mul_le_mul_of_nonneg_right hp45 (by positivity)
          _ = _ := by ring
    have hb2 : |∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
        ∑ d_L ∈ Icc 1 (U_L * V_L), gammaUV U_L V_L d_L *
          ∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq (Nat.lcm d_L r_L) m X ∧ Nat.Coprime m X),
            Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A := by
      let g₂ (q : ℕ) : ℝ :=
        |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
          Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m|
      have hg₂_nn : ∀ q ∈ Icc 1 (U_L * V_L * (T_L * T_L)), 0 ≤ g₂ q := fun _ _ => abs_nonneg _
      have hstep := quad_lcm_sum_le (T := T_L) (U := U_L) (V := V_L) g₂ hg₂_nn
      refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hagg_log
      refine ((sum_le_sum fun r_L _ => ?_).trans hstep).trans ?_
      · rw [abs_mul]
        have hlam_le : |selbergLambda T_L ρ_L r_L| ≤
            ∑ _p ∈ (Icc 1 T_L ×ˢ Icc 1 T_L).filter (fun p => Nat.lcm p.1 p.2 = r_L), (1 : ℝ) := by
          unfold selbergLambda
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
          obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
          rw [abs_mul]; exact mul_le_one₀ (hρL_bd p.1 h1) (abs_nonneg _) (hρL_bd p.2 h2)
        have hd_le : |∑ d_L ∈ Icc 1 (U_L * V_L), gammaUV U_L V_L d_L *
            ∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq (Nat.lcm d_L r_L) m X ∧ Nat.Coprime m X),
              Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤
            ∑ d_L ∈ Icc 1 (U_L * V_L), tau d_L * g₂ (Nat.lcm d_L r_L) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d_L _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (gammaUV_abs_le_tau U_L V_L d_L) le_rfl (abs_nonneg _) (tau_nonneg d_L)
        calc |selbergLambda T_L ρ_L r_L| * _
            ≤ (∑ _p ∈ _, (1 : ℝ)) * ∑ d_L ∈ Icc 1 (U_L * V_L), tau d_L * g₂ (Nat.lcm d_L r_L) :=
              mul_le_mul hlam_le hd_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
          _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
      · refine (sum_le_sum fun q hq => ?_).trans
          (sum_le_sum_of_subset_of_nonneg
            (Icc_subset_Icc le_rfl (Nat.mul_le_mul_right (T_L * T_L) hULVL_YL))
            (fun q _ _ => mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg q) 5) hlog_pos.le) (abs_nonneg _)))
        have hq1 := (mem_Icc.mp hq).1
        have htau1 : (1 : ℝ) ≤ tau q := by
          unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have hp45 : (tau q) ^ 4 ≤ (tau q) ^ 5 * Real.log (X : ℝ) := by
          have h1 : (tau q) ^ 4 ≤ (tau q) ^ 5 := by
            calc (tau q) ^ 4 = (tau q) ^ 4 * 1 := (mul_one _).symm
              _ ≤ (tau q) ^ 4 * tau q := mul_le_mul_of_nonneg_left htau1 (pow_nonneg (tau_nonneg q) 4)
              _ = (tau q) ^ 5 := by ring
          exact h1.trans (le_mul_of_one_le_right (pow_nonneg (tau_nonneg q) 5) hl)
        exact mul_le_mul_of_nonneg_right hp45 (abs_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  let S_mid := (Icc 1 (X - 2)).filter
    (fun n => Y_L < n ∧ Nat.Coprime n X ∧
      Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  have htri := abs_sub_le
    (∑ n ∈ S_mid, leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n))
    (∑ m ∈ M_long_L, leftTypeIMain U_L V_L Y_L W_L (X - m) * K_right_sieved T U V Y Z₀ ρ m) 0
  rw [sub_zero, sub_zero] at htri
  calc |∑ n ∈ S_mid, leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)|
      ≤ 14 * Real.sqrt C_tau * scale X A + 2 * K_agg * scale X A :=
        htri.trans (add_le_add hp1 hsiev1)
    _ = (2 * K_agg + 14 * Real.sqrt C_tau) * scale X A := by ring
    _ ≤ (2 * K_agg + 14 * Real.sqrt C_tau + 1) * scale X A :=
        mul_le_mul_of_nonneg_right (by linarith) hsc_nn

/-- Clause 2 (`E_sq`) of `BilateralLeftPeelPremise`: non-squarefree `n ∈ S_mid` vanish against `W * K_UVY`. -/
theorem bilateral_left_nonsqfree_peel_unconditional
    {η₁ δ_L α_UL δ α_U A : ℝ}
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 8)
    (hδL0 : 0 < δ_L) (hδL1 : δ_L < 1 / 4 - η₁ / 2)
    (hαUL0 : 0 < α_UL) (hαUL1 : α_UL < 1 / 2 - η₁ - 2 * δ_L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K_sq : ℝ, 0 < K_sq ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ρ_L ρ : ℕ → ℝ),
        ρ_L 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ_L u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ_L), |ρ_L u| ≤ 1) →
        ρ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ), |ρ u| ≤ 1) →
        let S_mid := (Icc 1 (X - 2)).filter
          (fun n => leftYCut X η₁ δ_L < n ∧ Nat.Coprime n X ∧
            Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
        |∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
          boundedSqPresieve (presieveCut X δ_L) ρ_L n *
            K_UVY (asymCutU X α_UL) (leftVCut X η₁ δ_L α_UL) (leftYCut X η₁ δ_L) n *
            boundedSqPresieve (presieveCut X δ) ρ (X - n) *
            K_UVY (asymCutU X α_U) (asymCutVSq X δ α_U A) (asymYDeltaSq X δ A) (X - n)| ≤
          K_sq * scale X A := by
  let η_Q : ℝ := 3 * η₁ / 4
  have hηQ0 : 0 < η_Q := by dsimp [η_Q]; positivity
  have hηQ1 : η_Q < 1 / 2 := by dsimp [η_Q]; linarith
  let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  let η₀ : ℝ := min η_Q η_R
  have hη₀ : 0 < η₀ := lt_min hηQ0 (by dsimp [η_R]; linarith)
  obtain ⟨K_agg, hK_agg, hagg⟩ := aggregate_sieved_K_UVY_progressions
    hδ0 hδ1 hα0 hα1 hηQ0 hηQ1 ha
  obtain ⟨C_tau, hC_tau, N_tau, htau10⟩ := tau_pow_10_corr_sum_le
  refine ⟨2 * K_agg + 24 * Real.sqrt C_tau + 40 * (2 : ℝ) ^ 128 + 1, by positivity, ?_⟩
  have hTL_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ_L / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hUL_ge2 := ((tendsto_rpow_atTop hαUL0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hVL_ge1 : ∀ᶠ X : ℕ in atTop, 1 ≤ leftVCut X η₁ δ_L α_UL := by
    have hexp : 0 < 1 / 2 - η₁ - δ_L - α_UL := by linarith
    filter_upwards [((tendsto_rpow_atTop hexp).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)),
      hUL_ge2, eventually_ge_atTop 2] with X hr2 hUL2 hx2
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hUL1 : 1 ≤ asymCutU X α_UL := Nat.le_floor (by dsimp at hUL2; norm_num; linarith)
    unfold leftVCut leftYCut
    rw [max_eq_right hUL1, Nat.le_div_iff_mul_le hUL1, one_mul]
    have h2U : 2 * (asymCutU X α_UL : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L) := by
      calc 2 * (asymCutU X α_UL : ℝ)
          ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L - α_UL) * (X : ℝ) ^ α_UL :=
            mul_le_mul hr2 (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - η₁ - δ_L) := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - η₁ - δ_L))
    have hUL1r : (1 : ℝ) ≤ asymCutU X α_UL := by exact_mod_cast hUL1
    exact_mod_cast (show (asymCutU X α_UL : ℝ) ≤ (⌊(X : ℝ) ^ (1 / 2 - η₁ - δ_L)⌋₊ : ℝ) by linarith)
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hV_ge2 : ∀ᶠ X : ℕ in atTop, 1 ≤ asymCutVSq X δ α_U A := by
    filter_upwards [margin (4 * (A + 450) + 270) ((1 / 2 - δ - α_U) / 2) (by linarith),
      hU_ge2, absorb A] with X hm hU2 hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1X : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hU1 : 1 ≤ asymCutU X α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    unfold asymCutVSq asymCutV
    rw [max_eq_right hU1, Nat.le_div_iff_mul_le hU1, one_mul]
    have h2U : 2 * (asymCutU X α_U : ℝ) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [hxA.2.1]) _)]
      calc 2 * (asymCutU X α_U : ℝ) * (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270)
          ≤ 2 * (X : ℝ) ^ α_U * (root X ((1 / 2 - δ - α_U) / 2) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
              hm (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + (1 / 2 - δ - α_U) / 2) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ α_U * ((X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) / 2) =
                (X : ℝ) ^ α_U * (X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) by ring,
              ← Real.rpow_add hXp]
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270))
    have hU1r : (1 : ℝ) ≤ asymCutU X α_U := by exact_mod_cast hU1
    have hYr : (asymCutU X α_U : ℝ) ≤ (asymYDeltaSq X δ A : ℝ) := by
      unfold asymYDeltaSq asymYDelta yDeltaGen; linarith
    exact_mod_cast hYr
  have hZ_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hZL_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₁ / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hagg, hTL_ge2, hUL_ge2, hVL_ge1, hU_ge2, hV_ge2, hZ_ge4, hZL_ge4,
    margin (A + (N_tau : ℝ) + 5) (η₀ / 16) (by positivity),
    margin (A + (N_tau : ℝ) + 5) (η₁ / 16) (by positivity),
    margin (A + 135) (1 / 4 : ℝ) (by norm_num),
    absorb A]
    with X hagg_X hTL2 hUL2 hVL1 hU2 hV1 hZ4 hZL4 hhi_marg hhiL_marg hpp_marg hxA
      ρ_L ρ hρL1 hρL_sf hρL_bd hρ1 hρ_sf hρ_bd
  dsimp only
  obtain ⟨h9, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hx1 : 1 ≤ X := by omega
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  let T_L := presieveCut X δ_L
  let Y_L := leftYCut X η₁ δ_L
  let U_L := asymCutU X α_UL
  let V_L := leftVCut X η₁ δ_L α_UL
  let T := presieveCut X δ
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  let Z₀ := ⌊root X (η₀ / 8)⌋₊
  let Z_L := ⌊root X (η₁ / 8)⌋₊
  let W_L := boundedSqPresieve T_L ρ_L
  let W := boundedSqPresieve T ρ
  have hTL1 : 1 ≤ T_L := Nat.le_floor (by dsimp at hTL2; norm_num; linarith)
  have hUL1 : 1 ≤ U_L := Nat.le_floor (by dsimp at hUL2; norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hULVL_YL : U_L * V_L ≤ Y_L := by
    unfold V_L leftVCut; rw [max_eq_right hUL1]; exact Nat.mul_div_le Y_L U_L
  have hUL_YL : U_L ≤ Y_L := (Nat.le_mul_of_pos_right U_L hVL1).trans hULVL_YL
  have hVL_YL : V_L ≤ Y_L := (Nat.le_mul_of_pos_left V_L hUL1).trans hULVL_YL
  have hUV_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [max_eq_right hU1]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  have hYr_le : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))
  have hYLr_le : (Y_L : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L) := Nat.floor_le (by positivity)
  have hY_nsq : Y ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Y : ℝ) ≤ Real.sqrt X :=
      hYr_le.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hsq := mul_le_mul h1 h1 (Nat.cast_nonneg Y) (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq; exact_mod_cast hsq
  have hYL_nsq : Y_L ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Y_L : ℝ) ≤ Real.sqrt X :=
      hYLr_le.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hsq := mul_le_mul h1 h1 (Nat.cast_nonneg Y_L) (Real.sqrt_nonneg X)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq; exact_mod_cast hsq
  have hsq3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ X)
  have hmul_sq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
  have hY_YL_X : Y + Y_L + 2 ≤ X := by nlinarith
  let t_hi := X - Y_L - 1
  have hY_thi : Y ≤ t_hi := by dsimp only [t_hi]; omega
  have hthi_X1 : t_hi ≤ X - 1 := by dsimp only [t_hi]; omega
  have hYL_X : Y_L ≤ X := by omega
  have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root] at hZ4 ⊢; linarith)
  have hZL2 : 2 ≤ Z_L := Nat.le_floor (by dsimp [root] at hZL4 ⊢; linarith)
  have hZL1 : 1 ≤ Z_L := by omega
  have hZX : Z₀ ≤ X := by
    have : (Z₀ : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (by unfold root; positivity)).trans
        ((show root X (η₀ / 8) ≤ (X : ℝ) ^ (1 : ℝ) by
            unfold root; exact Real.rpow_le_rpow_of_exponent_le h1X
              (by linarith [hηQ1, show η₀ ≤ η_Q from min_le_left _ _])).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hZLX : Z_L ≤ X := by
    have : (Z_L : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (by unfold root; positivity)).trans
        ((show root X (η₁ / 8) ≤ (X : ℝ) ^ (1 : ℝ) by
            unfold root; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hW_t : ∀ m : ℕ, W m ≤ (tau m) ^ 2 := by
    intro m; unfold W boundedSqPresieve
    have hb : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ u| ≤ tau m := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
        hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
      rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hYZ_le : (Y : ℝ) ≤ (X : ℝ) / (Z₀ : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hZ1 : (0 : ℝ) < Z₀)]
    calc (Y : ℝ) * (Z₀ : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) * (X : ℝ) ^ (η₀ / 8) :=
          mul_le_mul hYr_le (Nat.floor_le (by unfold root; positivity))
            (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ (1 / 2 - δ + η₀ / 8) := (Real.rpow_add hXp _ _).symm
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X
          (by linarith [hηQ1, show η₀ ≤ η_Q from min_le_left _ _])
      _ = (X : ℝ) := Real.rpow_one _
  have hZ0_sc : ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) ≤ scale X A := by
    have hZ_lo : root X (η₀ / 8) / 2 ≤ (Z₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (root X (η₀ / 8)); have hr4 : 4 ≤ root X (η₀ / 8) := hZ4; linarith
    have hsqZ : root X (η₀ / 16) / 2 ≤ Real.sqrt (Z₀ : ℝ) := by
      refine le_trans ?_ (Real.sqrt_le_sqrt hZ_lo)
      rw [Real.sqrt_div (by unfold root; positivity)]
      have hrt : Real.sqrt (root X (η₀ / 8)) = root X (η₀ / 16) := by
        unfold root; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; ring
      rw [hrt]
      exact div_le_div_of_nonneg_left (by unfold root; positivity) (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
    unfold scale
    have hr16_pos : 0 < root X (η₀ / 16) := by unfold root; positivity
    have hdiv_le : (X : ℝ) / Real.sqrt (Z₀ : ℝ) ≤ 2 * (X : ℝ) / root X (η₀ / 16) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hZ1)) hr16_pos]
      nlinarith [hsqZ, hXp]
    refine (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hlog_pos.le _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr16_pos (Real.rpow_pos_of_pos hlog_pos A)]
    have hp : (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) (N_tau + 3), ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
    calc 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A
        = 2 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A) := by
          generalize (Real.log (X : ℝ)) ^ (N_tau + 3) = L; ring
      _ ≤ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 2 * (X : ℝ) * (root X (η₀ / 16) / 2) := mul_le_mul_of_nonneg_left hhi_marg (by positivity)
      _ = (X : ℝ) * root X (η₀ / 16) := by ring
  have hZL_sc : ((X : ℝ) / Real.sqrt (Z_L : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3) ≤ scale X A := by
    have hZ_lo : root X (η₁ / 8) / 2 ≤ (Z_L : ℝ) := by
      have hfl := Nat.lt_floor_add_one (root X (η₁ / 8)); have hr4 : 4 ≤ root X (η₁ / 8) := hZL4; linarith
    have hsqZ : root X (η₁ / 16) / 2 ≤ Real.sqrt (Z_L : ℝ) := by
      refine le_trans ?_ (Real.sqrt_le_sqrt hZ_lo)
      rw [Real.sqrt_div (by unfold root; positivity)]
      have hrt : Real.sqrt (root X (η₁ / 8)) = root X (η₁ / 16) := by
        unfold root; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; ring
      rw [hrt]
      exact div_le_div_of_nonneg_left (by unfold root; positivity) (Real.sqrt_pos.mpr zero_lt_two)
        (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
    unfold scale
    have hr16_pos : 0 < root X (η₁ / 16) := by unfold root; positivity
    have hdiv_le : (X : ℝ) / Real.sqrt (Z_L : ℝ) ≤ 2 * (X : ℝ) / root X (η₁ / 16) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hZL1)) hr16_pos]
      nlinarith [hsqZ, hXp]
    refine (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hlog_pos.le _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hr16_pos (Real.rpow_pos_of_pos hlog_pos A)]
    have hp : (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) (N_tau + 3), ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
    calc 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A
        = 2 * (X : ℝ) * ((Real.log (X : ℝ)) ^ (N_tau + 3) * (Real.log (X : ℝ)) ^ A) := by
          generalize (Real.log (X : ℝ)) ^ (N_tau + 3) = L; ring
      _ ≤ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (A + (N_tau : ℝ) + 5) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 2 * (X : ℝ) * (root X (η₁ / 16) / 2) := mul_le_mul_of_nonneg_left hhiL_marg (by positivity)
      _ = (X : ℝ) * root X (η₁ / 16) := by ring
  have hQ_sq_pow : ((Y_L * (T_L * T_L) * (Z_L ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η_Q) := by
    push_cast
    have hTT_L : (T_L : ℝ) * (T_L : ℝ) ≤ (X : ℝ) ^ δ_L := by
      calc (T_L : ℝ) * (T_L : ℝ) ≤ (X : ℝ) ^ (δ_L / 2) * (X : ℝ) ^ (δ_L / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ_L := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hZL2_r : (Z_L : ℝ) ^ 2 ≤ (X : ℝ) ^ (η₁ / 4) := by
      calc (Z_L : ℝ) ^ 2 ≤ ((X : ℝ) ^ (η₁ / 8)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by unfold root; positivity)) 2
        _ = (X : ℝ) ^ (η₁ / 4) := by rw [← Real.rpow_two, ← Real.rpow_mul hXp.le]; congr 1; ring
    calc (Y_L : ℝ) * ((T_L : ℝ) * (T_L : ℝ)) * (Z_L : ℝ) ^ 2
        ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L) * (X : ℝ) ^ δ_L * (X : ℝ) ^ (η₁ / 4) :=
          mul_le_mul (mul_le_mul hYLr_le hTT_L (by positivity) (by positivity))
            hZL2_r (by positivity) (by positivity)
      _ = (X : ℝ) ^ (1 / 2 - η_Q) := by
          dsimp [η_Q]; rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
  let S_mid := (Icc 1 (X - 2)).filter
    (fun n => Y_L < n ∧ Nat.Coprime n X ∧
      Nat.Coprime (X - n) X ∧ Squarefree (X - n) ∧ 2 ≤ (X - n).primeFactors.card)
  let M_long_L := (Ioc Y t_hi).filter (fun m => Nat.Coprime m X)
  have hsq_split :
      (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
        W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) =
      (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
        W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) +
      (∑ n ∈ S_mid,
        ((if Squarefree n then (1 : ℝ) else 0) -
          ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
          leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) +
      (∑ n ∈ S_mid,
        (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
          leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) := by
    have h1 : (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
        W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n)) =
        (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
          W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) -
        (∑ n ∈ S_mid, (1 - if Squarefree n then (1 : ℝ) else 0) *
          leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) := by
      rw [sum_filter (p := fun n => ¬ Squarefree n),
        sum_filter (p := fun n => ¬ Squarefree n), ← sum_sub_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hYLn : Y_L < n := (mem_filter.mp hn).2.1
      have hsp := left_presieved_pointwise_split hUL_YL hVL_YL hYLn W_L
      by_cases hsf : Squarefree n
      · simp [hsf]
      · simp [hsf]; linarith [congrArg (fun z => z * W (X - n) * K_UVY U V Y (X - n)) hsp]
    rw [h1]
    have hI_Z : Icc 1 Z_L = insert 1 (Icc 2 Z_L) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    have h2 : ∀ n ∈ S_mid,
        (1 - if Squarefree n then (1 : ℝ) else 0) =
        -((if Squarefree n then (1 : ℝ) else 0) -
          ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) -
        (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) := by
      intro n _
      rw [hI_Z, sum_insert (by simp), one_pow, if_pos (one_dvd n), moebius_apply_one, Int.cast_one]
      ring
    have hsum2 : (∑ n ∈ S_mid, (1 - if Squarefree n then (1 : ℝ) else 0) *
        leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) =
        -(∑ n ∈ S_mid,
          ((if Squarefree n then (1 : ℝ) else 0) -
            ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
            leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) -
        (∑ n ∈ S_mid,
          (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
            leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) := by
      rw [← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun n hn => by rw [h2 n hn]; ring
    rw [hsum2]; ring
  rw [hsq_split]
  -- Piece 2a: Proper prime power sum `≤ 40 * 2^128 * scale X A`
  have hpp_bd : |∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
      W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)| ≤
      40 * (2 : ℝ) ^ 128 * scale X A := by
    let S_pp := (S_mid.filter (fun n => ¬ Squarefree n)).filter IsPrimePow
    have hsupp_pp : (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
        W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) =
        ∑ n ∈ S_pp, W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n) := by
      symm; apply sum_subset (filter_subset _ _)
      intro n _ hnot; rw [mem_filter] at hnot
      have hnpp : ¬ IsPrimePow n := fun hp => hnot ⟨by assumption, hp⟩
      rw [vonMangoldt_eq_zero_iff.mpr hnpp]; ring
    rw [hsupp_pp]
    have hpt_pp : ∀ n ∈ S_pp,
        |W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)| ≤
          20 * (Real.log (X : ℝ)) ^ 2 * (tau (X - n)) ^ 4 := by
      intro n hn
      obtain ⟨hsm_ns, hpp⟩ := mem_filter.mp hn
      obtain ⟨hsm, _⟩ := mem_filter.mp hsm_ns
      obtain ⟨hI, _⟩ := mem_filter.mp hsm
      obtain ⟨hn1, hnX2⟩ := mem_Icc.mp hI
      have hWL4 : W_L n ≤ 4 :=
        (PresievedFormula.bounded hTL1 ρ_L hρL1 hρL_sf
          (fun p hp hpT => hρL_bd p (mem_Icc.mpr ⟨hp.pos, hpT⟩)) n hpp).2
      have hL1 : vonMangoldt n ≤ Real.log (X : ℝ) :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
      have hWL_nn : 0 ≤ W_L n := sq_nonneg _
      have hW_nn : 0 ≤ W (X - n) := sq_nonneg _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hWL_nn,
        abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg hW_nn]
      calc W_L n * vonMangoldt n * W (X - n) * |K_UVY U V Y (X - n)|
          ≤ 4 * Real.log (X : ℝ) * (tau (X - n)) ^ 2 * (5 * (tau (X - n)) ^ 2 * Real.log (X : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hWL4 hL1 vonMangoldt_nonneg zero_le_four)
                (hW_t _) hW_nn (by positivity))
              (K_UVY_abs_le_tau_sq hl (by omega) (Nat.sub_le X n)) (abs_nonneg _) (by positivity)
        _ = 20 * (Real.log (X : ℝ)) ^ 2 * (tau (X - n)) ^ 4 := by ring
    have hcard_pp : (S_pp.card : ℝ) ≤ 2 * (Nat.sqrt X : ℝ) := by
      let D_sq := Icc 1 (Nat.sqrt X)
      let P_prop := D_sq.image (fun y => y ^ 2) ∪ D_sq.image (fun y => y ^ 2 * y.minFac)
      have hsub_P : S_pp ⊆ P_prop := by
        intro n hn
        obtain ⟨hsm_ns, hpp⟩ := mem_filter.mp hn
        obtain ⟨hsm, hnsf⟩ := mem_filter.mp hsm_ns
        obtain ⟨hn1, hnX2⟩ := mem_Icc.mp (mem_filter.mp hsm).1
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
        have hk2 : 2 ≤ k := by
          by_contra hlt; have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hnsf; exact hnsf hp.squarefree
        let j := k / 2
        have hj0 : j ≠ 0 := by dsimp [j]; omega
        have hpj : p ^ j ∈ D_sq := by
          rw [mem_Icc, Nat.le_sqrt', ← pow_mul]
          exact ⟨pow_pos hp.pos j,
            (Nat.pow_le_pow_right hp.pos (by dsimp [j]; omega : j * 2 ≤ k)).trans (by omega)⟩
        by_cases hev : k = j * 2
        · exact mem_union_left _ (mem_image.mpr ⟨p ^ j, hpj, by rw [← pow_mul, ← hev]⟩)
        · refine mem_union_right _ (mem_image.mpr ⟨p ^ j, hpj, ?_⟩)
          have hodd : k = j * 2 + 1 := by dsimp [j] at *; omega
          rw [Nat.pow_minFac hj0, hp.minFac_eq, ← pow_mul, ← pow_succ, ← hodd]
      have hc_nat : S_pp.card ≤ 2 * Nat.sqrt X :=
        (card_le_card hsub_P).trans ((card_union_le _ _).trans
          ((Nat.add_le_add card_image_le card_image_le).trans (by simp [D_sq, Nat.card_Icc, two_mul])))
      exact_mod_cast hc_nat
    have hcs := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq S_pp (fun n => (tau (X - n)) ^ 4)
    have hinj : Set.InjOn (fun n => X - n) S_pp := by
      intro a ha b hb h; dsimp at h
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1).2
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1).2
      omega
    have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
    have hsum8 : (∑ n ∈ S_pp, ((tau (X - n)) ^ 4) ^ 2) ≤ (X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256 := by
      have heq8 : (∑ n ∈ S_pp, ((tau (X - n)) ^ 4) ^ 2) = ∑ n ∈ S_pp, (tau (X - n)) ^ 8 :=
        sum_congr rfl fun _ _ => by ring
      rw [heq8, ← sum_image (f := fun m => (tau m) ^ 8) hinj]
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (tau_nonneg _) 8)).trans
        ((tau_pow_sum 8 X).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hpos X) hHX 256) (Nat.cast_nonneg X)))
      intro m hm; obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1).2
      exact mem_Icc.mpr ⟨by omega, Nat.sub_le X n⟩
    have hsq_pp : (20 * (Real.log (X : ℝ)) ^ 2 * ∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2 ≤
        (40 * (2 : ℝ) ^ 128 * Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130) ^ 2 := by
      have h1 := hcs.trans (mul_le_mul hcard_pp hsum8 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have hrt : (Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ))) ^ 2 = (Nat.sqrt X : ℝ) * (X : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hrhs : (40 * (2 : ℝ) ^ 128 * Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130) ^ 2 =
          1600 * (Real.log (X : ℝ)) ^ 4 *
            ((Nat.sqrt X : ℝ) * ((X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256)) := by
        rw [mul_pow, mul_pow, mul_pow, hrt, mul_pow (2 : ℝ) (Real.log (X : ℝ)) 256,
          ← pow_mul (2 : ℝ) 128 2, show 128 * 2 = 256 by norm_num]; ring
      rw [hrhs]
      calc (20 * (Real.log (X : ℝ)) ^ 2 * ∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2
          = 400 * (Real.log (X : ℝ)) ^ 4 * (∑ n ∈ S_pp, (tau (X - n)) ^ 4) ^ 2 := by ring
        _ ≤ 400 * (Real.log (X : ℝ)) ^ 4 *
              ((2 * (Nat.sqrt X : ℝ)) * ((X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1600 * (Real.log (X : ℝ)) ^ 4 *
              ((Nat.sqrt X : ℝ) * ((X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256)) := by
            have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 4 *
                ((Nat.sqrt X : ℝ) * ((X : ℝ) * (2 * Real.log (X : ℝ)) ^ 256)) := by positivity
            linarith
    have hnn1 : 0 ≤ 20 * (Real.log (X : ℝ)) ^ 2 * ∑ n ∈ S_pp, (tau (X - n)) ^ 4 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) 4)
    have hnn2 : 0 ≤ 40 * (2 : ℝ) ^ 128 * Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) *
        (Real.log (X : ℝ)) ^ 130 := by positivity
    have hrt_pp : 20 * (Real.log (X : ℝ)) ^ 2 * (∑ n ∈ S_pp, (tau (X - n)) ^ 4) ≤
        40 * (2 : ℝ) ^ 128 * Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130 := by
      rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]; exact Real.sqrt_le_sqrt hsq_pp
    have hpp_sc : Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130 ≤ scale X A := by
      have hsqX : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le X)
      have h34 : Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
        calc Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ))
            ≤ Real.sqrt ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 : ℝ)) :=
              Real.sqrt_le_sqrt (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hsqX hXp.le)
          _ = (X : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hXp, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; norm_num
      unfold scale; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
      have hp : (Real.log (X : ℝ)) ^ 130 * (Real.log (X : ℝ)) ^ A ≤
          (Real.log (X : ℝ)) ^ (A + 135) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 130, ← Real.rpow_add hlog_pos]
        exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
      calc Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130 * (Real.log (X : ℝ)) ^ A
          ≤ (X : ℝ) ^ (3 / 4 : ℝ) * ((Real.log (X : ℝ)) ^ 130 * (Real.log (X : ℝ)) ^ A) := by
            have := mul_le_mul_of_nonneg_right h34
              (mul_nonneg (pow_nonneg hlog_pos.le 130) (Real.rpow_pos_of_pos hlog_pos A).le)
            linarith
        _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (A + 135) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (root X (1 / 4) / 2) :=
            mul_le_mul_of_nonneg_left hpp_marg (by positivity)
        _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * root X (1 / 4) :=
            mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
        _ = (X : ℝ) := by
            unfold root; rw [← Real.rpow_add hXp, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt_pp).trans ?_)
    rw [← mul_sum]
    exact hrt_pp.trans (by
      calc 40 * (2 : ℝ) ^ 128 * Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130
          = 40 * (2 : ℝ) ^ 128 * (Real.sqrt ((Nat.sqrt X : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 130) := by ring
        _ ≤ 40 * (2 : ℝ) ^ 128 * scale X A := mul_le_mul_of_nonneg_left hpp_sc (by positivity))
  -- Piece 2b: High `a_L > Z_L` on the left factor via `high_sqfactor_corr_tail` (`≤ 10 * √C_tau * scale X A`)
  have hhiL_bd : |∑ n ∈ S_mid,
      ((if Squarefree n then (1 : ℝ) else 0) -
        ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
        leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)| ≤
      10 * Real.sqrt C_tau * scale X A := by
    have hsub_mid : S_mid ⊆ Icc 1 (X - 1) := fun n hn =>
      Icc_subset_Icc le_rfl (by omega : X - 2 ≤ X - 1) (mem_filter.mp hn).1
    have hrew_sum : (∑ n ∈ S_mid,
        ((if Squarefree n then (1 : ℝ) else 0) -
          ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
          leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) =
        ∑ n ∈ S_mid, (leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) *
          ((if Squarefree n then (1 : ℝ) else 0) -
            ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) :=
      sum_congr rfl fun _ _ => by ring
    rw [hrew_sum]
    have htailL := high_sqfactor_corr_tail hl hZL1 hZLX (by norm_num : (0 : ℝ) ≤ 10) hC_tau (htau10 hl)
      S_mid hsub_mid (fun n => leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) fun n hn => by
        obtain ⟨hn1, hnX2⟩ := mem_Icc.mp (mem_filter.mp hn).1
        have hnX : n ≤ X := hnX2.trans (Nat.sub_le X 2)
        have hm1 : 1 ≤ X - n := by omega
        have hmX : X - n ≤ X := Nat.sub_le X n
        have hL_I := leftTypeIMain_abs_le_tau4 (U_L := U_L) (V_L := V_L) (Y_L := Y_L)
          hl hn1 hnX ρ_L hρL_bd
        have hKR := K_UVY_abs_le_tau_sq hl hm1 hmX (U := U) (V := V) (Y := Y)
        have htm1 : (1 : ℝ) ≤ tau (X - n) := by
          unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        have hp45 : (tau (X - n)) ^ 4 ≤ (tau (X - n)) ^ 5 := by
          calc (tau (X - n)) ^ 4 = (tau (X - n)) ^ 4 * 1 := (mul_one _).symm
            _ ≤ (tau (X - n)) ^ 4 * tau (X - n) := mul_le_mul_of_nonneg_left htm1 (pow_nonneg (tau_nonneg _) 4)
            _ = (tau (X - n)) ^ 5 := by ring
        have hL23 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 :=
          pow_le_pow_right₀ hl (by decide)
        have hW_nn : 0 ≤ W (X - n) := sq_nonneg _
        rw [abs_mul, abs_mul, abs_of_nonneg hW_nn]
        calc |leftTypeIMain U_L V_L Y_L W_L n| * W (X - n) * |K_UVY U V Y (X - n)|
            ≤ (2 * Real.log (X : ℝ) * (tau n) ^ 4) * (tau (X - n)) ^ 2 *
                (5 * (tau (X - n)) ^ 2 * Real.log (X : ℝ)) :=
              mul_le_mul (mul_le_mul hL_I (hW_t _) hW_nn
                (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg n) 4))) hKR
                (abs_nonneg _) (by positivity)
          _ = 10 * ((Real.log (X : ℝ)) ^ 2 * (tau (X - n)) ^ 4) * (tau n) ^ 4 := by ring
          _ ≤ 10 * ((Real.log (X : ℝ)) ^ 3 * (tau (X - n)) ^ 5) * (tau n) ^ 4 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hL23 hp45 (pow_nonneg (tau_nonneg _) 4) (by positivity)) (by norm_num))
                (pow_nonneg (tau_nonneg n) 4)
          _ = 10 * (Real.log (X : ℝ)) ^ 3 * (tau (X - n)) ^ 5 * (tau n) ^ 4 := by ring
    exact htailL.trans (by
      calc 10 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z_L : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)
          = 10 * Real.sqrt C_tau * (((X : ℝ) / Real.sqrt (Z_L : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)) := by ring
        _ ≤ 10 * Real.sqrt C_tau * scale X A := mul_le_mul_of_nonneg_left hZL_sc (by positivity))
  -- Piece 2c: Low `a_L ∈ Icc 2 Z_L` via `right_factor_tau5_peel_bound` + `quint_lcm_sum_le`
  have hlowL_peel_bd : |∑ n ∈ S_mid,
      (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
        leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)| ≤
      (2 * K_agg + 14 * Real.sqrt C_tau) * scale X A := by
    let F_sq (n : ℕ) : ℝ :=
      (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
        leftTypeIMain U_L V_L Y_L W_L n
    have hFsq_bd : ∀ n ∈ Icc 1 (X - 1), |F_sq n| ≤ 2 * Real.log (X : ℝ) * (tau n) ^ 5 := by
      intro n hn
      obtain ⟨hn1, hnX1⟩ := mem_Icc.mp hn
      have hnX : n ≤ X := hnX1.trans (Nat.sub_le X 1)
      have ha_tau : |∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0| ≤ tau n := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h1 : (∑ a_L ∈ Icc 2 Z_L, |if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0|) ≤
            ∑ _a_L ∈ (Icc 2 Z_L).filter (fun a_L => a_L ^ 2 ∣ n), (1 : ℝ) := by
          rw [sum_filter]; refine sum_le_sum fun a_L _ => ?_
          split_ifs
          · exact_mod_cast abs_moebius_le_one
          · simp
        refine h1.trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one, tau]
        exact Nat.cast_le.mpr (card_le_card fun a_L ha =>
          Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self a_L (by decide)) (mem_filter.mp ha).2, by omega⟩)
      dsimp [F_sq]; rw [abs_mul]
      calc |∑ a_L ∈ Icc 2 Z_L, _| * |leftTypeIMain U_L V_L Y_L W_L n|
          ≤ tau n * (2 * Real.log (X : ℝ) * (tau n) ^ 4) :=
            mul_le_mul ha_tau (leftTypeIMain_abs_le_tau4 hl hn1 hnX ρ_L hρL_bd)
              (abs_nonneg _) (tau_nonneg n)
        _ = 2 * Real.log (X : ℝ) * (tau n) ^ 5 := by ring
    have hp2 := (right_factor_tau5_peel_bound h9 hl hU1 hV1 hU_le_Y hV_le_Y hY_YL_X hZ1 hZX hYZ_le
      hC_tau (htau10 hl) ρ hρ_bd F_sq hFsq_bd).trans
      (by
        calc 14 * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)
            = 14 * Real.sqrt C_tau * (((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ (N_tau + 3)) := by ring
          _ ≤ 14 * Real.sqrt C_tau * scale X A := mul_le_mul_of_nonneg_left hZ0_sc (by positivity))
    have hsiev2 : |∑ m ∈ M_long_L, F_sq (X - m) * K_right_sieved T U V Y Z₀ ρ m| ≤
        2 * K_agg * scale X A := by
      let Q₂ := Y_L * (T_L * T_L) * (Z_L ^ 2)
      obtain ⟨hagg_unw2, hagg_log2⟩ := hagg_X ρ Q₂ t_hi hρ1 hρ_sf hρ_bd hQ_sq_pow hY_thi hthi_X1
      have hexp2 : (∑ m ∈ M_long_L, F_sq (X - m) * K_right_sieved T U V Y Z₀ ρ m) =
          (∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
            ∑ a_L ∈ Icc 2 Z_L, (moebius a_L : ℝ) *
              ∑ d_L ∈ Icc 2 Y_L, weight d_L *
                ∑ m ∈ (Ioc Y t_hi).filter
                    (fun m => Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X ∧ Nat.Coprime m X),
                  K_right_sieved T U V Y Z₀ ρ m) +
          (∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
            ∑ a_L ∈ Icc 2 Z_L, (moebius a_L : ℝ) *
              ∑ d_L ∈ Icc 1 (U_L * V_L), gammaUV U_L V_L d_L *
                ∑ m ∈ (Ioc Y t_hi).filter
                    (fun m => Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X ∧ Nat.Coprime m X),
                  Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m) := by
        have hpt : ∀ m ∈ M_long_L,
            F_sq (X - m) * K_right_sieved T U V Y Z₀ ρ m =
            (∑ r_L ∈ Icc 1 (T_L * T_L), ∑ a_L ∈ Icc 2 Z_L, ∑ d_L ∈ Icc 2 Y_L,
              if Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X then
                selbergLambda T_L ρ_L r_L *
                  ((moebius a_L : ℝ) * (weight d_L * K_right_sieved T U V Y Z₀ ρ m))
              else 0) +
            (∑ r_L ∈ Icc 1 (T_L * T_L), ∑ a_L ∈ Icc 2 Z_L, ∑ d_L ∈ Icc 1 (U_L * V_L),
              if Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X then
                selbergLambda T_L ρ_L r_L *
                  ((moebius a_L : ℝ) *
                    (gammaUV U_L V_L d_L *
                      (Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m)))
              else 0) := by
          intro m hm
          have hm_thi : m ≤ t_hi := (mem_Ioc.mp (mem_filter.mp hm).1).2
          have hn0 : 0 < X - m := by dsimp only [t_hi] at hm_thi; omega
          have hmX : m ≤ X := by dsimp only [t_hi] at hm_thi; omega
          dsimp [F_sq]
          unfold leftTypeIMain WeightedPan.low muTypeI
          dsimp [W_L]
          rw [presieve_divisor_expansion hn0 ρ_L]
          have hset_r : (X - m).divisors.filter (fun r_L => r_L ≤ T_L * T_L) =
              (Icc 1 (T_L * T_L)).filter (fun r_L => r_L ∣ X - m) := by
            ext r_L; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hn0.ne'⟩, h.1.2⟩⟩
          have hset_d : (X - m).divisors.filter (fun d_L => d_L ≤ U_L * V_L) =
              (Icc 1 (U_L * V_L)).filter (fun d_L => d_L ∣ X - m) := by
            ext d_L; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hn0.ne'⟩, h.1.2⟩⟩
          rw [hset_r, hset_d, sum_filter, sum_filter]
          have halg : (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0) *
              ((∑ r_L ∈ Icc 1 (T_L * T_L), if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0) *
                ((∑ d_L ∈ Icc 2 Y_L, if d_L ∣ X - m then weight d_L else 0) -
                  -(∑ d_L ∈ Icc 1 (U_L * V_L), if d_L ∣ X - m then gammaUV U_L V_L d_L else 0) *
                    Real.log ((X - m : ℕ) : ℝ))) * K_right_sieved T U V Y Z₀ ρ m =
              (∑ r_L ∈ Icc 1 (T_L * T_L), (if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0) *
                ∑ a_L ∈ Icc 2 Z_L, (if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0) *
                  ∑ d_L ∈ Icc 2 Y_L, (if d_L ∣ X - m then weight d_L else 0) *
                    K_right_sieved T U V Y Z₀ ρ m) +
              (∑ r_L ∈ Icc 1 (T_L * T_L), (if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0) *
                ∑ a_L ∈ Icc 2 Z_L, (if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0) *
                  ∑ d_L ∈ Icc 1 (U_L * V_L), (if d_L ∣ X - m then gammaUV U_L V_L d_L else 0) *
                    (Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m)) := by
            rw [mul_left_comm (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0),
              neg_mul, sub_neg_eq_add,
              mul_add (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0),
              mul_add (∑ r_L ∈ Icc 1 (T_L * T_L), if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0),
              add_mul]
            congr 1
            · rw [sum_mul, sum_mul]
              refine sum_congr rfl fun r_L _ => ?_
              rw [mul_assoc (if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0)]
              congr 1
              rw [sum_mul, sum_mul]
              refine sum_congr rfl fun a_L _ => ?_
              rw [mul_assoc (if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0), sum_mul]
            · rw [sum_mul, sum_mul]
              refine sum_congr rfl fun r_L _ => ?_
              rw [mul_assoc (if r_L ∣ X - m then selbergLambda T_L ρ_L r_L else 0)]
              congr 1
              rw [sum_mul, sum_mul]
              refine sum_congr rfl fun a_L _ => ?_
              rw [mul_assoc (if a_L ^ 2 ∣ X - m then (moebius a_L : ℝ) else 0)]
              congr 1
              rw [sum_mul, sum_mul]
              exact sum_congr rfl fun _ _ => by ring
          rw [halg]
          congr 1
          · refine sum_congr rfl fun r_L _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun a_L _ => ?_
            rw [← mul_assoc, mul_sum]; refine sum_congr rfl fun d_L _ => ?_
            simp only [Nat.modEq_iff_dvd' hmX, Nat.lcm_dvd_iff]
            by_cases hr : r_L ∣ X - m <;> by_cases ha : a_L ^ 2 ∣ X - m <;>
              by_cases hd : d_L ∣ X - m <;> (simp [hr, ha, hd]; try ring)
          · refine sum_congr rfl fun r_L _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun a_L _ => ?_
            rw [← mul_assoc, mul_sum]; refine sum_congr rfl fun d_L _ => ?_
            simp only [Nat.modEq_iff_dvd' hmX, Nat.lcm_dvd_iff]
            by_cases hr : r_L ∣ X - m <;> by_cases ha : a_L ^ 2 ∣ X - m <;>
              by_cases hd : d_L ∣ X - m <;> (simp [hr, ha, hd]; try ring)
        rw [sum_congr rfl hpt, sum_add_distrib]
        congr 1
        · rw [sum_comm]
          refine sum_congr rfl fun r_L _ => ?_
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun a_L _ => ?_
          rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d_L _ => ?_
          simp only [M_long_L, mul_sum, sum_filter]
          refine sum_congr rfl fun m _ => ?_
          by_cases h1 : Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X <;>
            by_cases h2 : Nat.Coprime m X <;> simp [h1, h2]
        · rw [sum_comm]
          refine sum_congr rfl fun r_L _ => ?_
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun a_L _ => ?_
          rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d_L _ => ?_
          simp only [M_long_L, mul_sum, sum_filter]
          refine sum_congr rfl fun m _ => ?_
          by_cases h1 : Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X <;>
            by_cases h2 : Nat.Coprime m X <;> simp [h1, h2]
      rw [hexp2]
      have hb1 : |∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
          ∑ a_L ∈ Icc 2 Z_L, (moebius a_L : ℝ) *
            ∑ d_L ∈ Icc 2 Y_L, weight d_L *
              ∑ m ∈ (Ioc Y t_hi).filter
                  (fun m => Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X ∧ Nat.Coprime m X),
                K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A := by
        let g₁ (q : ℕ) : ℝ := Real.log (X : ℝ) *
          |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            K_right_sieved T U V Y Z₀ ρ m|
        have hg₁_nn : ∀ q ∈ Icc 1 (Y_L * (T_L * T_L) * (Z_L ^ 2)), 0 ≤ g₁ q :=
          fun _ _ => by dsimp [g₁]; positivity
        have hstep := quint_lcm_sum_le (T := T_L) (D := Y_L) (Z := Z_L) g₁ hg₁_nn
        refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hagg_unw2
        refine ((sum_le_sum fun r_L _ => ?_).trans hstep).trans ?_
        · rw [abs_mul]
          have hlam_le : |selbergLambda T_L ρ_L r_L| ≤
              ∑ _p ∈ (Icc 1 T_L ×ˢ Icc 1 T_L).filter (fun p => Nat.lcm p.1 p.2 = r_L), (1 : ℝ) := by
            unfold selbergLambda
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
            obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
            rw [abs_mul]; exact mul_le_one₀ (hρL_bd p.1 h1) (abs_nonneg _) (hρL_bd p.2 h2)
          have ha_le : |∑ a_L ∈ Icc 2 Z_L, (moebius a_L : ℝ) *
              ∑ d_L ∈ Icc 2 Y_L, weight d_L *
                ∑ m ∈ (Ioc Y t_hi).filter
                    (fun m => Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X ∧ Nat.Coprime m X),
                  K_right_sieved T U V Y Z₀ ρ m| ≤
              ∑ a_L ∈ Icc 2 Z_L, ∑ d_L ∈ Icc 1 Y_L,
                tau d_L * g₁ (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a_L _ => ?_)
            rw [abs_mul]
            have hmu : |(moebius a_L : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
            refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d_L hd_L => ?_)).trans
              (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
                (fun d_L _ _ => mul_nonneg (tau_nonneg d_L) (by dsimp [g₁]; positivity)))
            obtain ⟨hd2, hdYL⟩ := mem_Icc.mp hd_L
            have htau1 : (1 : ℝ) ≤ tau d_L := by
              unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
            rw [abs_mul]
            calc |weight d_L| * _ ≤ (tau d_L * Real.log (X : ℝ)) * _ :=
                  mul_le_mul
                    ((BadModulus.weight_bound (by omega) (hdYL.trans hYL_X)).trans
                      (le_mul_of_one_le_left hlog_pos.le htau1))
                    le_rfl (abs_nonneg _) (mul_nonneg (tau_nonneg d_L) hlog_pos.le)
              _ = tau d_L * g₁ (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) := by dsimp [g₁]; ring
          calc |selbergLambda T_L ρ_L r_L| * _
              ≤ (∑ _p ∈ _, (1 : ℝ)) * ∑ a_L ∈ Icc 2 Z_L, ∑ d_L ∈ Icc 1 Y_L,
                  tau d_L * g₁ (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) :=
                mul_le_mul hlam_le ha_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
            _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
        · refine sum_le_sum fun q _ => ?_
          dsimp [g₁]; exact le_of_eq (by ring)
      have hb2 : |∑ r_L ∈ Icc 1 (T_L * T_L), selbergLambda T_L ρ_L r_L *
          ∑ a_L ∈ Icc 2 Z_L, (moebius a_L : ℝ) *
            ∑ d_L ∈ Icc 1 (U_L * V_L), gammaUV U_L V_L d_L *
              ∑ m ∈ (Ioc Y t_hi).filter
                  (fun m => Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X ∧ Nat.Coprime m X),
                Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤ K_agg * scale X A := by
        let g₂ (q : ℕ) : ℝ :=
          |∑ m ∈ (Ioc Y t_hi).filter (fun m => Nat.ModEq q m X ∧ Nat.Coprime m X),
            Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m|
        have hg₂_nn : ∀ q ∈ Icc 1 ((U_L * V_L) * (T_L * T_L) * (Z_L ^ 2)), 0 ≤ g₂ q :=
          fun _ _ => abs_nonneg _
        have hstep := quint_lcm_sum_le (T := T_L) (D := U_L * V_L) (Z := Z_L) g₂ hg₂_nn
        refine ((abs_sum_le_sum_abs _ _).trans ?_).trans hagg_log2
        refine ((sum_le_sum fun r_L _ => ?_).trans hstep).trans ?_
        · rw [abs_mul]
          have hlam_le : |selbergLambda T_L ρ_L r_L| ≤
              ∑ _p ∈ (Icc 1 T_L ×ˢ Icc 1 T_L).filter (fun p => Nat.lcm p.1 p.2 = r_L), (1 : ℝ) := by
            unfold selbergLambda
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
            obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
            rw [abs_mul]; exact mul_le_one₀ (hρL_bd p.1 h1) (abs_nonneg _) (hρL_bd p.2 h2)
          have ha_le : |∑ a_L ∈ Icc 2 Z_L, (moebius a_L : ℝ) *
              ∑ d_L ∈ Icc 1 (U_L * V_L), gammaUV U_L V_L d_L *
                ∑ m ∈ (Ioc Y t_hi).filter
                    (fun m => Nat.ModEq (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) m X ∧ Nat.Coprime m X),
                  Real.log ((X - m : ℕ) : ℝ) * K_right_sieved T U V Y Z₀ ρ m| ≤
              ∑ a_L ∈ Icc 2 Z_L, ∑ d_L ∈ Icc 1 (U_L * V_L),
                tau d_L * g₂ (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a_L _ => ?_)
            rw [abs_mul]
            have hmu : |(moebius a_L : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d_L _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (gammaUV_abs_le_tau U_L V_L d_L) le_rfl (abs_nonneg _) (tau_nonneg d_L)
          calc |selbergLambda T_L ρ_L r_L| * _
              ≤ (∑ _p ∈ _, (1 : ℝ)) * ∑ a_L ∈ Icc 2 Z_L, ∑ d_L ∈ Icc 1 (U_L * V_L),
                  tau d_L * g₂ (Nat.lcm (Nat.lcm d_L r_L) (a_L ^ 2)) :=
                mul_le_mul hlam_le ha_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
            _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
        · refine (sum_le_sum fun q _ => ?_).trans
            (sum_le_sum_of_subset_of_nonneg
              (Icc_subset_Icc le_rfl
                (Nat.mul_le_mul_right (Z_L ^ 2) (Nat.mul_le_mul_right (T_L * T_L) hULVL_YL)))
              (fun q _ _ => mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg q) 5) hlog_pos.le) (abs_nonneg _)))
          have hp_log : (tau q) ^ 5 ≤ (tau q) ^ 5 * Real.log (X : ℝ) :=
            le_mul_of_one_le_right (pow_nonneg (tau_nonneg q) 5) hl
          exact mul_le_mul_of_nonneg_right hp_log (abs_nonneg _)
      exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
    change |∑ n ∈ S_mid, F_sq n * W (X - n) * K_UVY U V Y (X - n)| ≤ _
    have htri2 := abs_sub_le
      (∑ n ∈ S_mid, F_sq n * W (X - n) * K_UVY U V Y (X - n))
      (∑ m ∈ M_long_L, F_sq (X - m) * K_right_sieved T U V Y Z₀ ρ m) 0
    rw [sub_zero, sub_zero] at htri2
    exact htri2.trans ((add_le_add hp2 hsiev2).trans_eq (by ring))
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  have htri_sq := (abs_add_le
    (∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
        W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n) +
      ∑ n ∈ S_mid,
        ((if Squarefree n then (1 : ℝ) else 0) -
          ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
          leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n))
    (∑ n ∈ S_mid,
      (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
        leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  calc |(∑ n ∈ S_mid.filter (fun n => ¬ Squarefree n),
            W_L n * vonMangoldt n * W (X - n) * K_UVY U V Y (X - n) +
          ∑ n ∈ S_mid,
            ((if Squarefree n then (1 : ℝ) else 0) -
              ∑ a_L ∈ Icc 1 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
              leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n)) +
        (∑ n ∈ S_mid,
          (∑ a_L ∈ Icc 2 Z_L, if a_L ^ 2 ∣ n then (moebius a_L : ℝ) else 0) *
            leftTypeIMain U_L V_L Y_L W_L n * W (X - n) * K_UVY U V Y (X - n))|
      ≤ (40 * (2 : ℝ) ^ 128 * scale X A + 10 * Real.sqrt C_tau * scale X A) +
          (2 * K_agg + 14 * Real.sqrt C_tau) * scale X A :=
        htri_sq.trans (add_le_add (add_le_add hpp_bd hhiL_bd) hlowL_peel_bd)
    _ = (2 * K_agg + 24 * Real.sqrt C_tau + 40 * (2 : ℝ) ^ 128) * scale X A := by ring
    _ ≤ (2 * K_agg + 24 * Real.sqrt C_tau + 40 * (2 : ℝ) ^ 128 + 1) * scale X A :=
        mul_le_mul_of_nonneg_right (by linarith) hsc_nn

/-- Unconditional ZFC proof of `BilateralLeftPeelPremise` (`Paper 7`, Theorem 1.4(vii), line 366):
    both `E_I` (`leftTypeIMain`) and `E_sq` (`¬ Squarefree n`) vanish to `O_A(X / (log X)^A)`. -/
theorem bilateral_left_peel_premise_unconditional
    {η₁ δ_L α_UL δ α_U A : ℝ}
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 8)
    (hδL0 : 0 < δ_L) (hδL1 : δ_L < 1 / 4 - η₁ / 2)
    (hαUL0 : 0 < α_UL) (hαUL1 : α_UL < 1 / 2 - η₁ - 2 * δ_L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K_peel : ℝ, 0 < K_peel ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ρ_L ρ : ℕ → ℝ),
        ρ_L 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ_L u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ_L), |ρ_L u| ≤ 1) →
        ρ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ), |ρ u| ≤ 1) →
        BilateralLeftPeelPremise X
          (asymCutU X α_UL) (leftVCut X η₁ δ_L α_UL) (leftYCut X η₁ δ_L)
          (asymCutU X α_U) (asymCutVSq X δ α_U A) (asymYDeltaSq X δ A)
          (boundedSqPresieve (presieveCut X δ_L) ρ_L)
          (boundedSqPresieve (presieveCut X δ) ρ)
          (K_peel * scale X A) (K_peel * scale X A) := by
  obtain ⟨K_I, hK_I, hI⟩ := bilateral_left_typeI_peel_unconditional
    hη₁0 hη₁1 hδL0 hδL1 hαUL0 hαUL1 hδ0 hδ1 hα0 hα1 ha
  obtain ⟨K_sq, hK_sq, hsq⟩ := bilateral_left_nonsqfree_peel_unconditional
    hη₁0 hη₁1 hδL0 hδL1 hαUL0 hαUL1 hδ0 hδ1 hα0 hα1 ha
  refine ⟨K_I + K_sq, by positivity, ?_⟩
  filter_upwards [hI, hsq, absorb A] with X hI_X hsq_X hxA
    ρ_L ρ hρL1 hρL_sf hρL_bd hρ1 hρ_sf hρ_bd
  obtain ⟨_, hl, _⟩ := hxA
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  unfold BilateralLeftPeelPremise
  dsimp only
  exact ⟨(hI_X ρ_L ρ hρL1 hρL_sf hρL_bd hρ1 hρ_sf hρ_bd).trans
      (mul_le_mul_of_nonneg_right (by linarith) hsc_nn),
    (hsq_X ρ_L ρ hρL1 hρL_sf hρL_bd hρ1 hρ_sf hρ_bd).trans
      (mul_le_mul_of_nonneg_right (by linarith) hsc_nn)⟩

/-- Complete unconditional ZFC proof of Theorem 1.4(vii) (`eq:bilateral-pure-composite`, zero premises). -/
theorem theorem14vii_bilateral_pure_composite_RX_unconditional
    {η₁ δ_L α_UL δ α_U A : ℝ}
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ < 1 / 8)
    (hδL0 : 0 < δ_L) (hδL1 : δ_L < 1 / 4 - η₁ / 2)
    (hαUL0 : 0 < α_UL) (hαUL1 : α_UL < 1 / 2 - η₁ - 2 * δ_L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ (ρ_L ρ : ℕ → ℕ → ℝ),
        (let T_L := presieveCut X δ_L
         ρ_L X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ_L X u = 0) ∧
         (∀ u ∈ Icc 1 T_L, |ρ_L X u| ≤ 1)) →
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        let W_L := boundedSqPresieve (presieveCut X δ_L) (ρ_L X)
        let U_L := asymCutU X α_UL
        let V_L := leftVCut X η₁ δ_L α_UL
        let Y_L := leftYCut X η₁ δ_L
        let W := boundedSqPresieve (presieveCut X δ) (ρ X)
        let U := asymCutU X α_U
        let V := asymCutVSq X δ α_U A
        let Y := asymYDeltaSq X δ A
        |R X - ((X : ℝ) * singular X +
          ∑ n ∈ (Icc 2 (X - 2)).filter
              (fun n => Nat.Coprime (n * (X - n)) X ∧
                Squarefree n ∧ Squarefree (X - n) ∧
                2 ≤ n.primeFactors.card ∧ 2 ≤ (X - n).primeFactors.card),
            W_L n * K_UVY U_L V_L Y_L n * W (X - n) * K_UVY U V Y (X - n))| ≤
          K * scale X A := by
  obtain ⟨K₀, hK₀, hRX⟩ := squarefree_coprime_composite_RX_unconditional hδ0 hδ1 hα0 hα1 ha
  obtain ⟨K_peel, hK_peel, hPeel⟩ := bilateral_left_peel_premise_unconditional
    hη₁0 hη₁1 hδL0 hδL1 hαUL0 hαUL1 hδ0 hδ1 hα0 hα1 ha
  refine ⟨K₀ + 2 * K_peel + 130 * (2 : ℝ) ^ 128 + 25 * (2 : ℝ) ^ 256 + 1, by positivity, ?_⟩
  have hTL_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ_L / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hUL_ge2 := ((tendsto_rpow_atTop hαUL0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hVL_ge1 : ∀ᶠ X : ℕ in atTop, 1 ≤ leftVCut X η₁ δ_L α_UL := by
    have hexp : 0 < 1 / 2 - η₁ - δ_L - α_UL := by linarith
    filter_upwards [((tendsto_rpow_atTop hexp).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)),
      hUL_ge2, eventually_ge_atTop 2] with X hr2 hUL2 hx2
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hUL1 : 1 ≤ asymCutU X α_UL := Nat.le_floor (by dsimp at hUL2; norm_num; linarith)
    unfold leftVCut leftYCut
    rw [max_eq_right hUL1, Nat.le_div_iff_mul_le hUL1, one_mul]
    have h2U : 2 * (asymCutU X α_UL : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L) := by
      calc 2 * (asymCutU X α_UL : ℝ)
          ≤ (X : ℝ) ^ (1 / 2 - η₁ - δ_L - α_UL) * (X : ℝ) ^ α_UL :=
            mul_le_mul hr2 (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - η₁ - δ_L) := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - η₁ - δ_L))
    have hUL1r : (1 : ℝ) ≤ asymCutU X α_UL := by exact_mod_cast hUL1
    exact_mod_cast (show (asymCutU X α_UL : ℝ) ≤ (⌊(X : ℝ) ^ (1 / 2 - η₁ - δ_L)⌋₊ : ℝ) by linarith)
  filter_upwards [hRX, hPeel, hTL_ge2, hUL_ge2, hVL_ge1,
    margin 2 (1 / 4 : ℝ) (by norm_num),
    margin (A + 265) (1 / 4 : ℝ) (by norm_num),
    absorb A]
    with X hRX_X hPeel_X hTL2 hUL2 hVL1 hL2_marg h34_marg hxA he ρ_L ρ hρ_L hρ
  obtain ⟨hρL1, hρL_sf, hρL_bd⟩ := hρ_L
  obtain ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  obtain ⟨h9, hl, _⟩ := hxA
  have hx1 : 1 ≤ X := by omega
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  let T_L := presieveCut X δ_L
  let U_L := asymCutU X α_UL
  let V_L := leftVCut X η₁ δ_L α_UL
  let Y_L := leftYCut X η₁ δ_L
  have hTL1 : 1 ≤ T_L := Nat.le_floor (by dsimp at hTL2; norm_num; linarith)
  have hTL_r : (T_L : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
  have hTL_X : T_L ≤ X := by
    have h : (T_L : ℝ) ≤ (X : ℝ) :=
      hTL_r.trans ((Real.rpow_le_rpow_of_exponent_le h1X (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hUL1 : 1 ≤ U_L := Nat.le_floor (by dsimp at hUL2; norm_num; linarith)
  have hULVL_YL : U_L * V_L ≤ Y_L := by
    unfold V_L leftVCut; rw [max_eq_right hUL1]; exact Nat.mul_div_le Y_L U_L
  have hUL_YL : U_L ≤ Y_L := (Nat.le_mul_of_pos_right U_L hVL1).trans hULVL_YL
  have hVL_YL : V_L ≤ Y_L := (Nat.le_mul_of_pos_left V_L hUL1).trans hULVL_YL
  have hred := theorem14vii_bilateral_pure_composite_RX hx1 hl hTL1 hTL_X hUL1 hVL1 hUL_YL hVL_YL
    (ρ_L X) (ρ X) hρL1 hρL_sf hρL_bd hρ_bd
    (hRX_X he ρ ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩)
    (hPeel_X (ρ_L X) (ρ X) hρL1 hρL_sf hρL_bd hρ1 hρ_sf hρ_bd)
  refine hred.trans ?_
  have h34_sc : (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 258 ≤ scale X A := by
    unfold scale
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    have hp : (Real.log (X : ℝ)) ^ 258 * (Real.log (X : ℝ)) ^ A ≤
        (Real.log (X : ℝ)) ^ (A + 265) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 258, ← Real.rpow_add hlog_pos]
      exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
    calc (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 258 * (Real.log (X : ℝ)) ^ A
        = (X : ℝ) ^ (3 / 4 : ℝ) * ((Real.log (X : ℝ)) ^ 258 * (Real.log (X : ℝ)) ^ A) := by ring
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (A + 265) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (root X (1 / 4) / 2) :=
          mul_le_mul_of_nonneg_left h34_marg (by positivity)
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * root X (1 / 4) :=
          mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
      _ = (X : ℝ) := by
          unfold root; rw [← Real.rpow_add hXp, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have hL130_258 : (Real.log (X : ℝ)) ^ 130 ≤ (Real.log (X : ℝ)) ^ 258 :=
    pow_le_pow_right₀ hl (by decide)
  have hsqX : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le X)
  have hYL_r : (Y_L : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
  have hL2_r : 4 * (Real.log (X : ℝ)) ^ 2 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) / 2 := by
      simpa only [Real.rpow_two, root] using hL2_marg
    have h2 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1X (by norm_num)
    linarith
  have hrt1 : Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    calc Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ))
        ≤ Real.sqrt ((4 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 : ℝ)) :=
          Real.sqrt_le_sqrt (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by linarith) hXp.le)
      _ = 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
          rw [show (4 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 : ℝ) =
              4 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 : ℝ)) by ring,
            Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
            ← Real.rpow_add hXp, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
          congr 2; norm_num
  have hrt2 : Real.sqrt (((Y_L : ℝ) + 4 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ)) ≤
      2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    calc Real.sqrt (((Y_L : ℝ) + 4 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ))
        ≤ Real.sqrt ((4 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 : ℝ)) :=
          Real.sqrt_le_sqrt (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by linarith) hXp.le)
      _ = 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
          rw [show (4 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 : ℝ) =
              4 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 : ℝ)) by ring,
            Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
            ← Real.rpow_add hXp, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
          congr 2; norm_num
  have hrt3 : Real.sqrt ((Y_L : ℝ) * (X : ℝ)) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    calc Real.sqrt ((Y_L : ℝ) * (X : ℝ))
        ≤ Real.sqrt ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 : ℝ)) :=
          Real.sqrt_le_sqrt (by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hYL_r hXp.le)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hXp, Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]; congr 1; norm_num
  have hb1 : 25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
      (Real.log (X : ℝ)) ^ 130 ≤ 50 * (2 : ℝ) ^ 128 * scale X A := by
    calc 25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
            (Real.log (X : ℝ)) ^ 130
        ≤ 25 * (2 : ℝ) ^ 128 * (2 * (X : ℝ) ^ (3 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ 258 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt1 (by positivity)) hL130_258
            (pow_nonneg hlog_pos.le 130) (by positivity)
      _ = 50 * (2 : ℝ) ^ 128 * ((X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 258) := by ring
      _ ≤ 50 * (2 : ℝ) ^ 128 * scale X A := mul_le_mul_of_nonneg_left h34_sc (by positivity)
  have hb2 : 40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ)) *
      (Real.log (X : ℝ)) ^ 130 ≤ 80 * (2 : ℝ) ^ 128 * scale X A := by
    calc 40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ)) *
            (Real.log (X : ℝ)) ^ 130
        ≤ 40 * (2 : ℝ) ^ 128 * (2 * (X : ℝ) ^ (3 / 4 : ℝ)) * (Real.log (X : ℝ)) ^ 258 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt2 (by positivity)) hL130_258
            (pow_nonneg hlog_pos.le 130) (by positivity)
      _ = 80 * (2 : ℝ) ^ 128 * ((X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 258) := by ring
      _ ≤ 80 * (2 : ℝ) ^ 128 * scale X A := mul_le_mul_of_nonneg_left h34_sc (by positivity)
  have hb3 : 25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258 ≤
      25 * (2 : ℝ) ^ 256 * scale X A := by
    calc 25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258
        ≤ 25 * (2 : ℝ) ^ 256 * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 258 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt3 (by positivity)) (by positivity)
      _ = 25 * (2 : ℝ) ^ 256 * ((X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 258) := by ring
      _ ≤ 25 * (2 : ℝ) ^ 256 * scale X A := mul_le_mul_of_nonneg_left h34_sc (by positivity)
  have hsc_nn : 0 ≤ scale X A := by unfold scale; positivity
  calc K₀ * scale X A + K_peel * scale X A + K_peel * scale X A +
          25 * (2 : ℝ) ^ 128 * Real.sqrt (((T_L : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (X : ℝ)) *
            (Real.log (X : ℝ)) ^ 130 +
          40 * (2 : ℝ) ^ 128 * Real.sqrt (((Y_L : ℝ) + 4 * (Real.log (X : ℝ)) ^ 2) * (X : ℝ)) *
            (Real.log (X : ℝ)) ^ 130 +
          25 * (2 : ℝ) ^ 256 * Real.sqrt ((Y_L : ℝ) * (X : ℝ)) * (Real.log (X : ℝ)) ^ 258
      ≤ K₀ * scale X A + K_peel * scale X A + K_peel * scale X A +
          50 * (2 : ℝ) ^ 128 * scale X A + 80 * (2 : ℝ) ^ 128 * scale X A +
          25 * (2 : ℝ) ^ 256 * scale X A :=
        add_le_add (add_le_add (add_le_add le_rfl hb1) hb2) hb3
    _ = (K₀ + 2 * K_peel + 130 * (2 : ℝ) ^ 128 + 25 * (2 : ℝ) ^ 256) * scale X A := by ring
    _ ≤ (K₀ + 2 * K_peel + 130 * (2 : ℝ) ^ 128 + 25 * (2 : ℝ) ^ 256 + 1) * scale X A :=
        mul_le_mul_of_nonneg_right (by linarith) hsc_nn

end
end GoldbachZfcReduction.Paper7BilateralUnconditional
