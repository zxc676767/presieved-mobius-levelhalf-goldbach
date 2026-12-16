import PerronContour

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronScales
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronPole PerronSeries PerronStrip ZetaHeights Filter

theorem safe {T L : ℝ} (hl : 64 ≤ L) (he : L^22 ≤ T) :
    (4/T^3 + 18*(1/L^16)*L^2)*L^11 ≤ 1/2 := by
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have ht : 64 ≤ T := hl.trans ((le_self_pow₀ h1 (by decide)).trans he)
  have ht' : 0 < T := by linarith
  have h2 : 4/T^3*L^11 ≤ 1/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh : L^11 ≤ T := (pow_le_pow_right₀ h1 (by decide : 11 ≤ 22)).trans he
    nlinarith [show T^2 ≤ T^3 from pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide)]
  have h3 : 18*(1/L^16)*L^2*L^11 ≤ 1/4 := by
    rw [show 18*(1/L^16)*L^2*L^11 = 18/L^3 by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hl 3]
  linarith

theorem setup {y T L : ℝ} {m : ℕ} (ht : 2 ≤ T) (hy : y ≤ T)
    (hm : T^4 ≤ (m:ℝ)) (hw : L = 1+Real.log m) (hl : 64 ≤ L) (hs : L^22 ≤ y)
    (hb : ∀ t : ℝ, |t| ≤ T → 1+|t| ≤ L^11 * ‖D (pt (1/y) t)‖) :
    Data m y (1/y) T (1/L^16) L := by
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have h2 : 0 < y := lt_of_lt_of_le (by positivity) hs
  have ht' : 0 < T := by linarith
  refine ⟨one_div_mul_cancel h2.ne', by positivity,
    one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ h1 (by decide : 16 ≤ 22)).trans hs),
    div_le_self (by norm_num) (one_le_pow₀ h1),ht,hm,hw,h1,?_,safe hl (hs.trans hy),?_,hb⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,one_mul]
    exact le_self_pow₀ h1 (by decide)
  have h3 : T^2 ≤ (m:ℝ) :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 2 ≤ 4)).trans hm
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow,Nat.cast_ofNat] at h4
  apply le_trans (by linarith : 2*Real.log T ≤ L)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,← pow_succ']
  exact (pow_le_pow_right₀ h1 (by decide : 17 ≤ 22)).trans hs

theorem logs {k : ℝ} (hk : 0 < k) :
    ∀ᶠ y : ℝ in atTop, (width ((y^k)^2))^22 ≤ y := by
  have hh : Tendsto (fun y : ℝ => (y^k)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp (tendsto_rpow_atTop hk)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (22:ℝ) (by norm_num : (0:ℝ) < 1)).def
    (by positivity : (0:ℝ) < 1/(8*k)^22)
  filter_upwards [hh.eventually ZetaHeights.range,hsmall,eventually_ge_atTop (1:ℝ)]
    with y hw hs hy
  have hp : 0 < y := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg hy
  have he := hw.2.1
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_rpow hp] at he
  change ‖(Real.log y)^(22:ℝ)‖ ≤ _ * ‖y^(1:ℝ)‖ at hs
  rw [Real.rpow_one,show (Real.log y)^(22:ℝ)=(Real.log y)^22 by norm_cast,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hp.le,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),one_mul] at hs
  refine (pow_le_pow_left₀ (by linarith [hw.1] : 0 ≤ width ((y^k)^2))
    (by linarith : width ((y^k)^2) ≤ (8*k)*Real.log y) 22).trans ?_
  rwa [mul_pow,mul_comm]

theorem result {k : ℝ} (hk : 1 ≤ k) :
    ∀ᶠ y : ℝ in atTop, ‖V (integrand y) (1/y) (y^k)‖ ≤ 76*y/(y^k) := by
  obtain ⟨B,hB⟩ := PerronPole.bound
  have hk' : 0 < k := by linarith
  have hh := tendsto_rpow_atTop hk'
  have ht := (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp hh
  filter_upwards [ht.eventually ZetaHeights.range,logs hk',eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop B)] with y hg hs hy hb
  let T := y^k
  let m := cut (T^2)
  let L := width (T^2)
  have hy' : 0 < y := by linarith
  have he : y ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ y) hk
  have ht' := hy.trans he
  have hm : T^4 ≤ (m:ℝ) := by
    rw [show T^4 = (T^2)^2 by ring]
    exact Nat.le_ceil _
  have hx : 1+T ≤ (m:ℝ) := le_trans (b:=T^2) (by nlinarith)
    ((pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 2 ≤ 4)).trans hm)
  have hl : 64 ≤ L := hg.1
  have hw : L = 1+Real.log m := rfl
  have hb' : B ≤ L := by linarith [Real.log_le_log hy' (show y ≤ (m:ℝ) by linarith)]
  have h : Data m y (1/y) T (1/L^16) L := by
    apply setup ht' he hm hw hl hs
    intro t hv
    apply hB _ _ _ (by positivity) (div_le_self (by norm_num) (by linarith))
      (by linarith) hb'
    rw [hw]
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))
  exact (PerronContour.bound h).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity))

end

#print axioms safe
#print axioms setup
#print axioms logs
#print axioms result
end GoldbachZfcReduction.PerronScales
