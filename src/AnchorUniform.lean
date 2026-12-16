import Paper7Series

/- The normalization no longer requires a separate analytic assumption. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.AnchorUniform
noncomputable section
open Filter EndpointMeans AnchorHarmonic SquareScales QuarterRange KernelQuarter
open Paper7Series OrdinaryRange

theorem main_term {X : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X)
    (hx : 0 < X) (ht : start X ≤ X)
    (hs : (start X:ℝ)^2*(Real.log X)^(A+1) ≤ 4*(X:ℝ)) (he : Plain X A C) :
    |anchor X - kernelSum X X| ≤ (8*C+8)/(Real.log X)^A := by
  have h := AnchorFinite.compare hl (show 1 ≤ start X from Nat.succ_pos _) ht (interval he)
  have hp : 0 < Real.log X := by linarith
  have h0 : (0:ℝ) < X := by exact_mod_cast hx
  apply h.trans
  rw [add_div]
  have h1 := Real.rpow_pos_of_pos hp A
  apply add_le_add
  · rw [Real.rpow_add hp,Real.rpow_one]
    exact le_of_eq (by field_simp; ring)
  · rw [div_le_div_iff₀ h0 h1]
    rw [Real.rpow_add hp,Real.rpow_one] at hs
    have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg (start X:ℝ)) h1.le)
    linarith only [hs,hh]

theorem remainder (A : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |singular X - kernelSum X X| ≤ D/(Real.log X)^A := by
  obtain ⟨C,hc,hc'⟩ := ExceptionalCount.scaled
  refine ⟨C*total^2,by positivity,?_⟩
  filter_upwards [margin A (31/128) (by norm_num),eventually_ge_atTop 2] with X ht hx
  intro he
  have hp : 0 < X := by omega
  have h0 : (0:ℝ) < X := by exact_mod_cast hp
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [← Paper7Series.identify hp he]
  apply (KernelSeries.tail hp hp).trans
  rw [div_le_div_iff₀ (by unfold root; positivity) (by positivity)]
  have hk := hc' X X hx hp (by rw [sq]; exact Nat.le_mul_of_pos_left _ hp)
  have hv : (Real.log X)^A ≤ root X (31/128) := by
    linarith [show 0 < root X (31/128) by unfold root; positivity]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hk (sq_nonneg total))
    hv (by positivity) (by unfold root; positivity))
  have hh : root X (1/4) = root X (1/128)*root X (31/128) := by
    unfold root
    rw [← Real.rpow_add h0]
    norm_num
  rw [hh]
  exact le_of_eq (by ring)

theorem normalized (h : Decay) {A : ℝ} (ha : 0 < A) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |anchor X - singular X| ≤ J/(Real.log X)^A := by
  obtain ⟨C,hc,hC⟩ := Paper7Ordinary.means h ha
  obtain ⟨D,hd,hD⟩ := remainder A
  refine ⟨8*C+8+D,by positivity,?_⟩
  filter_upwards [hC,hD,ranges ha,QuarterRange.range ha] with X hm hd' hr hq
  intro he
  obtain ⟨h9,hl,_,hw,hv,hq'⟩ := hq
  obtain ⟨hs,ht,hu⟩ := hq' (cap X A) (hw.trans hv) le_rfl
  have hb := ht.trans (Nat.sqrt_le_self X)
  have hk := (CommonInputs.reduced (by omega : 1 ≤ X) hr.2.2.1 hl hc hm).1
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (show (⌊cap X A⌋₊:ℝ) ≤ X by exact_mod_cast hb) (by norm_num))
  have hx := main_term hl (by omega) (hs.trans hb) hu' hk
  rw [add_div]
  apply (abs_sub_le _ (kernelSum X X) _).trans
  rw [abs_sub_comm (kernelSum X X) (singular X)]
  exact add_le_add hx (hd' he)

end

#print axioms main_term
#print axioms remainder
#print axioms normalized
end GoldbachZfcReduction.AnchorUniform
