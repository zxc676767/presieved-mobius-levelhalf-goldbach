import DeletionLoss

/- A corrected uniform statement. The pair count is an explicit part of
   the deleted mass. This is independent of the signed lower-bound criterion. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7MassRepair
noncomputable section
open Filter Paper7Cut ModThree UniformTransfer PrefixPNT Paper7Ordinary DeletionObstruction

def Corrected : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
    |kept X - ((X:ℝ) - R X / Real.log X)| ≤ K*scale X 1

theorem finite {X : ℕ} {C : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hc : 0 ≤ C) (hm : minorCost X ≤ X) (h : ∀ i ≤ X, |err i| ≤ C*scale X 1) :
    |kept X - ((X:ℝ) - R X / Real.log X)| ≤ (3*C+3)*scale X 1 := by
  have hp : 0 < Real.log X := by linarith
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have lg := Real.log_le_sub_one_of_pos hx'
  have hloss := loss hx
  have hu := (abs_le.mp (h X le_rfl)).2
  have hlow := (abs_le.mp (h (X-1) (Nat.sub_le _ _))).1
  rw [err] at hu hlow
  rw [Nat.cast_sub hx,Nat.cast_one] at hlow
  have ht := DeletionLoss.total hx h
  have he : C*scale X 1 * Real.log X = C*X := by
    rw [scale,Real.rpow_one,mul_assoc,div_mul_cancel₀ _ hp.ne']
  have hb := mul_le_mul_of_nonneg_right hu hp.le
  have ha := mul_le_mul_of_nonneg_right hlow hp.le
  have hv := mul_nonneg hc hx'.le
  have hf := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt X)) (sq_nonneg (Real.log X))
  have hd : R X / Real.log X * Real.log X = R X := div_mul_cancel₀ _ hp.ne'
  unfold minorCost at hm
  rw [scale,Real.rpow_one,← mul_div_assoc,le_div_iff₀ hp]
  rw [show ∀ v : ℝ, |v| * Real.log X = |v * Real.log X| by
    intro v; rw [abs_mul,abs_of_pos hp]]
  apply abs_le.mpr
  constructor <;> linarith only [lg,hloss,ht,he,hb,ha,hv,hf,hm,hd,hx']

theorem corrected (hp : PNT) : Corrected := by
  obtain ⟨C,hc,h⟩ := ReflectedLog.uniform hp
  refine ⟨3*C+3,by positivity,?_⟩
  filter_upwards [h,absorb 0] with X hX ht
  obtain ⟨h9,hl,hm⟩ := ht
  rw [scale,Real.rpow_zero,div_one] at hm
  exact finite (by omega) hl hc hm hX

theorem audit (hp : Progressions) : Corrected ∧ ¬ Printed ∧
    (∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ X ≥ N, Even X ∧ kept X < (X:ℝ)-C*scale X 1) :=
  ⟨corrected (all_prefixes hp),conflict hp,failures hp⟩

end

#print axioms finite
#print axioms corrected
#print axioms audit
end GoldbachZfcReduction.Paper7MassRepair
