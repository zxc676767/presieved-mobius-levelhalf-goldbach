import ConductorAnchor

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorSum
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias SquareMain Paper7Series ConductorMain

open MovingScale (index)
def loss (A : ℝ) := A+1+2*index A

theorem size {X R : ℕ} {A H : ℝ} (hl : 1 ≤ Real.log X) (hh : 0 ≤ H)
    (hr : (R:ℝ) ≤ (Real.log X)^(index A))
    (hu : ∀ r ∈ Icc 1 R, |finiteValue X r - singular (r*X)| ≤ H/(Real.log X)^loss A) :
    |model X R X - main X R| ≤ H * scale X A := by
  have hp : 0 < Real.log X := by linarith
  rw [identity,main,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ ((R:ℝ)*(X*Real.log X)*(H/(Real.log X)^loss A)) ?_).trans
  · rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,← mul_assoc,← sq]
    have hq := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
      (by positivity : 0 ≤ X*Real.log X)) (by positivity : 0 ≤ H/(Real.log X)^loss A)).trans
    rw [scale,loss,two_mul (index A),Real.rpow_add hp,Real.rpow_add hp,
      Real.rpow_one,Real.rpow_add hp]
    exact le_of_eq (by field_simp; ring)
  · intro r h
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (part_bound h) (hu r h) (abs_nonneg _) (by positivity)

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |Paper7Moving.commonValue X A - main X (MovingScale.level X A)| ≤ H * scale X A := by
  obtain ⟨H,hh,hH⟩ := ConductorAnchor.uniform (A:=loss A)
    (by unfold loss index; linarith)
  refine ⟨H,hh,?_⟩
  filter_upwards [absorb A,margin (index A*3) 1 (by norm_num),hH] with X hx hm h
  intro he
  have hl := hx.2.1
  have hp : 0 < Real.log X := by linarith
  have hr := (MovingScale.levels ha hl).2
  apply size hl hh hr
  intro r h1
  apply h he r (mem_Icc.mp h1).1
  have h2 : (r:ℝ) ≤ (Real.log X)^index A :=
    le_trans (by exact_mod_cast (mem_Icc.mp h1).2) hr
  have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
  rw [root,Real.rpow_one,Real.rpow_mul hp.le,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hm
  have hv : (r:ℝ)^3 ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) X]
  exact_mod_cast hv

end

#print axioms size
#print axioms uniform
end GoldbachZfcReduction.ConductorSum
