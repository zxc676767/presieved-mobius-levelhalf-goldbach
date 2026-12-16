import MovingCompare

set_option autoImplicit false
namespace GoldbachZfcReduction.MovingScale
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias MovingMoment WeightedPan

def index (A : ℝ) := A+1+8
def power (A : ℝ) := A+2+2*index A
def level (X : ℕ) (A : ℝ) := ConductorTail.cutoff X (A+1)
def K := 18*VaughanMoment.C+1

theorem levels {X : ℕ} {A : ℝ} (ha : 0 < A) (hl : 1 ≤ Real.log X) :
    1 ≤ level X A ∧ (level X A:ℝ) ≤ (Real.log X)^(index A) := by
  have hr : 1 ≤ (Real.log X)^index A := Real.one_le_rpow hl (by unfold index; linarith)
  exact ⟨Nat.le_floor (by rw [Nat.cast_one]; exact hr),Nat.floor_le (zero_le_one.trans hr)⟩

theorem size {X R : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X) (hc : 0 ≤ C)
    (hr : (R:ℝ) ≤ (Real.log X)^(index A)) :
    (X:ℝ)*MovingRows.charge X R (C/(Real.log X)^(power A)) ≤ 2*C*scale X A := by
  have hp : 0 < Real.log X := by linarith
  rw [MovingRows.charge]
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hp.le) (by positivity : 0 ≤ C/(Real.log X)^(power A)))
      (by norm_num : (0:ℝ) ≤ 2)) hp.le) (Nat.cast_nonneg X)).trans
  rw [power,two_mul (index A),Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_two,scale]
  exact le_of_eq (by field_simp; ring)

theorem room {X Y R : ℕ} {A : ℝ} (hl : 1 ≤ Real.log X)
    (hr : (R:ℝ) ≤ (Real.log X)^(index A))
    (hm : (start X:ℝ)^2*(Real.log X)^(A+1+4*index A+1) ≤ 4*Y) :
    (threshold X R:ℝ)^2*(R:ℝ)^2*(Real.log X)^2*(Real.log X)^A ≤ 4*Y := by
  have hp : 0 < Real.log X := by linarith
  have hr4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr 4
  have he : (Real.log X)^(A+1+4*index A+1) =
      (Real.log X)^A * (Real.log X)^2 * ((Real.log X)^(index A))^4 := by
    rw [show A+1+4*index A+1=A+2+index A*(↑(4:ℕ):ℝ) by push_cast;ring,
      Real.rpow_add hp,Real.rpow_add hp,Real.rpow_two,Real.rpow_mul hp.le,
      Real.rpow_natCast]
  rw [he] at hm
  rw [threshold,Nat.cast_mul]
  apply le_trans _ hm
  linarith only [mul_le_mul_of_nonneg_left hr4
    (by positivity : 0 ≤ (start X:ℝ)^2*(Real.log X)^2*(Real.log X)^A)]

theorem inside {X R Y : ℕ} {A : ℝ} (ha : 0 < A) (hl : 1 ≤ Real.log X)
    (hr : 1 ≤ R) (hy : 4 ≤ Y)
    (hm : (threshold X R:ℝ)^2*(R:ℝ)^2*(Real.log X)^2*(Real.log X)^A ≤ 4*Y) :
    threshold X R ≤ Y := by
  have h1 := one_le_pow₀ (show (1:ℝ) ≤ R by exact_mod_cast hr) (n:=2)
  have h2 := one_le_pow₀ hl (n:=2)
  have ht := Real.one_le_rpow hl ha.le
  have hc : (threshold X R:ℝ)^2 ≤ 4*Y := by
    apply le_trans _ hm
    rw [mul_assoc,mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le h2 ht))
  have h4 : (4:ℝ) ≤ Y := by exact_mod_cast hy
  have hz : (threshold X R:ℝ) ≤ Y := by nlinarith
  exact_mod_cast hz

theorem border {X R Y : ℕ} {A : ℝ} (hl : 1 ≤ Real.log X)
    (hm : (threshold X R:ℝ)^2*(R:ℝ)^2*(Real.log X)^2*(Real.log X)^A ≤ 4*Y) :
    (threshold X R:ℝ)*dual X Y*MovingRows.cost X R ≤ 4*scale X A := by
  have hp : 0 < Real.log X := by linarith
  have hh : (Y:ℝ)*dual X Y ≤ X := by
    exact_mod_cast (Nat.mul_le_mul_right (dual X Y) (Nat.le_succ Y)).trans
      ((Nat.mul_div_le (X-2) (Y+1)).trans (Nat.sub_le X 2))
  rw [MovingRows.cost,scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (dual X Y))]

theorem errors {X Y : ℕ} {A : ℝ} (hl : 1 ≤ Real.log X) (hy : Y ≤ Nat.sqrt X)
    (hc : minorCost X ≤ scale X A)
    (ht : (∑ d ∈ Icc 1 Y, excess X (level X A) d) ≤ K * scale X (A+1)) :
    ProgressionBridge.cost X Y (excess X (level X A)) ≤ (2*K+1)*scale X A := by
  have hf : (∑ d ∈ Icc 2 Y, excess X (level X A) d) ≤ K * scale X (A+1) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
      fun _ _ _ => excess_pos ..) ht
  have hp : 0 < Real.log X := by linarith
  have hs : (Y:ℝ) ≤ (Nat.sqrt X:ℝ) := by exact_mod_cast hy
  have hsmall : 2*(Y:ℝ)*(Real.log X)^2 ≤ scale X A := by
    apply le_trans _ hc
    unfold minorCost
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) Y]) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*Real.log X)
  have he : 2*Real.log X * (K * scale X (A+1)) = 2*K*scale X A := by
    unfold scale
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp [hp.ne',(Real.rpow_pos_of_pos hp A).ne']
    ring
  rw [he] at hmain
  rw [ProgressionBridge.cost,add_mul,one_mul]
  exact add_le_add hmain hsmall

end

#print axioms levels
#print axioms size
#print axioms room
#print axioms inside
#print axioms border
#print axioms errors
end GoldbachZfcReduction.MovingScale
