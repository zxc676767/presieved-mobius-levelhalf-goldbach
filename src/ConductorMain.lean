import Paper7Moving

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorMain
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias SquareMain Paper7Series

def finiteValue (X r : ℕ) :=
  -(moment (coeff (r*X) 1) (X/r) + partialSum (coeff (r*X) 1) (X/r) * Real.log r)

def part (X r : ℕ) := bias X (X-2) r * coeff X 1 r

def main (X R : ℕ) := ∑ r ∈ Icc 1 R, part X r * singular (r*X)

def secondary (X R : ℕ) := ∑ r ∈ Icc 2 R, part X r * singular (r*X)

theorem factor (X j r : ℕ) :
    coeff X 1 (j*r) = coeff X 1 r * coeff (r*X) 1 j := by
  rw [BiasKernel.product]
  simp only [coeff,mul_one,one_mul]

theorem one_row {X r : ℕ} (hr : 1 ≤ r) :
    (∑ d ∈ Icc 1 X, if r ∣ d then weight d * localFactor X d else 0) =
    coeff X 1 r * finiteValue X r := by
  rw [← sum_filter,DivisorTail.multiples 0 X hr,Nat.zero_div,zero_add,Nat.Ico_succ_right]
  simp only [finiteValue,moment,partialSum,sum_mul,← sum_add_distrib,mul_neg,mul_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h1 : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  have h2 : (0:ℝ) < r := by exact_mod_cast hr
  have he : weight (j*r)*localFactor X (j*r) = -coeff X 1 (j*r)*Real.log (j*r:ℕ) := by
    rw [weight,coeff,one_mul]; ring
  rw [he,factor,Nat.cast_mul,Real.log_mul h1.ne' h2.ne']
  ring

theorem identity (X R : ℕ) :
    model X R X = ∑ r ∈ Icc 1 R, part X r * finiteValue X r := by
  unfold model ConductorBias.low
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [part,mul_assoc,← one_row (mem_Icc.mp hr).1,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> ring

theorem principal {X R : ℕ} (hr : 1 ≤ R) :
    main X R = bias X (X-2) 1 * singular X + secondary X R := by
  have hi : Icc 1 R = insert 1 (Icc 2 R) := by
    ext i
    simp only [mem_insert,mem_Icc]; omega
  rw [main,hi,sum_insert (by simp),secondary]
  simp [part,coeff,localFactor]

theorem part_bound {X R r : ℕ} (hr : r ∈ Icc 1 R) :
    |part X r| ≤ R * ((X:ℝ) * Real.log X) := by
  have hl := Real.log_natCast_nonneg X
  rw [part,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (BiasKernel.bound X 1 (mem_Icc.mp hr).1)).trans
  apply (bias_bound (mem_Icc.mp hr).1 (Nat.sub_le _ _)).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hr).2) (by positivity)

end

#print axioms factor
#print axioms one_row
#print axioms identity
#print axioms principal
#print axioms part_bound
end GoldbachZfcReduction.ConductorMain
