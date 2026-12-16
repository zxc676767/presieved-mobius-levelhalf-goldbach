import PairGrid

set_option autoImplicit false
namespace GoldbachZfcReduction.TriFull
noncomputable section
open Finset Real Filter LineFlip LineMoment LineSequence LineEnergy LagShift PairEnergy
open scoped Classical

def total (X Y Z R D : ℕ) (z : Law) : ℝ :=
  ∑ r ∈ rows X Y Z D, wt r * off (size X Y Z R D r) (z r)

def diagonal (X Y Z R D : ℕ) (z : Law) : ℝ :=
  ∑ r ∈ rows X Y Z D, wt r * ∑ i ∈ range (size X Y Z R D r), z r i ^ 2

theorem square (X Y Z R D : ℕ) (z : Law) :
    PairEnergy.norm X Y Z R D z = diagonal X Y Z R D z + 2 * total X Y Z R D z := by
  rw [PairEnergy.norm,diagonal,total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [LineEnergy.expand,mul_add,mul_left_comm (wt r) 2]

theorem positive (X Y Z R D : ℕ) (z : Law) :
    0 ≤ diagonal X Y Z R D z :=
  sum_nonneg fun _ hr => mul_nonneg (wt_pos hr).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem dropped (N : ℕ) (z : ℕ → ℝ) (P : ℕ → ℕ → Prop) :
    |off N z - kept N 0 z P| ≤ off N (fun i => |z i|) - kept N 0 (fun i => |z i|) P := by
  rw [shifts,shifts,kept,kept,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun h _ => ?_
  rw [shift,shift,LagShift.slice,LagShift.slice,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  by_cases he : P h i <;> simp [he,abs_mul]

theorem compare (X Y Z R D G : ℕ) (z : Law) :
    let a : Law := fun r i => |z r i|
    |total X Y Z R D z - cross X Y Z R D G z| ≤
      total X Y Z R D a - cross X Y Z R D G a := by
  intro a
  rw [total,total,cross,cross,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun r hr => ?_
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (wt_pos hr)]
  exact mul_le_mul_of_nonneg_left (dropped ..) (wt_pos hr).le

theorem dominate (X Y Z R D G : ℕ) (z : Law) :
    let a : Law := fun r i => |z r i|
    diagonal X Y Z R D z + 2*|total X Y Z R D z - cross X Y Z R D G z| ≤
      PairEnergy.norm X Y Z R D a - 2*cross X Y Z R D G a := by
  intro a
  have hd : diagonal X Y Z R D a = diagonal X Y Z R D z := by
    simp only [diagonal,a,sq_abs]
  rw [square,hd]
  have ht := compare X Y Z R D G z
  dsimp only at ht
  unfold a
  linarith only [ht]

end

#print axioms square
#print axioms positive
#print axioms dropped
#print axioms compare
#print axioms dominate
end GoldbachZfcReduction.TriFull
