import GoldbachZfcReduction.CrossRatioDispersionAndShortInterval
import GoldbachZfcReduction.UniversalZeroCone
import Mathlib.Analysis.SpecialFunctions.Exp
import GoldbachZfcReduction.SignedRoughSieve

/- Paper 7, eq:dubner-laplace-square. The coefficients here are the actual
   integer Moebius function. The two zero endpoints allow sums over all naturals. -/
set_option autoImplicit false
open Finset ArithmeticFunction
namespace GoldbachZfcReduction.Paper7Laplace
noncomputable section

def twin (n : ℕ) : ℝ := (moebius n : ℝ) * (moebius (n+2) : ℝ)

def dubner (X : ℕ) : ℝ :=
  ∑ n ∈ range (X+1), twin n * twin (X-n)

theorem four_zero (m : ℕ) (h : 4 ∣ m) : moebius m = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hs
  exact (Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two) h

theorem odd_zero (k : ℕ) : dubner (2*k+1) = 0 := by
  apply sum_eq_zero
  intro n hn
  have h := dubner_four_tuple_odd_target_eq_zero (fun i => moebius i) four_zero k n
    (Nat.le_of_lt_succ (mem_range.mp hn))
  unfold twin
  exact_mod_cast h

theorem twin_bound (n : ℕ) : |twin n| ≤ 1 := by
  have h : ∀ i : ℕ, |(moebius i : ℝ)| ≤ 1 := by
    intro i
    exact_mod_cast (abs_moebius_le_one (n := i))
  unfold twin
  rw [abs_mul]
  exact (mul_le_mul (h n) (h (n+2)) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem summable_twin {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => ‖Real.exp (-(n:ℝ)/X) * twin n‖) := by
  have he : Real.exp (-1/X) < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (by norm_num) hX)
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le he
  apply Summable.of_norm_bounded _ hs
  intro n
  rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul, show (n:ℝ)*(-1/X) = -(n:ℝ)/X by ring]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (twin_bound n)

theorem endpoint_free (X : ℕ) :
    dubner X = ∑ n ∈ Ioo 0 X, twin n * twin (X-n) := by
  symm
  refine sum_subset (fun n hn => mem_range.mpr (by have := mem_Ioo.mp hn; omega)) ?_
  intro n hn hnot
  rw [mem_range] at hn
  rw [mem_Ioo] at hnot
  have hz : twin 0 = 0 := by simp [twin]
  rcases (show n = 0 ∨ n = X by omega) with h|h
  · rw [h,hz,zero_mul]
  · rw [h,Nat.sub_self,hz,mul_zero]

theorem laplace_square {X : ℝ} (hX : 0 < X) :
    (∑' k : ℕ, if 2 ∣ k ∧ 2 ≤ k then Real.exp (-(k:ℝ)/X) * dubner k else 0) =
    (∑' n : ℕ, Real.exp (-(n:ℝ)/X) * twin n)^2 := by
  let f := fun n : ℕ => Real.exp (-(n:ℝ)/X) * twin n
  have hs : Summable (fun i => ‖f i‖) := summable_twin hX
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (f:=f) (g:=f) hs hs]
  apply tsum_congr
  intro k
  have hrow : (∑ i ∈ range (k+1), f i * f (k-i)) =
      Real.exp (-(k:ℝ)/X) * dubner k := by
    unfold dubner
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have he : Real.exp (-(i:ℝ)/X) * Real.exp (-((k-i:ℕ):ℝ)/X) =
        Real.exp (-(k:ℝ)/X) := by
      rw [← Real.exp_add, Nat.cast_sub hi']
      congr 1
      ring
    dsimp [f]
    rw [mul_mul_mul_comm, he]
  rw [hrow]
  split
  · rfl
  · rename_i hn
    rcases (show k = 0 ∨ k = 2*(k/2)+1 by omega) with h|h
    · rw [h, endpoint_free]; simp
    · have he : dubner k = 0 := by
        calc
          _ = dubner (2*(k/2)+1) := congrArg dubner h
          _ = 0 := odd_zero _
      rw [he,mul_zero]

end
#print axioms four_zero
#print axioms odd_zero
#print axioms twin_bound
#print axioms summable_twin
#print axioms endpoint_free
#print axioms laplace_square
end GoldbachZfcReduction.Paper7Laplace
