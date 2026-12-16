import PointShift
import ProductPoint

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitEnergy
noncomputable section
open Finset Real DualPairs ShiftFibres ShiftWave DivisorTail ShiftEnergy
open scoped Classical

variable {X R : ℕ} {s : Finset Pair}

theorem square (X D : ℕ) :
    ∑ z ∈ domain X, (atom D z X)^2 ≤ 2*budget X := by
  unfold budget
  rw [← mul_assoc 2]
  apply le_trans _ (mul_le_mul_of_nonneg_right (PointShift.divisor_mass X)
    (by positivity : 0 ≤ (log X)^4))
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hv : |atom D z X| ≤ log X * (tau (X-index z) * log X) := by
    rw [atom,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
    exact mul_le_mul (log_le_log (by exact_mod_cast (mem_filter.mp hz).2.2.1.pos)
      (by exact_mod_cast second z hz)) (point (Nat.sub_le _ _) _) (abs_nonneg _) (log_natCast_nonneg _)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (le_of_eq (by ring))

theorem sparse (hl : 1 ≤ log X) (hs : s ⊆ domain X)
    (h : (s.card:ℝ) ≤ 4*X/(log X)^9) (D : ℕ) :
    ∑ z ∈ s, |atom D z X| ≤ 8*(X:ℝ)/log X := by
  have hp : 0 < log X := by linarith
  have hh : (∑ z ∈ s, |atom D z X|)^2 ≤ (s.card:ℝ)*∑ z ∈ s, (atom D z X)^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun z => |atom D z X|)
  have hu := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (square X D)
  have hb : 2*budget X ≤ 16*X*(log X)^7 := by
    have h1 := pow_le_pow_left₀ (VaughanDivisors.hpos X)
      (show VaughanDivisors.H X ≤ 2*log X by unfold VaughanDivisors.H; linarith) 3
    unfold budget
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(X:ℝ)*(log X)^4)]
  apply le_of_sq_le_sq _ (by positivity)
  apply (hh.trans (mul_le_mul h (hu.trans hb) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans
  exact le_of_eq (by field_simp; ring)

theorem ends (hs : s ⊆ domain X)
    (h : ∀ z ∈ s, index z ≤ R ∨ X-index z ≤ R) (hu : ∀ z ∈ s, index z < X) :
    s.card ≤ 4*R := by
  have hv : ∀ z ∈ s, index z ∈ Icc 1 R ∪ Ico (X-R) X := by
    intro z hz
    have hp := (mem_Icc.mp (extent (hs hz)).1).1
    rw [mem_union,mem_Icc,mem_Ico]
    specialize h z hz
    specialize hu z hz
    omega
  apply (count hs hv).trans
  have hb := card_union_le (Icc 1 R) (Ico (X-R) X)
  rw [Nat.card_Icc,Nat.card_Ico] at hb
  omega

end

#print axioms square
#print axioms sparse
#print axioms ends
end GoldbachZfcReduction.SplitEnergy
