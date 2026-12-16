import LineMoment
import LineBudget

set_option autoImplicit false
namespace GoldbachZfcReduction.LineDiagonal
noncomputable section
open Finset Real Filter LineFlip LineMoment LineSequence LineCounts DivisorTail SplitScale SplitGap RoughLevels WeightedPan
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def diag (X Y Z R D U : ℕ) :=
  ∑ r ∈ rows X Y Z D, wt r * ∑ j ∈ range (size X Y Z R D r),
    term X Y Z R D (err U) r j ^ 2

variable {X Y Z R D U : ℕ} {r : ℕ × ℕ}

theorem factor {x w n k t L H : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (ht : 1 ≤ t) (hl : 1 ≤ L) (hh : H ≤ 2*L) (hh0 : 0 ≤ H)
    (h1 : w*n ≤ 2*x) (h2 : w*k ≤ x) :
    w*(8*k*L^4*(n+(n*(t*H)+k))) ≤ 56*x*k*L^5*t := by
  have ht0 : 0 ≤ t := by linarith
  have h3 := (mul_le_mul_of_nonneg_right h1 (mul_nonneg ht0 hh0)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ht0) (by positivity : 0 ≤ 2*x))
  have h4 : x ≤ x*t*L := by
    exact (le_mul_of_one_le_right hx ht).trans (le_mul_of_one_le_right (by positivity) hl)
  have he : w*(n+(n*(t*H)+k)) ≤ 7*x*t*L := by linarith only [h1,h2,h3,h4]
  rw [mul_left_comm w]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8*k*L^4)).trans (le_of_eq (by ring))

theorem row (hr : r ∈ rows X Y Z D) (hl : 1 ≤ log X) (hu : 1 ≤ U)
    (hx : U ≤ X) (hs : r.1*r.2*U ≤ X) (R : ℕ) :
    wt r * (∑ j ∈ range (size X Y Z R D r), term X Y Z R D (err U) r j ^ 2) ≤
      56*X*U*(log X)^5*tau r.2 := by
  have hw := (wt_pos hr).le
  have ht := GcdSavings.tau_one (mem_Icc.mp (data hr).2.1).1
  have hh : 1+log U ≤ 2*log X := by
    have hlo := log_le_log (by exact_mod_cast (show 0 < U from hu)) (Nat.cast_le.mpr hx)
    linarith
  have h1 : wt r * (size X Y Z R D r:ℝ) ≤ 2*X := by
    have hv := (Nat.le_mul_of_pos_right (r.1*r.2) hu).trans hs
    unfold wt
    exact_mod_cast (show r.1*r.2*size X Y Z R D r ≤ 2*X by have := span hr R;omega)
  have h2 : wt r * (U:ℝ) ≤ X := by unfold wt;exact_mod_cast hs
  apply le_trans _ (factor (Nat.cast_nonneg _) (Nat.cast_nonneg _) ht hl hh
    (VaughanDivisors.hpos U) h1 h2)
  apply mul_le_mul_of_nonneg_left _ hw
  apply (sum_le_sum fun j hj => LineMoment.square hr (mem_range.mp hj) hu hx).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (counting hr R U)) (by positivity)

theorem total : ∀ᶠ X : ℕ in atTop, ∀ Y R : ℕ,
    diag X Y (pivot X) R (limit X 1) (K X) * K X ≤ 112*(X:ℝ)^2*(log X)^16 := by
  filter_upwards [LineBudget.window] with X hw
  obtain ⟨hl,hk,hx,hv,hs⟩ := hw
  have hp : 0 < log X := by linarith
  intro Y R
  unfold diag
  apply le_trans (mul_le_mul_of_nonneg_right
    (sum_le_sum fun r hr => row hr hl hk hx (hs Y r hr) R) (Nat.cast_nonneg _))
  rw [← mul_sum]
  have ht := LineBudget.count_tau hl Y (pivot X) (limit X 1)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ 56*(X:ℝ)*(K X:ℝ)*(log X)^5)) (Nat.cast_nonneg (α:=ℝ) (K X))).trans
  convert mul_le_mul_of_nonneg_left hv (show 0 ≤ 112*(X:ℝ)*(log X)^6 by positivity) using 1 <;> ring

end

#print axioms factor
#print axioms row
#print axioms total
end GoldbachZfcReduction.LineDiagonal
