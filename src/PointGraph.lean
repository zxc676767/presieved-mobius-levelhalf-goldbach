import PointShift

set_option autoImplicit false
namespace GoldbachZfcReduction.PointGraph
noncomputable section
open Filter Finset Real DualPairs ShiftFibres PointShift ShiftEnergy SquareScales UniformTransfer
open scoped Classical

def localMass (T R : ℕ) (ε : ℝ) :=
    ∑ z ∈ domain T, ∑ w ∈ group T R z, |term T ε z * term T ε w|

def remainder (T R : ℕ) (ε : ℝ) :=
    ∑ z ∈ domain T, ∑ w ∈ domain T \ group T R z, term T ε z * term T ε w

def width (T : ℕ) (A : ℝ) := ⌊scale T (A+7)⌋₊

theorem reverse (T R : ℕ) (f : Pair → ℝ) :
    (∑ z ∈ domain T, ∑ w ∈ group T R z, f w) =
    ∑ z ∈ domain T, ∑ _w ∈ group T R z, f z := by
  simp only [group,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
  simp only [PointShift.symmetry R z w]

theorem local_bound (T R : ℕ) (ε K : ℝ)
    (hk : 0 ≤ K) (h : ∀ z ∈ domain T, ((group T R z).card:ℝ) ≤ K) :
    localMass T R ε ≤ K*(2*budget T) := by
  have he (z w : Pair) :
      |term T ε z * term T ε w| ≤ ((term T ε z)^2 + (term T ε w)^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (term T ε z+term T ε w),
      sq_nonneg (term T ε z-term T ε w)]
  apply (sum_le_sum (fun z _ => sum_le_sum (fun w _ => he z w))).trans
  simp only [← sum_div,sum_add_distrib]
  rw [reverse T R (fun w => (term T ε w)^2),add_self_div_two]
  apply le_trans _ (mul_le_mul_of_nonneg_left (PointShift.square T ε) hk)
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h z hz) (sq_nonneg _)

theorem difference (T R : ℕ) (ε : ℝ) :
    |(ShiftBridge.bare T ε T)^2 - remainder T R ε| ≤ localMass T R ε := by
  rw [← PointShift.sum_eq,sq,sum_mul,remainder,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z _ => ?_
  rw [mul_sum,← sum_sdiff (show group T R z ⊆ domain T from filter_subset _ _),
    add_sub_cancel_left]
  exact abs_sum_le_sum_abs _ _

theorem small (A : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ,
      localMass T (width T A) ε ≤ 256*(T:ℝ)^2/(log T)^A := by
  filter_upwards [absorb A,margin (A+7) (1/4) (by norm_num)] with T ht hm
  intro ε
  have hl : 0 < log T := by linarith [ht.2.1]
  have hp : 1 ≤ (T:ℝ) := by exact_mod_cast (by linarith [ht.1] : 1 ≤ T)
  have hr : 0 < root T (1/4) := by unfold root; positivity
  have hu : (log T)^(A+7) ≤ root T (1/4) := hm.trans (half_le_self hr.le)
  have hs : 1 ≤ scale T (A+7) := by
    rw [scale,le_div_iff₀ (by positivity),one_mul]
    exact hu.trans (rpow_le_self_of_one_le hp (by norm_num))
  have hR : (width T A:ℝ) ≤ scale T (A+7) := Nat.floor_le (by linarith)
  have hv : 8*T/root T (1/4) ≤ 8*scale T (A+7) := by
    rw [scale,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hu) (by norm_num)
  have he (z : Pair) (hz : z ∈ domain T) : ((group T (width T A) z).card:ℝ) ≤ 16*scale T (A+7) :=
    (degree hl _ hz).trans (by linarith)
  apply (local_bound _ _ _ _ (by positivity) he).trans
  have hh : VaughanDivisors.H T ≤ 2*log T := by unfold VaughanDivisors.H; linarith [ht.2.1]
  unfold budget
  apply le_trans (b:=16*scale T (A+7) * (2*(T*(2*log T)^3*(log T)^4)))
  · have := VaughanDivisors.hpos T
    gcongr
  rw [scale,rpow_add hl,show (log T)^(7:ℝ) = (log T)^7 by norm_cast]
  exact le_of_eq (by field_simp; ring)

end

#print axioms reverse
#print axioms local_bound
#print axioms difference
#print axioms small
end GoldbachZfcReduction.PointGraph
