import ShiftFibres
import VaughanDivisors

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftEnergy
noncomputable section
open Finset Real DualPairs ShiftFibres DualBand RoughTail QuarterRange DivisorTail
open scoped Classical

def budget (T : ℕ) := (T:ℝ) * VaughanDivisors.H T ^ 3 * (log T)^4

theorem point {T n : ℕ} (ht : n ≤ T) (D : ℕ) :
    |highPart n D| ≤ tau n * log T := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d ∈ n.divisors.filter (fun d => D < d), log T)
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨h,h'⟩ := Nat.mem_divisors.mp (mem_filter.mp hd).1
    exact BadModulus.weight_bound (Nat.pos_of_dvd_of_pos h (by omega))
      ((Nat.le_of_dvd (by omega) h).trans ht)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (log_natCast_nonneg _)

theorem translated (T a : ℕ) :
    ∑ X ∈ Icc 1 T, tau (X-a)^2 ≤ T * VaughanDivisors.H T ^ 3 := by
  let s := (Icc 1 T).filter fun X => a < X
  have hsub : s.image (fun X => X-a) ⊆ Icc 1 T := by
    intro n hn
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨ht,ha⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by omega,(Nat.sub_le X a).trans (mem_Icc.mp ht).2⟩
  have hinj : Set.InjOn (fun X => X-a) s := by
    intro X hx Y hy he
    have ha := (mem_filter.mp hx).2
    have hb := (mem_filter.mp hy).2
    dsimp only at he
    omega
  apply le_trans _ (VaughanDivisors.square T)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image hinj]
  apply le_of_eq
  symm
  refine sum_subset (filter_subset _ _) fun X hx hh => ?_
  have hs : X ≤ a := not_lt.mp fun h => hh (mem_filter.mpr ⟨hx,h⟩)
  simp [Nat.sub_eq_zero_of_le hs,tau]

theorem bound {T : ℕ} {z : Pair} (hz : z ∈ domain T) (ε : ℕ → ℝ) :
    ∑ X ∈ Icc 1 T, (kernel T (ε X) z X)^2 ≤ budget T := by
  unfold budget
  apply le_trans _ (mul_le_mul_of_nonneg_right (translated T (index z)) (by positivity :
    0 ≤ (log T)^4))
  rw [sum_mul]
  refine sum_le_sum fun X hx => ?_
  have hT := (mem_Icc.mp hx).2
  have ht : 0 ≤ tau (X-index z) := by unfold tau; positivity
  have hl := log_natCast_nonneg T
  have hu : |kernel T (ε X) z X| ≤ tau (X-index z)*log T*log T := by
    unfold kernel DualTranslate.entry DualSwitch.signed
    split_ifs <;> try (simp only [zero_mul,abs_zero]; positivity)
    rw [abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
    exact mul_le_mul (point ((Nat.sub_le _ (index z)).trans hT) _)
      (log_le_log (by exact_mod_cast (mem_filter.mp hz).2.2.1.pos)
        (by exact_mod_cast second z hz)) (log_natCast_nonneg _) (by positivity)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans (le_of_eq (by ring))

theorem pair {T : ℕ} {z w : Pair} (hz : z ∈ domain T) (hw : w ∈ domain T) (ε : ℕ → ℝ) :
    ∑ X ∈ Icc 1 T, |kernel T (ε X) z X * kernel T (ε X) w X| ≤ budget T := by
  have h (a b : ℝ) : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b)]
  apply (sum_le_sum (fun X _ => h (kernel T (ε X) z X) (kernel T (ε X) w X))).trans
  rw [← sum_div,sum_add_distrib]
  linarith only [bound hz ε,bound hw ε]

end

#print axioms point
#print axioms translated
#print axioms bound
#print axioms pair
end GoldbachZfcReduction.ShiftEnergy
