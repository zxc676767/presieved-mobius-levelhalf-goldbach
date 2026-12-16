import DualOdd

set_option autoImplicit false
namespace GoldbachZfcReduction.DualAbel
noncomputable section
open Finset Real Paper7Cut DualOdd

def slope (d : ℕ) := (d:ℝ) * log d
def w (d : ℕ) := if Odd d then weight d else 0
def rem (D n : ℕ) := (∑ d ∈ Ioc D n, w d) + oddSum n * slope n

theorem monotone_step {d : ℕ} (hd : 1 ≤ d) : slope d ≤ slope (d+1) := by
  have hh : (d:ℝ) ≤ (↑(d+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ d
  exact mul_le_mul hh (log_le_log (by exact_mod_cast hd) hh) (log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem recover {d : ℕ} (hd : 1 ≤ d) : w d = -(coeff d * slope d) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  unfold w coeff
  split
  · rw [slope,weight,MertensIdentity.mu,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  · ring

theorem shift {D n : ℕ} (h : D ≤ n) :
    rem D (n+1) = rem D n + oddSum n * (slope (n+1)-slope n) := by
  simp only [rem,oddSum,sum_Ioc_succ_top h,sum_Icc_succ_top (Nat.succ_pos n),recover (Nat.succ_pos n)]
  ring

theorem bound {D n : ℕ} {B : ℝ} (hd : 1 ≤ D) (h : D ≤ n)
    (hw : ∀ u : ℕ, D ≤ u → |oddSum u| ≤ B) :
    |∑ d ∈ Ioc D n, w d| ≤ 2*B*slope n := by
  have ht (u : ℕ) (hu : D ≤ u) : |oddSum u * slope u| ≤ B * slope u := by
    have hl : 0 ≤ slope u := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (hw u hu) hl
  have hh : |rem D n| ≤ B * slope n := by
    induction n,h using Nat.le_induction with
    | base => simpa [rem] using ht D le_rfl
    | succ n hn ih =>
      have hv := sub_nonneg.mpr (monotone_step (hd.trans hn))
      rw [shift hn]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hv]
      exact (add_le_add ih (mul_le_mul_of_nonneg_right (hw n hn) hv)).trans (le_of_eq (by ring))
  have he := abs_sub (rem D n) (oddSum n * slope n)
  rw [rem,add_sub_cancel_right] at he
  exact he.trans ((add_le_add hh (ht n h)).trans (le_of_eq (by ring)))

theorem all {D T : ℕ} {B : ℝ} (hd : 1 ≤ D) (hb : 0 ≤ B)
    (hw : ∀ u : ℕ, D ≤ u → |oddSum u| ≤ B) {n : ℕ} (hn : n ≤ T) :
    |∑ d ∈ Ioc D n, w d| ≤ 2*B*n*log T := by
  by_cases h : D ≤ n
  · apply (bound hd h hw).trans
    rw [slope,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast hd.trans h)
      (by exact_mod_cast hn)) (by positivity)
  rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty,abs_zero]
  exact mul_nonneg (by positivity) (log_natCast_nonneg _)

end

#print axioms monotone_step
#print axioms recover
#print axioms shift
#print axioms bound
#print axioms all
end GoldbachZfcReduction.DualAbel
