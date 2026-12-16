import SplitScale

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitMass
noncomputable section
open Filter Finset Real SquareScales PowerLengths PowerDensities
open CollarPower UniformTransfer

def mass (X Y : ℕ) := ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), removed X m

variable {X Y : ℕ}

theorem length (X Y : ℕ) :
    ∑ p ∈ Ioc Y X, (stop X p:ℝ) ≤ X*(1+log X) := by
  have hu : Ioc Y X ⊆ Icc 1 X := by intro p hp; simp only [mem_Ioc,mem_Icc] at hp ⊢; omega
  apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.cast_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (DivisorTail.harmonic X) (Nat.cast_nonneg X))
  rw [mul_sum]
  exact sum_le_sum fun p _ => (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le X 2))).trans
    (MertensBounds.quotient_le X p)

theorem small (hx : 1 ≤ X) (hl : 1 ≤ log X) (hy : ⌊root X (1/3)⌋₊ ≤ Y) :
    root X (1/6)*mass X Y ≤ 18*X*(log X)^2 := by
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hx)
  have hp : 0 < log X := by linarith
  have hr : 0 ≤ root X (1/6) := by unfold root; positivity
  have ht := (length X Y).trans (mul_le_mul_of_nonneg_left
    (show 1+log X ≤ 2*log X by linarith) (Nat.cast_nonneg X))
  apply le_trans _ ((mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 9*log X)).trans (le_of_eq (by ring)))
  rw [mass,mul_sum,mul_sum]
  refine sum_le_sum fun p _ => ?_
  by_cases h : Y < stop X p
  · have hv : root X (1/6) ≤ √(stop X p:ℝ) := by
      have hh : root X (1/3) ≤ (stop X p:ℝ) :=
        (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (show ⌊root X (1/3)⌋₊ + 1 ≤ stop X p from hy.trans_lt h))
      apply le_trans _ (sqrt_le_sqrt hh)
      rw [sqrt_eq_rpow,root,root,← rpow_mul hX.le]
      norm_num
    have hs : (Nat.sqrt (stop X p):ℝ) ≤ √(stop X p:ℝ) := by
      apply le_sqrt_of_sq_le
      exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (stop X p)))
    have hn : 1 ≤ √(stop X p:ℝ) :=
      (one_le_rpow (by exact_mod_cast hx : (1:ℝ) ≤ X) (by norm_num : (0:ℝ) ≤ 1/6)).trans hv
    have hu : 8*(Nat.sqrt (stop X p):ℝ) + log X ≤ 9*log X*√(stop X p:ℝ) := by
      linarith only [hs,le_mul_of_one_le_left (sqrt_nonneg (stop X p:ℝ)) hl,
        le_mul_of_one_le_right hp.le hn]
    apply (mul_le_mul_of_nonneg_left ((removed_mass hx _ _).trans hu) hr).trans
    apply (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 9*log X*√(stop X p:ℝ))).trans
    rw [mul_left_comm,mul_self_sqrt (Nat.cast_nonneg _)]
  rw [Ioc_eq_empty_of_le (le_of_not_gt h),sum_empty,mul_zero]
  positivity

theorem budget (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      root X (1/8)*(log X)^2 * mass X (cut X ε) ≤ 18*scale X A := by
  filter_upwards [absorb A,geometry,margin (4+A) (1/24) (by norm_num)] with X hx hg hm
  intro ε h0 h1
  have hp : 1 ≤ X := by linarith [hx.1]
  have hl : 0 < log X := by linarith [hx.2.1]
  have hu : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hp)
  have hh : root X (1/8)*(log X)^4*(log X)^A ≤ root X (1/6) := by
    rw [mul_assoc,show (log X)^4*(log X)^A = (log X)^(4+A) by rw [rpow_add hl];norm_cast]
    apply (mul_le_mul_of_nonneg_left (hm.trans (half_le_self (by unfold root; positivity)))
      (by unfold root; positivity : 0 ≤ root X (1/8))).trans
    unfold root
    rw [← rpow_add hu,show (1:ℝ)/8+1/24=1/6 by norm_num]
  have hs := small hp hx.2.1 (hg ε h0 h1).1
  have hz : 0 ≤ mass X (cut X ε) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => removed_pos ..
  have hv := (mul_le_mul_of_nonneg_right hh hz).trans hs
  rw [scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^2 by positivity)
  linarith only [hv]

end

#print axioms length
#print axioms small
#print axioms budget
end GoldbachZfcReduction.SplitMass
