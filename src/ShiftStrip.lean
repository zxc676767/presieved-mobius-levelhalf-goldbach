import ShiftEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftStrip
noncomputable section
open Filter Finset Real DualPairs ShiftFibres DualBand ShiftEnergy DualCounting
open scoped Classical

def volume (T R : ℕ) (ε : ℕ → ℝ) :=
  ∑ z ∈ domain T, ∑ w ∈ ShiftFibres.near (domain T) (index z) R,
    ∑ X ∈ Icc 1 T, |kernel T (ε X) z X * kernel T (ε X) w X|

def far (T R : ℕ) (ε : ℕ → ℝ) :=
  ∑ X ∈ block T, ∑ z ∈ domain T, ∑ w ∈ domain T \ ShiftFibres.near (domain T) (index z) R,
    kernel T (ε X) z X * kernel T (ε X) w X

def energy (T : ℕ) (ε : ℕ → ℝ) :=
  ∑ X ∈ block T, (∑ z ∈ domain T, kernel T (ε X) z X)^2

theorem distance (T R : ℕ) (ε : ℕ → ℝ) :
    |energy T ε - far T R ε| ≤ volume T R ε := by
  unfold energy far
  simp only [sq,sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  have hh (X : ℕ) (z : Pair) :
      (∑ w ∈ domain T, kernel T (ε X) z X * kernel T (ε X) w X) -
      (∑ w ∈ domain T \ ShiftFibres.near (domain T) (index z) R,
        kernel T (ε X) z X * kernel T (ε X) w X) =
      ∑ w ∈ ShiftFibres.near (domain T) (index z) R, kernel T (ε X) z X * kernel T (ε X) w X := by
    rw [sub_eq_iff_eq_add',sum_sdiff (show ShiftFibres.near (domain T) (index z) R ⊆ domain T from filter_subset _ _)]
  simp_rw [hh]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z _ => ?_
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun w _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset (half T) T) fun _ _ _ => abs_nonneg _)

theorem bound (T R : ℕ) (ε : ℕ → ℝ) :
    volume T R ε ≤ (T:ℝ)*2*((2*R+1)*2)*budget T := by
  have h0 := VaughanDivisors.hpos T
  have hb : 0 ≤ budget T := by unfold budget; positivity
  rw [mul_assoc ((T:ℝ)*2)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show ((domain T).card:ℝ) ≤ T*2 by
    exact_mod_cast size T) (by positivity : 0 ≤ (2*(R:ℝ)+1)*2*budget T))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((ShiftFibres.near (domain T) (index z) R).card:ℝ) ≤ (2*(R:ℝ)+1)*2 by
      exact_mod_cast thin (Subset.refl (domain T)) (index z) R) hb)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun w hw => ShiftEnergy.pair hz (mem_filter.mp hw).1 ε

theorem uniform :
    ∀ᶠ T : ℕ in atTop, ∀ R : ℕ, ∀ ε : ℕ → ℝ,
      |energy T ε - far T R ε| ≤ 64*(R+1:ℝ)*T^2*(log T)^7 := by
  filter_upwards [UniformTransfer.absorb 1] with T ht
  intro R ε
  have hl : 0 < log T := by linarith [ht.2.1]
  have h : VaughanDivisors.H T ≤ 2*log T := by unfold VaughanDivisors.H; linarith [ht.2.1]
  apply (distance T R ε).trans ((bound T R ε).trans _)
  unfold budget
  have hh := pow_le_pow_left₀ (VaughanDivisors.hpos T) h 3
  have hu := mul_le_mul (by linarith : (2*(R:ℝ)+1)*2 ≤ (R+1:ℝ)*4)
    hh (pow_nonneg (VaughanDivisors.hpos T) 3) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ (T:ℝ)^2*2*(log T)^4)]

end

#print axioms distance
#print axioms bound
#print axioms uniform
end GoldbachZfcReduction.ShiftStrip
