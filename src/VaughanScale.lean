import VaughanFinite

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanScale
noncomputable section
open Real VaughanFinite VaughanReduction VaughanPolya

def cutoff (X : ℕ) := ⌊(X:ℝ)^((1:ℝ)/8)⌋₊

theorem root_bounds {X : ℕ} (hx : 1 ≤ X) :
    1 ≤ cutoff X ∧ cutoff X ^ 8 ≤ X ∧
      (X:ℝ)^((1:ℝ)/8) < (cutoff X:ℝ) + 1 := by
  have hpos : (1:ℝ) ≤ X := by exact_mod_cast hx
  have he := Real.one_le_rpow hpos (by norm_num : (0:ℝ) ≤ 1/8)
  refine ⟨Nat.le_floor (by simpa using he),?_,Nat.lt_floor_add_one _⟩
  have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ cutoff X)
    (Nat.floor_le (zero_le_one.trans he)) 8
  rw [← Real.rpow_mul_natCast (by positivity)] at hh
  norm_num at hh
  exact_mod_cast hh

theorem absorb {X Q D : ℕ} (hl : 1 ≤ log X) (hq : 0 < Q) (hu : (Q:ℝ) ≤ √X)
    (hd : 1 ≤ D) (hx : D^8 ≤ X) :
    shortCost Q X D D ≤ X*log X + 10*√X*(Q:ℝ)^2*(log X)^2 := by
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  have h2 : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have h3 : (D:ℝ)^4 ≤ √X := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul]; exact_mod_cast hx)
  have h4 : (D:ℝ)^2 * √Q ≤ √X := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul]
    exact (mul_le_mul h3 hu (by positivity) (sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).le
  have h5 : (D:ℝ) ≤ √X := (le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)).trans h3
  have h6 : √X ≤ (X:ℝ) := by
    have hh := h2.trans hu
    exact (le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0)).trans (sq_sqrt (Nat.cast_nonneg _)).le
  have hh : 2 + log Q ≤ 3*log X := by
    linarith [Real.log_le_log (zero_lt_one.trans_le h2) (hu.trans h6)]
  have hL := Real.log_natCast_nonneg X
  have ha : (D:ℝ)*log X ≤ √X*(log X)^2 :=
    mul_le_mul h5 (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)) hL (sqrt_nonneg _)
  have hb : (2*(D:ℝ)+D*D) * log X * pv Q ≤ 9*√X*(log X)^2 := by
    calc
      _ ≤ (3*(D:ℝ)^2) * log X * (3*log X * √Q) := by
        have hq' := log_natCast_nonneg Q
        unfold pv
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hL)
          (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)) (by positivity) (by positivity)
      _ = 9*((D:ℝ)^2*√Q)*(log X)^2 := by ring
      _ ≤ _ := by gcongr
  unfold shortCost
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (sq_nonneg (Q:ℝ))).trans
    (by apply le_of_eq; ring)

/-- For the BV range the two short terms fit the Q²√X cost with two logarithms. -/
theorem mean {X Q : ℕ} (hx : 1 ≤ X) (hl : 1 ≤ log X) (hq : 0 < Q) (hu : (Q:ℝ) ≤ √X) :
    BVMean.T X Q ≤ X*log X + 10*√X*(Q:ℝ)^2*(log X)^2 +
      tail Q X (cutoff X) (cutoff X) := by
  obtain ⟨hd,he,_⟩ := root_bounds hx
  exact (reduce hq X _ _).trans (add_le_add (absorb hl hq hu hd he) le_rfl)

end

#print axioms root_bounds
#print axioms absorb
#print axioms mean
end GoldbachZfcReduction.VaughanScale
