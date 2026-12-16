import MertensBounds

/- A finite recurrence. The column and the drift use the same θ.
   The term k = 1 is bounded by the old estimate, never the desired one. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensStep
noncomputable section
open Finset LogMoment MertensIdentity MertensRectangle MertensBounds ModThree
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem finite {X D Z : ℕ} {θ ξ : ℝ} (hd : D = X/(Z+1)) (hd1 : 1 ≤ D)
    (hz : 1 ≤ Z) (ht : 0 ≤ θ) (hp : 0 ≤ ξ) (hs : Window D X θ)
    (he : ∀ d ∈ Icc 1 D, |err (X/d)| ≤ ξ*(↑(X/d:ℕ):ℝ)) :
    |S X| * Real.log X ≤ D*Real.log X + θ*X*(Real.log X-Real.log D)
      + 1 + ξ*X*(1+Real.log X) + 2*θ*X*(1+Real.log Z)*(1+Real.log Z) := by
  have hu : D ≤ X := by rw [hd]; exact Nat.div_le_self _ _
  have hx := hd1.trans hu
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have hq := Real.log_nonneg (show (1:ℝ) ≤ Z by exact_mod_cast hz)
  have hh : ∀ k ∈ Icc 1 Z, |errorWeight k| ≤ 1+Real.log Z := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    have hv := ProperMass.log_bound h1 h2
    have hg : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    rw [errorWeight]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hc := columns hd ht (by linarith : 0 ≤ 1+Real.log Z) hs hh
  have hr := rows hu hp he
  have hm := drift_estimate hd1 hu ht hs
  have h := recurrence hx
  have hv : (∑ d ∈ Icc 1 X, mu d*err (X/d)) =
      row errorWeight X D + column errorWeight X D Z := by
    rw [← split_sum hd]
    simp only [row,error_sum]
  rw [hv] at h
  have ha : |S X| * Real.log X = |S X * Real.log X| := by rw [abs_mul,abs_of_nonneg hl]
  rw [ha,h]
  obtain ⟨l1,u1⟩ := abs_le.mp hc
  obtain ⟨l2,u2⟩ := abs_le.mp hr
  obtain ⟨l3,u3⟩ := abs_le.mp hm
  apply abs_le.mpr
  constructor <;> linarith only [l1,u1,l2,u2,l3,u3]

theorem simplified {X D Z : ℕ} {θ ξ t : ℝ} (hd : D = X/(Z+1)) (hd1 : 1 ≤ D)
    (hz : 1 ≤ Z) (ht : 0 ≤ θ) (hp : 0 ≤ ξ) (hs : Window D X θ)
    (he : ∀ d ∈ Icc 1 D, |err (X/d)| ≤ ξ*(↑(X/d:ℕ):ℝ))
    (hl : 1 ≤ Real.log X) (ht1 : 1 ≤ t) (hz1 : Real.log Z ≤ t)
    (hgap : Real.log X - Real.log D ≤ 3*t) :
    |S X| * Real.log X ≤ 2*D*Real.log X + 2*ξ*X*Real.log X + 11*θ*X*t^2 := by
  apply (finite hd hd1 hz ht hp hs he).trans
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast hd1
  have h2 := Real.log_nonneg (by exact_mod_cast hz : (1:ℝ) ≤ Z)
  have h3 : 1 ≤ (D:ℝ)*Real.log X := one_le_mul_of_one_le_of_one_le h1 hl
  have h4 := mul_le_mul_of_nonneg_left (show 1+Real.log X ≤ 2*Real.log X by linarith)
    (show 0 ≤ ξ*X by positivity)
  have h5 := mul_le_mul_of_nonneg_left (show Real.log X - Real.log D ≤ 3*t^2 by nlinarith)
    (show 0 ≤ θ*X by positivity)
  have h6 := mul_le_mul_of_nonneg_left (show (1+Real.log Z)^2 ≤ 4*t^2 by nlinarith)
    (show 0 ≤ 2*θ*X by positivity)
  linarith only [h3,h4,h5,h6]

end

#print axioms finite
#print axioms simplified
end GoldbachZfcReduction.MertensStep
