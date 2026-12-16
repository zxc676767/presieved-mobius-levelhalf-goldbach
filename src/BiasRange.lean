import BiasError

set_option autoImplicit false
namespace GoldbachZfcReduction.BiasRange
noncomputable section
open Finset SquareScales SquareWindow BiasKernel ConductorBias LogMoment

def exponent (A : ℝ) := A + (2*A+6+8) + (2*A+6+8) + 1

theorem absorb {X R : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X) (hc : 0 ≤ C)
    (hr : (R:ℝ) ≤ (Real.log X)^(2*A+6+8)) :
    (R:ℝ) * (R * (X * Real.log X) * (C/(Real.log X)^(exponent A+3))) ≤
    X * (C/(Real.log X)^(A+3)) := by
  have hp : 0 < Real.log X := by linarith
  calc
    _ ≤ (Real.log X)^(2*A+6+8) * ((Real.log X)^(2*A+6+8) * (X * Real.log X) *
        (C/(Real.log X)^(exponent A+3))) := by gcongr
    _ = _ := by
      rw [show exponent A+3 = (A+3)+(2*A+6+8)+(2*A+6+8)+1 by unfold exponent; ring,
        Real.rpow_add hp (A+3+(2*A+6+8)+(2*A+6+8)) 1,
        Real.rpow_add hp (A+3+(2*A+6+8)) (2*A+6+8),Real.rpow_add hp (A+3) (2*A+6+8),Real.rpow_one]
      have h1 := Real.rpow_pos_of_pos hp (A+3)
      have h2 := Real.rpow_pos_of_pos hp (2*A+6+8)
      field_simp
      ring

theorem bound {X R Y Z : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X)
    (hr : (R:ℝ) ≤ (Real.log X)^(2*A+6+8))
    (hzy : Z*R ≤ Y) (hy : Y ≤ X) (hc : 0 ≤ C)
    (hmin : root X (1/12) ≤ ((Y/(Z*R):ℕ):ℝ))
    (hm : ∀ m u : ℕ, 0 < m → m ≤ X^2 → root X (1/12) ≤ u → u ≤ X →
      |Paper7Square.plain m u| ≤ C/(Real.log X)^(exponent A+3)) :
    BiasMean.Mean X (X-2) R Y Z (C/(Real.log X)^(A+3)) := by
  intro a ha u hu
  have hp : 0 < Real.log X := by linarith
  have hx : 0 < X := by
    by_contra! he
    have he' : X = 0 := by omega
    norm_num [he'] at hl
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
  rw [identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((R:ℝ) * (X * Real.log X) *
    (C/(Real.log X)^(exponent A+3))) ?_).trans ?_
  · intro r h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    obtain ⟨h3,h4⟩ := extra_limits a h1
    have he := h4.trans h2
    have h5 : extra a r * a * X ≤ X^2 := by
      rw [sq,mul_comm (extra a r) a]
      exact Nat.mul_le_mul_right X ((Nat.mul_le_mul ha2 he).trans (hzy.trans hy))
    have h6 : root X (1/12) ≤ ((u/extra a r:ℕ):ℝ) := by
      apply hmin.trans
      rw [← Nat.div_div_eq_div_mul]
      exact_mod_cast Nat.div_le_div hu1 he (by omega)
    have h7 := hm _ _ (Nat.mul_pos (Nat.mul_pos h3 (by omega)) hx) h5 h6
      ((Nat.div_le_self _ _).trans (hu2.trans hy))
    rw [abs_mul,abs_mul]
    refine mul_le_mul ((bias_bound h1 (Nat.sub_le X 2)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))) ?_ (by positivity)
      (by positivity)
    exact (mul_le_of_le_one_left (abs_nonneg _) (BiasKernel.bound _ _ h3)).trans h7
  · rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    exact absorb hl hc hr

theorem product {X : ℕ} {A : ℝ} (hl : 1 ≤ Real.log X) :
    Z X A * ConductorTail.cutoff X (2*A+6) ≤ Z X (3*A+14) := by
  have hp : 0 < Real.log X := by linarith
  apply Nat.le_floor
  rw [Nat.cast_mul,show 3*A+14+4=(A+4)+(2*A+6+8) by ring,Real.rpow_add hp]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)

end

#print axioms absorb
#print axioms bound
#print axioms product
end GoldbachZfcReduction.BiasRange
