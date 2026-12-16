import GcdSavings

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdWindow
noncomputable section
open Finset Real Filter DivisorTail SquareScales ReverseScalar SplitScale SplitGap ReverseModel Paper7Cut
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem small : ∀ᶠ X : ℕ in atTop, (K X:ℝ) ≤ root X (1/768) := by
  filter_upwards [diverges.eventually (eventually_ge_atTop 384),
    eventually_ge_atTop 1] with X ht hx
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
  apply le_trans (Nat.floor_le (show 0 ≤ gap X from (exp_pos _).le))
  rw [gap,root,rpow_def_of_pos hp,exp_le_exp]
  nlinarith [show t X ^ 2 = log X from sq_sqrt (log_natCast_nonneg _)]

def cost (X D U : ℕ) := ∑ a ∈ Icc 2 U, |weight a * (a:ℝ)⁻¹ * bias X a D|

theorem finite {X U D : ℕ} {M : ℝ} (hu : U ≤ X) (hm : 0 ≤ M)
    (hb : ∀ a ∈ Icc 2 U, |bias X a D| ≤ M*tau a) :
    cost X D U ≤ log X * M * (1+log X)^2 := by
  have hl := log_natCast_nonneg X
  rw [cost]
  calc
    _ ≤ ∑ a ∈ Icc 2 U, log X * M * (tau a * (a:ℝ)⁻¹) := by
      refine sum_le_sum fun a h => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)⁻¹)]
      apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (BadModulus.weight_bound (by omega : 1 ≤ a) (h2.trans hu)) (by positivity))
        (hb a h) (abs_nonneg _) (by positivity))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (VaughanDivisors.second X)
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) hu)
        (fun a _ _ => by unfold tau;positivity)

theorem absorb {A L C : ℝ} (hl : 1 ≤ L) (hc : 0 ≤ C) :
    L * (C/L^(A+3)) * (1+L)^2 ≤ 4*C/L^A := by
  have hp : 0 < L := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+L ≤ 2*L) 2)
    (show 0 ≤ L*(C/L^(A+3)) by positivity))
  rw [rpow_add hp,show L^(3:ℝ) = L^3 by norm_cast]
  apply le_of_eq
  field_simp
  ring

end

#print axioms small
#print axioms finite
#print axioms absorb
end GoldbachZfcReduction.GcdWindow
