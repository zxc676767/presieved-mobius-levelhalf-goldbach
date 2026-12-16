import BiasBlock

set_option autoImplicit false
namespace GoldbachZfcReduction.BiasMean
noncomputable section
open Finset DivisorTail SquareCoordinates SquareProgressions LogMoment BiasBlock BiasKernel
open ArithmeticFunction (moebius abs_moebius_le_one)

def Mean (X t R Y Z : ℕ) (ε : ℝ) : Prop :=
  ∀ a ∈ Icc 2 Z, ∀ u ∈ Icc (Y/Z) Y, |partialSum (rowCoeff X t R a) u| ≤ X*ε

theorem one {X t R Y Z a : ℕ} {ε : ℝ} (hz : Z ≤ Y) (hy : Y ≤ X)
    (ha : a ∈ Icc 2 Z) (hm : Mean X t R Y Z ε) :
    |block Y a (ConductorBias.low X t R)| ≤ (tau a*(a:ℝ)⁻¹)*(3*X*ε*Real.log X) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  have hp : 0 < a := by omega
  have hs : ∀ r ∈ a.divisors, |(moebius r:ℝ)*offset X t R Y a r| ≤ 3*(X*ε)*Real.log X := by
    intro r hr
    have hr1 := Nat.pos_of_mem_divisors hr
    have hr2 := (Nat.le_of_dvd hp (Nat.mem_divisors.mp hr).1).trans hu
    have hlo : Y/Z ≤ Y/r := Nat.div_le_div_left hr2 hr1
    rw [abs_mul]
    have hv : |(moebius r:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=r))
    apply (mul_le_of_le_one_left (abs_nonneg _) hv).trans
    exact shifted (Nat.div_pos (hr2.trans hz) hr1) (Nat.div_le_self _ _) hy hr1
      (hr2.trans (hz.trans hy)) (fun u h => hm a ha u (Icc_subset_Icc hlo le_rfl h))
  rw [cancel hl,abs_mul]
  apply (mul_le_mul (base_bound hp X) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hs))
    (abs_nonneg _) (by positivity)).trans
  rw [sum_const,nsmul_eq_mul,tau]
  exact le_of_eq (by ring)

theorem total {X t R Y Z : ℕ} {ε : ℝ} (hz : Z ≤ Y) (hy : Y ≤ X)
    (hl : 1 ≤ Real.log X) (he : 0 ≤ ε) (hm : Mean X t R Y Z ε) :
    (∑ a ∈ Icc 2 Z, |block Y a (ConductorBias.low X t R)|) ≤ 12*X*ε*(Real.log X)^3 := by
  have hp : 0 < Real.log X := by linarith
  have ht : (∑ a ∈ Icc 2 Z, tau a*(a:ℝ)⁻¹) ≤ (1+Real.log X)^2 := by
    apply le_trans _ (SquareMeanBound.tau_weight X)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) (hz.trans hy))
      (fun _ _ _ => by unfold tau; positivity)
  apply (sum_le_sum (s:=Icc 2 Z) (fun _ h => one hz hy h hm)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right ht (show 0 ≤ 3*X*ε*Real.log X by positivity)).trans
  have hs : (1+Real.log X)^2 ≤ 4*(Real.log X)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*X*ε*Real.log X by positivity)]

theorem log_bound {X t R Y Z : ℕ} {A C : ℝ} (hz : Z ≤ Y) (hy : Y ≤ X)
    (hl : 1 ≤ Real.log X) (hc : 0 ≤ C) (hm : Mean X t R Y Z (C/(Real.log X)^(A+3))) :
    (∑ a ∈ Icc 2 Z, |block Y a (ConductorBias.low X t R)|) ≤ 12*C*UniformTransfer.scale X A := by
  have hp : 0 < Real.log X := by linarith
  apply (total hz hy hl (by positivity) hm).trans
  unfold UniformTransfer.scale
  rw [Real.rpow_add hp,show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh := Real.rpow_pos_of_pos hp A
  apply le_of_eq
  field_simp
  ring

end

#print axioms one
#print axioms total
#print axioms log_bound
end GoldbachZfcReduction.BiasMean
