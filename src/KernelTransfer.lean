import KernelMass
import ExceptionalCount

/- D is real, including the equality d = D on the short side. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.KernelTransfer
noncomputable section
open Finset CoprimeKernel KernelSupport KernelMass
open ArithmeticFunction (moebius abs_moebius_le_one)

theorem trivial_bound {u X : ℕ} (hu : u ≤ X) : |ordinary u| ≤ 1 + Real.log X := by
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (harmonic_le hu))
  refine sum_le_sum fun k _ => ?_
  have h : |(moebius k:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=k))
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),← one_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem long_term {X u d : ℕ} {D : ℝ} (m : ℕ) (hu : u ≤ X)
    (hD : 0 < D) (hd : D ≤ d) :
    |H m d / (d:ℝ) * ordinary (u/d)| ≤ mass m d * ((1+Real.log X)/Real.sqrt D) := by
  have hs := Real.sqrt_le_sqrt hd
  have hp := Real.sqrt_pos.mpr hD
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  have ht := trivial_bound ((Nat.div_le_self u d).trans hu)
  calc
    _ ≤ |H m d| / (d:ℝ) * (1+Real.log X) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (|H m d| / (d:ℝ) * (1+Real.log X)) * (Real.sqrt d/Real.sqrt D) :=
      le_mul_of_one_le_right (mul_nonneg (by positivity) ((abs_nonneg _).trans ht))
        ((one_le_div hp).mpr hs)
    _ = _ := by unfold mass; ring

theorem finite_bound {m u X : ℕ} {D ε : ℝ} (hm : 0 < m) (hu : u ≤ X)
    (hD : 0 < D) (he : 0 ≤ ε)
    (hs : ∀ d ∈ Icc 1 u, (d:ℝ) ≤ D → |ordinary (u/d)| ≤ ε) :
    |Paper7Square.plain m u| ≤ ε*(1+Real.log X) +
      ((exceptional m).card:ℝ)*(1+Real.log X)^3/Real.sqrt D := by
  have hl : 0 ≤ 1+Real.log X := (abs_nonneg _).trans (trivial_bound hu)
  rw [transfer]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 u, (ε*(d:ℝ)⁻¹ + mass m d * ((1+Real.log X)/Real.sqrt D)) := by
      refine sum_le_sum fun d hd => ?_
      rcases le_total (d:ℝ) D with hh|hh
      · refine le_add_of_le_of_nonneg ?_ (by unfold mass; positivity)
        rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),mul_comm ε]
        have hk := div_le_div_of_nonneg_right (kernel_unit m (mem_Icc.mp hd).1)
          (Nat.cast_nonneg (α:=ℝ) d)
        rw [one_div] at hk
        exact mul_le_mul hk (hs d hd hh) (abs_nonneg _) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity) (long_term m hu hD hh)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (harmonic_le hu) he) ?_
      refine le_trans (mul_le_mul_of_nonneg_right (weighted hm hu)
        (show 0 ≤ (1+Real.log X)/Real.sqrt D by positivity)) ?_
      exact le_of_eq (by ring)

end

#print axioms trivial_bound
#print axioms long_term
#print axioms finite_bound
end GoldbachZfcReduction.KernelTransfer
