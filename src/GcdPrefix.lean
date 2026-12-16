import GcdConv
import GcdMass

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdPrefix
noncomputable section
open Finset Real Filter CoprimeKernel KernelSupport KernelMass KernelTransfer
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem finite_bound {m u X : ℕ} {D ε : ℝ} (hm : 0 < m) (hu : u ≤ X)
    (hD : 0 < D) (he : 0 ≤ ε)
    (hs : ∀ d ∈ Icc 1 u, (d:ℝ) ≤ D → |ordinary (u/d)| ≤ ε) :
    |LogMoment.partialSum (GcdKernel.item X m) u| ≤ ε*(DivisorTail.tau m*(1+Real.log X)) +
      m*((exceptional m).card:ℝ)*(1+Real.log X)^3/Real.sqrt D := by
  have hl : 0 ≤ 1+Real.log X := (abs_nonneg _).trans (trivial_bound hu)
  rw [GcdConv.transfer]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 u, (ε*|GcdKernel.val X m d| + m * (mass m d * ((1+Real.log X)/Real.sqrt D))) := by
      refine sum_le_sum fun d hd => ?_
      rcases le_total (d:ℝ) D with hh|hh
      · refine le_add_of_le_of_nonneg ?_ (by unfold mass; positivity)
        rw [abs_mul,mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hs d hd hh) (abs_nonneg _)
      · refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
          (mul_le_mul_of_nonneg_left (long_term m hu hD hh) (Nat.cast_nonneg (α:=ℝ) m)))
        rw [abs_mul,abs_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (GcdMass.tailPoint X hm (mem_Icc.mp hd).1) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (le_trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hu) (fun _ _ _ => abs_nonneg _))
        (GcdMass.finite X X hm)) he) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (weighted hm hu)
        (show 0 ≤ (1+Real.log X)/Real.sqrt D by positivity)) (Nat.cast_nonneg (α:=ℝ) m)) ?_
      exact le_of_eq (by ring)

end

#print axioms finite_bound
end GoldbachZfcReduction.GcdPrefix
