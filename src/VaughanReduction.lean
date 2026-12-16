import VaughanIdentity

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanReduction
noncomputable section
open Finset ArithmeticFunction VaughanIdentity VaughanTypeI VaughanSieve VaughanBilinear VaughanPolya
open scoped ArithmeticFunction Classical

def tail (Q X U V : ℕ) :=
  average Q X (Icc 1 X) (c (longMu U)) (c (longLambda V))

def shortCost (Q X U V : ℕ) : ℝ :=
  X * Real.log X + (Q:ℝ)^2 * (V * Real.log X +
    (2*(U:ℝ) + U*V) * Real.log X * pv Q)

theorem smallmu_le (U n : ℕ) : |smallMu U n| ≤ 1 := by
  rw [smallMu,low_apply]
  split
  · rw [intCoe_apply]
    exact_mod_cast abs_moebius_le_one
  · simp

theorem smalllambda_le (V n : ℕ) : |smallLambda V n| ≤ Λ n := by
  rw [smallLambda,low_apply]
  split
  · exact (abs_of_nonneg vonMangoldt_nonneg).le
  · rw [abs_zero]; exact vonMangoldt_nonneg

theorem mixed_le (U V n : ℕ) : |mixed U V n| ≤ Real.log n := by
  rw [mixed,mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ n.divisorsAntidiagonal, Λ z.2 := by
      apply sum_le_sum
      intro z _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smallmu_le U _)).trans (smalllambda_le V _)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ j => Λ j),vonMangoldt_sum]

theorem weight_bound {D X : ℕ} {f : AF} {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ n, D < n → f n = 0) (hf : ∀ n ∈ Icc 1 X, |f n| ≤ B) :
    mass (Icc 1 X) (c f) ≤ D * B := by
  have he : mass (Icc 1 X) (c f) = ∑ n ∈ Icc 1 (min X D), ‖c f n‖ := by
    symm
    apply sum_subset
    · exact Icc_subset_Icc le_rfl (min_le_left _ _)
    · intro n hn h
      have hu : D < n := by simp only [mem_Icc,le_min_iff] at hn h; omega
      simp [c,hs n hu]
  rw [he]
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro n hn
    rw [c,Complex.norm_real,Real.norm_eq_abs]
    exact hf n (Icc_subset_Icc le_rfl (min_le_left _ _) hn)
  · rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right X D) hb

theorem log_le {X n : ℕ} (hn : n ∈ Icc 1 X) : Real.log n ≤ Real.log X := by
  have he := mem_Icc.mp hn
  exact Real.log_le_log (by exact_mod_cast he.1) (by exact_mod_cast he.2)

theorem initial (V : ℕ) (i : Index) {y X : ℕ} (hy : y ≤ X) :
    ‖prefixSum (smallLambda V) i y‖ ≤ V * Real.log X := by
  refine (norm_sum_le _ _).trans (le_trans (b:=mass (Icc 1 y) (c (smallLambda V))) ?_ ?_)
  · refine sum_le_sum fun n _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (i.2.norm_le_one n)
  · refine weight_bound (Real.log_natCast_nonneg _) ?_ ?_
    · intro n hn
      rw [smallLambda,low_apply,if_neg hn.not_le]
    · intro n hn
      exact (smalllambda_le V n).trans (vonMangoldt_le_log.trans
        (log_le (Icc_subset_Icc le_rfl hy hn)))

theorem split (U V : ℕ) (i : Index) {y X : ℕ} (hy : y ≤ X) :
    BVCharacter.twist i.2 y = prefixSum (smallLambda V) i y +
      block (Icc 1 X) (Icc 1 X) (c (smallMu U)) (fun n => Real.log n) i y -
      block (Icc 1 X) (Icc 1 X) (c (mixed U V)) (fun _ => 1) i y +
      block (Icc 1 X) (Icc 1 X) (c (longMu U)) (c (longLambda V)) i y := by
  have he : BVCharacter.twist i.2 y = prefixSum Λ i y := by
    exact sum_congr rfl fun n _ => mul_comm _ _
  have hz : block (Icc 1 X) (Icc 1 X) (c (mixed U V)) (fun _ => 1) i y =
      prefixSum (mixed U V * ζ) i y := by
    rw [convolution _ _ i hy]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n hn => ?_
    have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    simp only [c,natCoe_apply,zeta_apply_ne hn',Nat.cast_one,Complex.ofReal_one]
  have hl : (fun n : ℕ => (Real.log n:ℂ)) = c ArithmeticFunction.log := rfl
  rw [he,decomposition U V,hz,hl,← convolution _ _ i hy,← convolution _ _ i hy]
  simp only [prefixSum,c,add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  change (↑(smallLambda V n + (smallMu U * ArithmeticFunction.log) n -
    (mixed U V * (ζ:AF)) n):ℂ) * _ + _ = _
  push_cast
  ring

end

#print axioms smallmu_le
#print axioms smalllambda_le
#print axioms mixed_le
#print axioms weight_bound
#print axioms log_le
#print axioms initial
#print axioms split
end GoldbachZfcReduction.VaughanReduction
