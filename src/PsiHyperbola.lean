import PsiColumns

set_option autoImplicit false
namespace GoldbachZfcReduction.PsiHyperbola
noncomputable section
open Finset Filter Real CoprimeKernel PsiIdentity PsiColumns

theorem transpose (X D : ℕ) :
    (∑ d ∈ Icc 1 X, if D < d then row X d else 0) = ∑ k ∈ Icc 1 X, column X D k := by
  let F (d k : ℕ) := if D < d then cell X d k else 0
  have h : ∀ n : ℕ, (∑ d ∈ n.divisors, F d (n/d)) = ∑ k ∈ n.divisors, F (n/k) k := by
    intro n
    rw [← Nat.sum_divisorsAntidiagonal F,← Nat.sum_divisorsAntidiagonal' F]
  have he := exchange X F
  simp_rw [h] at he
  rw [exchange X (fun k d => F d k)] at he
  change _ = ∑ k ∈ Icc 1 X, ∑ d ∈ Icc 1 (X/k), F d k
  rw [he]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : D < d <;> simp [F,hd,row]

theorem split {X D : ℕ} (hx : 1 ≤ X) (hd : D ≤ X) :
    ModThree.err X = (∑ d ∈ Icc 1 D, row X d) + (∑ k ∈ Icc 1 X, column X D k) - A X := by
  have hs : (Icc 1 X).filter (fun d => D < d) = Icc 1 X \ Icc 1 D := by
    ext d
    simp only [mem_filter,mem_sdiff,mem_Icc]
    omega
  rw [← transpose,← sum_filter,hs,sum_sdiff_eq_sub (Icc_subset_Icc_right hd),exact_sum hx]
  ring

theorem finite {X D : ℕ} {E : ℝ} (hx : 1 ≤ X) (hd : D ≤ X)
    (hl : 1 ≤ log X) (he : 0 ≤ E)
    (h : ∀ t : ℕ, D ≤ t → t ≤ X → |ordinary t| ≤ E) :
    |ModThree.err X| ≤ (5*(D:ℝ)+2)*log X + 36*E*X*(log X)^2 := by
  have hr : |∑ d ∈ Icc 1 D, row X d| ≤ D * (5 * log X) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hr' := sum_le_sum (s:=Icc 1 D) (fun d hd' =>
      short hl (mem_Icc.mp hd').1 ((mem_Icc.mp hd').2.trans hd))
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using hr'
  have hc : |∑ k ∈ Icc 1 X, column X D k| ≤ 36*E*X*(log X)^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun k hk => bound hl he h hk)).trans
    rw [← mul_sum]
    have hp : 0 ≤ log X := by linarith
    apply (mul_le_mul_of_nonneg_left ((DivisorTail.harmonic X).trans
      (by linarith : 1+log X ≤ 2*log X)) (by positivity : 0 ≤ 18*E*X*log X)).trans
    exact le_of_eq (by ring)
  rw [split hx hd]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add hr hc)) (A_bound hl)).trans
  exact le_of_eq (by ring)

open SquareScales

end

#print axioms transpose
#print axioms split
#print axioms finite
end GoldbachZfcReduction.PsiHyperbola
