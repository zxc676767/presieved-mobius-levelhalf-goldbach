import Paper7ShortTransfer

set_option autoImplicit false
namespace GoldbachZfcReduction.ShortGlobal
noncomputable section
open Finset ShortProjection ShortBoxes Paper7ShortTransfer
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

theorem finite (u s t : Finset ℕ) (a b : ℕ → ℝ)
    {K : ℝ} (hk : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖F s b α‖ ≤ K) :
    (∑ k ∈ t, (output u s a b k)^2) ≤ K^2 * ∑ n ∈ u, (a n)^2 := by
  let c := output u s a b
  let G := fun α => F u a α * F s b α * star (F t c α)
  have hg : Continuous G := ((continuousF _ _).mul (continuousF _ _)).mul (continuousF _ _).star
  have hx := ((continuous_const (y:=K^2)).mul ((continuousF u a).norm.pow 2)).intervalIntegrable
    (0:ℝ) 1 (μ:=MeasureTheory.volume)
  have hy := ((continuousF t c).norm.pow 2).intervalIntegrable (0:ℝ) 1 (μ:=MeasureTheory.volume)
  have he := pairing u s t a b c
  rw [← duality] at he
  change (∫ α in (0:ℝ)..1, G α) = ((∑ k ∈ t, c k*c k : ℝ):ℂ) at he
  simp only [← sq] at he
  have hu : 2 * ‖∫ α in (0:ℝ)..1, G α‖ ≤
      ∫ α in (0:ℝ)..1, K^2 * ‖F u a α‖^2 + ‖F t c α‖^2 := by
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm
      (f:=G) zero_le_one) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hg.norm).intervalIntegrable _ _) (hx.add hy) ?_
    intro α hα
    simp only [G,norm_mul,norm_star]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hk α hα) (norm_nonneg (F u a α))) (norm_nonneg (F t c α))
    nlinarith [sq_nonneg (K*‖F u a α‖ - ‖F t c α‖)]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun i _ => sq_nonneg (c i)),
    intervalIntegral.integral_add hx hy,intervalIntegral.integral_const_mul,energy,energy] at hu
  change (∑ k ∈ t, (c k)^2) ≤ _
  linarith

theorem budget (M : ℕ) :
    (∑ n ∈ Icc 1 M, (vonMangoldt n)^2) ≤ M * (Real.log M)^2 := by
  refine (sum_le_sum (s:=Icc 1 M) (g:=fun _ => Real.log M ^ 2) ?_).trans ?_
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact pow_le_pow_left₀ vonMangoldt_nonneg
      (vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hu))) 2
  · simp [Nat.card_Icc,nsmul_eq_mul]

theorem global_estimate (M : ℕ) {K : ℝ}
    (hk : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖F (Icc 2 M) coeff α‖ ≤ K) :
    (∑ k ∈ Icc 1 M, |Paper7Cut.S2 k 1 (k-2)|^2) ≤ K^2 * (M * (Real.log M)^2) := by
  have he : ∀ k ∈ Icc 1 M, |Paper7Cut.S2 k 1 (k-2)|^2 =
      (output (Icc 1 M) (Icc 2 M) vonMangoldt coeff k)^2 := by
    intro k hk'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk'
    by_cases h : 2 ≤ k
    · rw [static_formula h hu,neg_sq,sq_abs]
    have h1 : k = 1 := by omega
    rw [h1]
    have hz : output (Icc 1 M) (Icc 2 M) vonMangoldt coeff 1 = 0 := by
      refine sum_eq_zero fun n _ => ?_
      rw [sum_eq_zero,mul_zero]
      intro m hm
      rw [mem_Icc] at hm
      rw [if_neg (by omega : 1 ≠ n+m)]
    simp [hz,Paper7Cut.S2]
  rw [sum_congr rfl he]
  exact (finite _ _ _ _ _ hk).trans (mul_le_mul_of_nonneg_left (budget M) (sq_nonneg K))

end

#print axioms finite
#print axioms budget
#print axioms global_estimate
end GoldbachZfcReduction.ShortGlobal
