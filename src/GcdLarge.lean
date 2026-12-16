import GcdCorrection

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdLarge
noncomputable section
open Finset Real Filter DivisorTail ReverseRange ReverseModel CollarPower RoughLevels SplitGap SplitScale
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ p ∈ outer X (cut X ε) (pivot X), ∀ a ∈ Icc 1 (K X), ∀ D : ℕ,
      QuarterRange.start X ≤ D → D ≤ X → |bias X (p*a) D| ≤ B*tau a/(log X)^A := by
  obtain ⟨C,hc,hC⟩ := GcdBias.uniform ha
  refine ⟨C+4,by positivity,?_⟩
  filter_upwards [hC,GcdWindow.small,ReverseScalar.powers,ReverseBudget.belowCut,
    SplitScale.basic,SplitGap.grows (A+2)] with X h hk hv hu hl hg
  intro ε h0 h1 p hp a ham D hd hx
  obtain ⟨hm,hm'⟩ := mem_Icc.mp ham
  obtain ⟨ht,hy,_⟩ := prime hp
  have hh : 0 < log X := by linarith [hl.1]
  have hq : 0 < (p:ℝ) := by exact_mod_cast ht.pos
  have h' := h a hm ((Nat.cast_le.mpr hm').trans hk) D hd hx
  have he := ReverseLocal.difference (mem_filter.mp hp).2.1 hm
    (lt_of_le_of_lt (hm'.trans (hu ε h0 h1)) hy) hx hl.1
  have hs : (a:ℝ)*(log X)^(A+2) ≤ p := by
    apply (mul_le_mul (Nat.cast_le.mpr hm') hg (by positivity) (by positivity)).trans
    rw [← sq]
    exact (hv.2 ε h0 h1).trans (Nat.cast_le.mpr hy.le)
  rw [rpow_add hh,rpow_two] at hs
  have h4 : 4*a*(log X)^2*(p:ℝ)⁻¹ ≤ 4*tau a/(log X)^A := by
    apply le_trans _ (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (GcdSavings.tau_one hm)) (by positivity))
    rw [← div_eq_mul_inv,div_le_div_iff₀ hq (by positivity)]
    linarith only [hs]
  rw [add_mul,add_div,add_comm]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans (add_le_add h4 h')

end

#print axioms uniform
end GoldbachZfcReduction.GcdLarge
