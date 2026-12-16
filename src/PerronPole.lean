import PerronSharp

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronPole
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox ZetaStrip Filter

def D (z : ℂ) := z * riemannZeta (1+z)
def G : ℂ → ℂ := Function.update (fun s => ((s-1)*riemannZeta s)⁻¹) 1 1

theorem regular {s : ℂ} (hs : 1 ≤ s.re) : ContinuousAt G s := by
  by_cases h : s = 1
  · subst s
    exact continuousAt_update_same.mpr (by simpa using riemannZeta_residue_one.inv₀ one_ne_zero)
  exact (continuousAt_update_of_ne h).mpr (((continuousAt_id.sub_const 1).mul
    (differentiableAt_riemannZeta h).continuousAt).inv₀
      (mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)))

theorem small : ∃ B : ℝ, ∀ u t : ℝ, 0 < u → u ≤ 1 → |t| ≤ 1 →
    1 ≤ B * ‖D (pt u t)‖ := by
  let f := fun v : ℝ × ℝ => 1 + pt v.1 v.2
  let box := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1
  have hk : IsCompact (f '' box) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold f pt; fun_prop)
  have hc : ContinuousOn G (f '' box) := by
    rintro _ ⟨v,hv,rfl⟩
    have h : 0 ≤ v.1 := hv.1.1
    exact (regular (by simp [f,pt,h])).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨B,?_⟩
  intro u t hu hu' ht
  have he := hB (1+pt u t) ⟨(u,t),⟨⟨hu.le,hu'⟩,abs_le.mp ht⟩,rfl⟩
  have hz : pt u t ≠ 0 := nz (.inl hu.ne')
  have hn : 1+pt u t ≠ 1 := by simpa using hz
  rw [G,Function.update_of_ne hn,add_sub_cancel_left,norm_inv] at he
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (mul_ne_zero hz
    (riemannZeta_ne_zero_of_one_le_re (by simp [pt,hu.le]))))).mp he

theorem bound : ∃ B : ℝ, ∀ u t L : ℝ, 0 < u → u ≤ 1 → 1 ≤ L → B ≤ L →
    1+Real.log (1+|t|) ≤ L → 1+|t| ≤ L^11 * ‖D (pt u t)‖ := by
  obtain ⟨B,hB⟩ := small
  obtain ⟨C,hc,hC⟩ := ZetaGlobal.closed_strip
  refine ⟨max (2*B) (2*C),?_⟩
  intro u t L hu hu' hl hbc hlog
  obtain ⟨hb,hc'⟩ := max_le_iff.mp hbc
  rcases le_total |t| 1 with ht|ht
  · have h1 : 2*B ≤ L^11 := hb.trans (le_self_pow₀ hl (by decide))
    linarith only [ht,hB u t hu hu' ht,mul_le_mul_of_nonneg_right h1 (norm_nonneg (D (pt u t)))]
  have hz : pt u t ≠ 0 := nz (.inl hu.ne')
  have hn : 1+pt u t ≠ 1 := by simpa using hz
  have he := hC u t hu.le hu'
  rw [show line u t = 1+pt u t by unfold line pt; ring,ZetaGlobal.reciprocal,
    Function.update_of_ne hn,norm_inv] at he
  have h1 := (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr
    (riemannZeta_ne_zero_of_one_le_re (by simp [pt,hu.le])))).mp he
  have h2 : |t| ≤ ‖pt u t‖ := by simpa [pt] using abs_im_le_abs (pt u t)
  have h3 : 0 ≤ Real.log (1+|t|) := Real.log_nonneg (by linarith)
  have h4 : 2*C*(1+Real.log (1+|t|))^10 ≤ L^11 := by
    rw [pow_succ' L 10]
    exact mul_le_mul hc' (pow_le_pow_left₀ (by positivity) hlog _) (by positivity) (by linarith)
  rw [D,norm_mul]
  linarith only [ht,h2,mul_le_mul_of_nonneg_left h1 (norm_nonneg (pt u t)),
    mul_le_mul_of_nonneg_right h4 (mul_nonneg (norm_nonneg (pt u t))
      (norm_nonneg (riemannZeta (1+pt u t))))]

end

#print axioms regular
#print axioms small
#print axioms bound
end GoldbachZfcReduction.PerronPole
