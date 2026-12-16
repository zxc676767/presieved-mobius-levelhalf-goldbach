import ZetaHeights

set_option autoImplicit false
namespace GoldbachZfcReduction.ZetaGlobal
noncomputable section
open Filter ZetaStrip
open scoped Topology

/-- The analytic reciprocal is filled in at the pole. -/
def reciprocal : ℂ → ℂ := Function.update (fun s => (riemannZeta s)⁻¹) 1 0

theorem regular {s : ℂ} (hs : 1 ≤ s.re) : ContinuousAt reciprocal s := by
  by_cases h : s = 1
  · subst s
    apply continuousAt_update_same.mpr
    have h1 : Tendsto (fun z : ℂ => z-1) (𝓝[≠] 1) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (continuousAt_id (x:=(1:ℂ))).tendsto.sub_const 1
    have h2 := h1.div riemannZeta_residue_one one_ne_zero
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact div_mul_cancel_left₀ (sub_ne_zero.mpr (show z ≠ 1 from hz)) _
  exact (continuousAt_update_of_ne h).mpr
    ((differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs))

theorem compact (T : ℝ) : ∃ C : ℝ, ∀ u y : ℝ, 0 ≤ u → u ≤ 1 → |y| ≤ T →
    ‖reciprocal (line u y)‖ ≤ C := by
  let p := fun v : ℝ × ℝ => line v.1 v.2
  let box := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-T) T
  have hk : IsCompact (p '' box) :=
    (isCompact_Icc.prod isCompact_Icc).image (by unfold p line; fun_prop)
  have hc : ContinuousOn reciprocal (p '' box) := by
    rintro _ ⟨v,hv,rfl⟩
    have hu : 0 ≤ v.1 := hv.1.1
    exact (regular (by simp [p,line,hu])).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨C,fun u y hu hu' hy => hC _ ⟨(u,y),⟨⟨hu,hu'⟩,abs_le.mp hy⟩,rfl⟩⟩

theorem closed_strip : ∃ C : ℝ, 0 < C ∧ ∀ u y : ℝ, 0 ≤ u → u ≤ 1 →
    ‖reciprocal (line u y)‖ ≤ C*(1+Real.log (1+|y|))^10 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ZetaHeights.boundary.and (eventually_ge_atTop (2:ℝ)))
  obtain ⟨B,hB⟩ := compact T
  let K : ℝ := 32*4^10
  have hk : 0 < K := by unfold K; positivity
  refine ⟨max K B, hk.trans_le (le_max_left _ _), ?_⟩
  intro u y hu hu'
  have hl : 0 ≤ Real.log (1+|y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  rcases le_total |y| T with hy|hy
  · exact (hB u y hu hu' hy).trans ((le_max_right K B).trans
      (le_mul_of_one_le_right (hk.le.trans (le_max_left _ _))
        (one_le_pow₀ (by linarith))))
  obtain ⟨hb,ht⟩ := hT |y| hy
  have hn : line u y ≠ 1 := by
    intro e
    have h0 := congrArg Complex.im e
    simp [line] at h0
    simp [h0] at ht
    norm_num at ht
  have hp : 0 < Real.log |y| := Real.log_pos (by linarith)
  unfold reciprocal
  rw [Function.update_of_ne hn,norm_inv]
  refine le_trans (inv_le_of_inv_le₀ (by positivity : (0:ℝ) < 32*(4*Real.log |y|)^10)
    (by rw [← one_div]; exact hb y rfl u hu hu')) ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul (le_max_left K B)
    (pow_le_pow_left₀ hp.le ((Real.log_le_log (by linarith : 0 < |y|)
      (show |y| ≤ 1+|y| by linarith)).trans (by linarith)) 10)
    (by positivity) (hk.le.trans (le_max_left _ _))

theorem mobius_strip : ∃ C : ℝ, 0 < C ∧ ∀ u y : ℝ, 0 < u → u ≤ 1 →
    ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (line u y)‖ ≤
      C*(1+Real.log (1+|y|))^10 := by
  obtain ⟨C,hC,h⟩ := closed_strip
  refine ⟨C,hC,?_⟩
  intro u y hu hu'
  have hr : 1 < (line u y).re := by simp [line,hu]
  have hn : line u y ≠ 1 := by intro e; simp [e] at hr
  have he := LSeries_one_mul_Lseries_moebius hr
  rw [LSeries_one_eq_riemannZeta hr] at he
  have hb := h u y hu.le hu'
  unfold reciprocal at hb
  rw [Function.update_of_ne hn,inv_eq_of_mul_eq_one_right he] at hb
  exact hb

end

#print axioms regular
#print axioms compact
#print axioms closed_strip
#print axioms mobius_strip
end GoldbachZfcReduction.ZetaGlobal
