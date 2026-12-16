import FixedClasses

/- Even the exponent A = 1 suffices for the reduced-class lower bound. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.RichFromProgressions
noncomputable section
open Filter Finset PairRectangle PairGrowth FixedClasses UniformTransfer Paper7Ordinary SquareScales

theorem rich (hp : Progressions) : Rich := by
  obtain ⟨B,hb,hB⟩ := hp 1 (by norm_num)
  intro w hw ho
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hB.and (grows w))
  let C : ℝ := B*(1+3*w)+1
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < w)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2*C*(w.totient:ℝ)))
  filter_upwards [hlog,eventually_ge_atTop w,eventually_ge_atTop M,absorb 1,
    margin (1+1) 1 (by norm_num)] with N hg hn hN hv hm
  obtain ⟨h9,hl,_⟩ := hv
  change 2*C*(w.totient:ℝ) ≤ Real.log N at hg
  intro a ha
  obtain ⟨X,hx,hu,he,hc,hr⟩ := target hw ho hn ha
  obtain ⟨hf,hq⟩ := hM X (hN.trans hx)
  obtain ⟨F,hF⟩ := hf he
  have h1 := (abs_le.mp (prefix_error hw hq hc hx hu (by omega) hl hb hF)).1
  have h2 := discard (by omega : 1 ≤ N) hr
  have h3 := PrefixPNT.log_error (by omega : 3 ≤ N) hl hm
  have h4 : C*scale N 1 ≤ (N:ℝ)/(2*w.totient) := by
    rw [scale,Real.rpow_one,← mul_div_assoc,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)]
  have h5 : (N:ℝ)/w.totient = 2*((N:ℝ)/(2*w.totient)) := by field_simp; ring
  unfold C at h4
  linarith only [h1,h2,h3,h4,h5]

theorem no_linear (hp : Progressions) : ¬ Linear := incompatible (rich hp)

end

#print axioms rich
#print axioms no_linear
end GoldbachZfcReduction.RichFromProgressions
