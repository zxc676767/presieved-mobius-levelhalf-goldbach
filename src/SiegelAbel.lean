import SiegelPair
import ZeroAbel
import Mathlib.Analysis.Complex.Convex

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelAbel
noncomputable section
open Filter Finset DirichletCharacter TwistCoeffs ZeroAbel Paper7Siegel
open scoped ComplexConjugate

variable {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

theorem abel (s : ℂ) (m : ℕ) :
    ∑ n ∈ range m, term (pref (bare χ)) n s =
      TwistTail.poly (bare χ) s m - pref (bare χ) m * (↑(m+1:ℕ):ℂ)^(-s) := by
  induction m with
  | zero => simp [pref,TwistTail.poly]
  | succ m ih =>
    rw [sum_range_succ,ih,term,diff]
    have he : pref (bare χ) (m+1) = pref (bare χ) m + bare χ (m+1) :=
      sum_Icc_succ_top (by omega) _
    rw [he,TwistTail.poly,TwistTail.poly,sum_Icc_succ_top (by omega)]
    ring

theorem right [NeZero q] (hc : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    series (pref (bare χ)) s = LFunction χ s := by
  have hs' : s ∈ U := by change 1/8 < s.re; linarith
  have h1 := (ZeroAbel.summable (prefix_norm χ hc) hs').hasSum.tendsto_sum_nat
  have h2 := TwistTail.series (bare_sum χ hs)
  have h3 : Tendsto (fun m : ℕ => pref (bare χ) m * (↑(m+1:ℕ):ℂ)^(-s)) atTop (nhds 0) := by
    have hb (m : ℕ) : ‖pref (bare χ) m * (↑(m+1:ℕ):ℂ)^(-s)‖ ≤ (q:ℝ) * (↑(m+1:ℕ):ℝ)⁻¹ := by
      rw [norm_mul]
      exact mul_le_mul (prefix_norm χ hc m)
        (ZetaApprox.term hs.le (Nat.succ_pos m)) (norm_nonneg _) (by positivity)
    apply squeeze_zero_norm hb
    have ht := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp ht).const_mul (q:ℝ)
  have hh := h2.sub h3
  rw [sub_zero] at hh
  rw [LFunction_eq_LSeries χ hs]
  exact tendsto_nhds_unique h1 (hh.congr' (Eventually.of_forall fun m => (abel χ s m).symm))

theorem growth [NeZero q] (hc : χ ≠ 1) {s : ℂ} (hs : s ∈ U) :
    ‖LFunction χ s‖ ≤ (q:ℝ)*‖s‖*K := by
  have he : series (pref (bare χ)) s = LFunction χ s := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((ZeroAbel.analytic (prefix_norm χ hc)).analyticOnNhd openU)
      ((differentiable_LFunction hc).differentiableOn.analyticOnNhd openU)
      (convex_halfSpace_re_gt _).isPreconnected
      (show (2:ℂ) ∈ U by unfold U; norm_num) ?_ hs
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact right χ hc hz
  rw [← he]
  exact ZeroAbel.size (prefix_norm χ hc) hs

theorem coarse [NeZero q] (hc : χ ≠ 1) {s : ℂ} (hs : ‖s-2‖ ≤ 3/2) :
    ‖LFunction χ s‖ ≤ (4*K)*q := by
  have hr : s ∈ U := by
    change 1/8 < s.re
    have he : |(s-2).re| ≤ 3/2 := (Complex.abs_re_le_abs _).trans hs
    rw [Complex.sub_re,Complex.re_ofNat,abs_le] at he
    linarith
  have hu : ‖s‖ ≤ 4 := by
    have ht := norm_sub_le_norm_sub_add_norm_sub s 2 0
    rw [sub_zero,sub_zero,Complex.norm_ofNat] at ht
    linarith
  exact (growth χ hc hr).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q)) (tsum_nonneg p_nonneg)).trans_eq (by unfold K; ring))

theorem at_one [NeZero q] (hc : χ ≠ 1) :
    ‖LFunction χ 1‖ ≤ 25+3*Real.log q := by
  have hq : 1 ≤ q := NeZero.pos q
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : (0:ℝ) < q := by linarith
  have he : ‖LFunction χ 1 - TwistTail.poly (bare χ) 1 (q^3)‖ ≤
      4*(q:ℝ)*(1+‖(1:ℂ)‖)*TwistTail.tail (q^3) := by
    have h1 : ContinuousAt (fun u : ℝ => LFunction χ (1+(u:ℂ))) 0 := by
      exact ((differentiable_LFunction hc _).continuousAt.comp
        (f:=fun u : ℝ => 1+(u:ℂ)) (by fun_prop))
    have h2 : ContinuousAt (fun u : ℝ => TwistTail.poly (bare χ) (1+(u:ℂ)) (q^3)) 0 :=
      ((TwistModel.entire (bare χ) (q^3)).continuous.comp Complex.continuous_ofReal).continuousAt
    have hh : ContinuousAt (fun u : ℝ => 4*(q:ℝ)*(1+‖1+(u:ℂ)‖)*TwistTail.tail (q^3)) 0 :=
      by fun_prop
    have hf := (h1.sub h2).norm.continuousWithinAt (s:=Set.Ioi 0)
    have hg := hh.continuousWithinAt (s:=Set.Ioi 0)
    simp only [ContinuousWithinAt,Complex.ofReal_zero,add_zero] at hf hg
    apply le_of_tendsto_of_tendsto hf hg
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hs : 1 < (1+(u:ℂ)).re := by simp [show 0 < u from hu]
    rw [LFunction_eq_LSeries χ hs]
    exact TwistTail.truncation (plain χ hc) hs (bare_sum χ hs) (one_le_pow₀ hq)
  have hh := norm_sub_le_norm_sub_add_norm_sub (LFunction χ 1) (TwistTail.poly (bare χ) 1 (q^3)) 0
  rw [sub_zero,sub_zero] at hh
  have hl := TwistModel.head χ (q^3) (by simp : 1 ≤ (1:ℂ).re)
  rw [norm_one,TwistTail.tail,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,← mul_div_assoc] at he
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  have hw : 4*(q:ℝ)*(1+1)*(2+3*Real.log q)/(q:ℝ)^3 ≤ 24 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp0) hp0.le,
      pow_le_pow_right₀ hp (by decide : 2 ≤ 3)]
  linarith only [he,hh,hl,hw]

theorem ne_one (hc : Target χ) : χ ≠ 1 := by
  intro he
  obtain ⟨hq,_,_,hp,_⟩ := hc
  rw [isPrimitive_def,he,conductor_one (by omega : q ≠ 0)] at hp
  omega

def mix := changeLevel (dvd_mul_right q r) χ * (changeLevel (dvd_mul_left r q) ψ)⁻¹

theorem mix_apply (hp : Target ψ) : bare (mix χ ψ) = bare ψ * bare χ := by
  funext n
  have he : conj (ψ n) = ψ n := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hp.2.2.2.2 n with h|h|h <;> simp [h]
  rw [bare,mix,← OddPeriods.lift_product,he,Pi.mul_apply,mul_comm]
  rfl

theorem mix_ne (hc : Target χ) (hp : Target ψ) (hn : q ≠ r) : mix χ ψ ≠ 1 := by
  intro he
  letI : NeZero q := ⟨by have := hc.1; omega⟩
  letI : NeZero r := ⟨by have := hp.1; omega⟩
  have h := mul_inv_eq_one.mp he
  have ha := dvd_mul_right q r
  have hb := dvd_mul_left r q
  exact hn (Nat.dvd_antisymm (ConductorExact.minimal ha hb hc.2.2.2.1 h)
    (ConductorExact.minimal hb ha hp.2.2.2.1 h.symm))

end

#print axioms abel
#print axioms right
#print axioms growth
#print axioms coarse
#print axioms at_one
#print axioms ne_one
#print axioms mix_apply
#print axioms mix_ne
end GoldbachZfcReduction.SiegelAbel
