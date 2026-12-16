import ZetaBarrier

set_option autoImplicit false
namespace GoldbachZfcReduction.ZetaHeights
noncomputable section
open Finset Filter ZetaStrip ZetaBarrier
open scoped Topology

def cut (t : ℝ) : ℕ := ⌈t^2⌉₊
def width (t : ℝ) := 1+Real.log (cut t)

theorem range : ∀ᶠ t : ℝ in atTop, 64 ≤ width t ∧ width t ≤ 4*Real.log t ∧
    32*(width t)^11 ≤ t := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (11:ℝ) (by norm_num : (0:ℝ) < 1)).def
    (by norm_num : (0:ℝ) < 1/(32*4^11))
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (64:ℝ)),
    eventually_ge_atTop (2:ℝ)] with t ht hl hu
  have hp : 0 < t := by linarith
  have h0 : 0 < Real.log t := by linarith
  have h1 : t ≤ (cut t:ℝ) := (show t ≤ t^2 by nlinarith).trans (Nat.le_ceil _)
  have h2 : (cut t:ℝ) ≤ t^3 := by
    refine (Nat.ceil_lt_add_one (sq_nonneg t)).le.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (hp.trans_le h1) h2
  rw [Real.log_pow,Nat.cast_ofNat] at h4
  have hw : 64 ≤ width t := by unfold width; linarith
  have hv : width t ≤ 4*Real.log t := by unfold width; linarith
  refine ⟨hw,hv,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hv 11)
    (by norm_num : (0:ℝ) ≤ 32)).trans ?_⟩
  change ‖(Real.log t)^(11:ℝ)‖ ≤ _ * ‖t^(1:ℝ)‖ at ht
  rw [Real.rpow_one,show (Real.log t)^(11:ℝ)=(Real.log t)^11 by norm_cast,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hp.le] at ht
  rw [mul_pow]
  linarith

theorem uniform : ∀ᶠ t : ℝ in atTop, ∀ y : ℝ, |y|=t → ∀ u : ℝ, 0 < u → u ≤ 1 →
    ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (line u y)‖ ≤
      32*(4*Real.log t)^10 := by
  filter_upwards [range] with t h
  intro y hy u hu hu'
  have hn : |y|^2 ≤ (cut t:ℝ) := by rw [hy]; exact Nat.le_ceil _
  exact (mobius hu hu' (show width t = 1+Real.log (cut t) from rfl) h.1
    (by rw [hy]; exact h.2.2) hn).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [h.1]) h.2.1 10)
        (by norm_num))

theorem boundary : ∀ᶠ t : ℝ in atTop, ∀ y : ℝ, |y|=t → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    1/(32*(4*Real.log t)^10) ≤ ‖riemannZeta (line u y)‖ := by
  filter_upwards [range,eventually_ge_atTop (2:ℝ)] with t h ht
  intro y hy
  have hn : |y|^2 ≤ (cut t:ℝ) := by rw [hy]; exact Nat.le_ceil _
  have hb : ∀ u : ℝ, 0 < u → u ≤ 1 →
      1/(32*(4*Real.log t)^10) ≤ ‖riemannZeta (line u y)‖ := by
    intro u hu hu'
    refine le_trans ?_ (lower hu hu' (show width t = 1+Real.log (cut t) from rfl)
      h.1 (by rw [hy]; exact h.2.2) hn)
    have hp : 0 < width t := by linarith [h.1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h.2.1 10) (by norm_num))
  intro u hu hu'
  rcases hu.eq_or_lt with he|hu
  · subst u
    have hy' : line 0 y ≠ 1 := by
      intro e
      have h0 := congrArg Complex.im e
      simp [line] at h0
      simp [h0] at hy
      linarith
    have hc : Continuous (fun v : ℝ => line v y) := by unfold line; fun_prop
    have hw : ContinuousAt (fun v : ℝ => ‖riemannZeta (line v y)‖) 0 :=
      ((differentiableAt_riemannZeta hy').continuousAt.comp
        (f:=fun v : ℝ => line v y) (hc.continuousAt (x:=0))).norm
    apply ge_of_tendsto (hw.continuousWithinAt (s:=Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))] with v hv hv'
    exact hb v hv hv'
  exact hb u hu hu'

end

#print axioms range
#print axioms uniform
#print axioms boundary
end GoldbachZfcReduction.ZetaHeights
