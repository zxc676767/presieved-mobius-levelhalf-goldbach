import GcdBias
import GcdWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdCorrection
noncomputable section
open Finset Real Filter DivisorTail SquareScales QuarterRange ReverseModel ReverseScalar SplitGap RoughLevels ReverseCriterion
open scoped Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem absolute {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ D U : ℕ, start X ≤ D → D ≤ X →
      (U:ℝ) ≤ root X (1/768) → GcdWindow.cost X D U ≤ C/(log X)^A := by
  obtain ⟨C,hc,hC⟩ := GcdBias.uniform (by linarith : 0 < A+3)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hC,SplitScale.basic,eventually_ge_atTop 1] with X h hl hx
  have hp : 0 < log X := by linarith [hl.1]
  intro D U hd hd' hu
  apply le_trans _ (GcdWindow.absorb hl.1 hc)
  apply GcdWindow.finite (GcdSavings.size hx hu) (by positivity)
  intro a ham
  obtain ⟨ha',hau⟩ := mem_Icc.mp ham
  rw [div_mul_eq_mul_div]
  exact h a (by omega) ((Nat.cast_le.mpr hau).trans hu) D hd hd'

theorem decay {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, |correction X| ≤ C/(log X)^A := by
  obtain ⟨C,hc,hC⟩ := absolute ha
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,ProductLevel.available (by norm_num : (0:ℝ)<1),GcdWindow.small]
    with X h hd hu
  rw [correction,factor]
  apply (abs_sum_le_sum_abs _ _).trans
  exact h (limit X 1) (K X) hd.1 hd.2.1 hu

theorem vanishes : Tendsto correction atTop (𝓝 0) := by
  obtain ⟨C,hc,hC⟩ := decay (A:=1) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro c hc'
  filter_upwards [hC,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (C/c))] with X h hl hh
  have hp : 0 < log X := by linarith [hl.1]
  have hv : C < log X * c := (div_lt_iff₀ hc').mp hh
  rw [Real.dist_eq,sub_zero]
  rw [rpow_one] at h
  exact h.trans_lt ((div_lt_iff₀ hp).mpr (by linarith))

end

#print axioms absolute
#print axioms decay
#print axioms vanishes
end GoldbachZfcReduction.GcdCorrection
