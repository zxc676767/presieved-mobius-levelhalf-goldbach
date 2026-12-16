import TriTest

set_option autoImplicit false
namespace GoldbachZfcReduction.TriMainTerm
noncomputable section
open Finset Real Filter ProductPoint Paper7Series Paper7PowerCut Paper7Point Asymptotics
open scoped Classical

def residual (X : ℕ) (ε : ℝ) :=
  CollarPower.value X ε - coeff ε * singular X * X

theorem compare :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
        |residual X ε - remainder 1 X ε| ≤ K * singular X * X / log X := by
  obtain ⟨B,hb,h⟩ := ProductPoint.compare (A:=1) (by norm_num)
  refine ⟨232+B,by positivity,?_⟩
  filter_upwards [h,RoughLength.approximation] with X he hl
  intro hx ε h0 h1
  have hs := Paper7Series.positive X
  have hp := zero_le_one.trans hs
  apply (abs_sub_le _ (DualMean.residual X ε) _).trans
  apply (add_le_add (show |residual X ε - DualMean.residual X ε| ≤ 232*X/log X*singular X from ?_) (he hx ε h0 h1)).trans
  · rw [UniformTransfer.scale,rpow_one]
    have hu := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ B*((X:ℝ)/log X) from mul_nonneg hb (div_nonneg (Nat.cast_nonneg _)
        (log_natCast_nonneg _)))
    rw [one_mul] at hu
    apply (add_le_add le_rfl hu).trans
    exact le_of_eq (by ring)
  · rw [residual,DualMean.residual,show
      CollarPower.value X ε - coeff ε * singular X * X -
        (CollarPower.value X ε - RoughLength.length X (CollarPower.cut X ε) * singular X) =
        (RoughLength.length X (CollarPower.cut X ε) - coeff ε*X)*singular X by ring,
      abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hl ε h0 h1) hp

theorem error {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => residual X (u X) - remainder 1 X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨K,hk,hK⟩ := compare
  apply isLittleO_iff.mpr
  intro c hc
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [hK,hu,(Paper7Collar.small (A:=1) (by norm_num) hk).def hc,
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ)),
      ht.eventually (eventually_ge_atTop (1:ℝ))] with X h hu' h1 h2 h3
  intro hx
  have hl : 1 ≤ log X := h3
  have hll : 1 ≤ log (log X) := h2
  have hs := zero_le_one.trans (Paper7Series.positive X)
  simp only [Real.norm_eq_abs,Nat.abs_cast] at h1 ⊢
  apply (h hx _ hu'.1 hu'.2).trans
  apply le_trans _ ((le_abs_self _).trans h1)
  have hb : 1 ≤ (4*1+30)*log (log X) := by linarith
  have hn : 0 ≤ K * singular X * X / log X := by positivity
  apply (le_mul_of_one_le_left hn hb).trans
  unfold Paper7Collar.majorant
  exact le_of_eq (by ring)

end

#print axioms compare
#print axioms error
end GoldbachZfcReduction.TriMainTerm
