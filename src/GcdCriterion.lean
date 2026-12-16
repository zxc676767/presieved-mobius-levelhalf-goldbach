import GcdAdaptive

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdCriterion
noncomputable section
open Finset Real Filter ReversePoint ReverseRange CollarPower UniformTransfer RoughLevels SplitScale SplitGap Paper7Point Asymptotics
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def term (X : ℕ) (ε : ℝ) (U : ℕ → ℕ) :=
  GcdAdaptive.twinWith X (cut X ε) (pivot X) (edge X) (limit X 1) U

theorem moving {u : ℕ → ℝ} {U : ℕ → ℕ → ℕ}
    (hk : ∀ᶠ X : ℕ in atTop, ∀ p ∈ outer X (cut X (u X)) (pivot X), U X p ≤ K X)
    (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => ProductPoint.remainder 1 X (u X) - term X (u X) (U X))
      =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := GcdAdaptive.uniform (A:=1) (by norm_num)
  have hh : (fun X => SplitPoint.longSum X (u X) - term X (u X) (U X)) =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc'
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [hC,hk,hu,UniformTransfer.absorb 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (C/c))] with X h hK ha ht hl
    intro hx
    have hp : 0 < log X := by linarith [ht.2.1]
    have hl' : C/c ≤ log X := hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    apply (h hx _ ha.1 ha.2 _ hK).trans
    rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc').mp hl') (Nat.cast_nonneg (α:=ℝ) X)]
  simpa only [Pi.add_apply,sub_add_sub_cancel] using (SplitPoint.negligible hu).add hh

theorem adaptive {δ : ℝ} {U : ℕ → ℕ → ℕ} (hd : δ ≤ 1/6)
    (hk : ∀ᶠ X : ℕ in atTop, ∀ p, U X p ≤ K X) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => term X ε (U X)) =o[evens] (fun X => (X:ℝ)) := by
  rw [ProductPoint.criterion (by norm_num : (0:ℝ) < 1) hd]
  refine forall_congr' fun ε => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  have hv := moving (u:=fun _ => ε) (U:=U)
    (hk.mono fun _ h p _ => h p) (Eventually.of_forall fun _ => ⟨h0.le,h1.trans hd⟩)
  unfold ProductPoint.cancellation
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_cancel] using h.sub hv
  intro h
  simpa only [Pi.add_apply,sub_add_cancel] using hv.add h

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => twin X (cut X ε) (pivot X) (edge X) (limit X 1) (K X))
        =o[evens] (fun X => (X:ℝ)) :=
  ReverseVolume.reduce hd (GcdCorrection.vanishes.mono_left inf_le_left)

end

#print axioms moving
#print axioms adaptive
#print axioms criterion
end GoldbachZfcReduction.GcdCriterion
