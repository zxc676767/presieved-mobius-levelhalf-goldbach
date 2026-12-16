import SplitBoundary
import SplitCollar
import SplitGap
import SplitLines

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitPoint
noncomputable section
open Filter Finset Real Asymptotics UniformTransfer SquareScales CollarPower
open SplitScale SplitBoundary SplitRows ProductPoint RoughLevels Paper7Point
open scoped Classical

def longSum (X : ℕ) (ε : ℝ) :=
  SplitLines.sum X (cut X ε) (pivot X) (edge X) (limit X 1)

theorem decreasing {X : ℕ} (hx : 1 ≤ X) {a b : ℝ} (h : a ≤ b) :
    cut X b ≤ cut X a :=
  Nat.floor_mono (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx : (1:ℝ) ≤ X) (sub_le_sub_left h _))

theorem comparison :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |remainder 1 X ε - longSum X ε - remainder 1 X (min ε (theta X))| ≤ 16*scale X 1 := by
  filter_upwards [difference,SplitGap.square,absorb 1] with X h hs hx
  intro he ε h0 h1
  have hp : 1 ≤ X := by linarith [hx.1]
  rw [longSum,SplitLines.identity he]
  rcases le_total (theta X) ε with ht|ht
  · have hy : cut X ε ≤ pivot X := decreasing hp ht
    rw [min_eq_right ht,← symmetrize hy hs,sub_right_comm]
    exact h ε h0 h1 _
  have hy : pivot X ≤ cut X ε := decreasing hp ht
  have hm : mixed X (cut X ε) (pivot X) (edge X) (limit X 1) = 0 := by
    refine sum_eq_zero fun z hz => False.elim ?_
    obtain ⟨ha,hb,_⟩ := mem_filter.mp hz
    exact (not_le.mpr ((DualPairs.mem_rows z).mp (mem_filter.mp ha).1).1) (hb.trans hy)
  rw [min_eq_left ht,hm,sub_zero,sub_self,abs_zero]
  have hl := hx.2.1
  unfold scale
  positivity

theorem negligible {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => remainder 1 X (u X) - longSum X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  let v := fun X => min (u X) (theta X)
  have hv : ∀ᶠ X : ℕ in atTop, 0 ≤ v X ∧ v X ≤ theta X := by
    filter_upwards [hu,basic] with X h ht
    exact ⟨le_min h.1 ht.2.1.le,min_le_right ..⟩
  have hh : (fun X => remainder 1 X (u X) - longSum X (u X) - remainder 1 X (v X))
      =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [comparison,hu,absorb 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (16/c))] with X h ha ht hl
    intro he
    have hp : 0 < log X := by linarith [ht.2.1]
    have hl' : 16/c ≤ log X := hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    apply (h he _ ha.1 ha.2).trans
    rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hl') (Nat.cast_nonneg (α:=ℝ) X)]
  simpa only [Pi.add_apply,sub_add_cancel] using hh.add (SplitCollar.negligible hv)

theorem moving {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => remainder 1 X (u X)) =o[evens] (fun X => (X:ℝ)) ↔
    (fun X => longSum X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_cancel] using h.sub (negligible hu)
  intro h
  simpa only [Pi.add_apply,sub_add_cancel] using (negligible hu).add h

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => longSum X ε) =o[evens] (fun X => (X:ℝ)) := by
  rw [ProductPoint.criterion (by norm_num : (0:ℝ) < 1) hd]
  refine forall_congr' fun ε => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  exact moving (u:=fun _ => ε) (Eventually.of_forall fun _ => ⟨h0.le,h1.trans hd⟩)

end

#print axioms decreasing
#print axioms comparison
#print axioms negligible
#print axioms moving
#print axioms criterion
end GoldbachZfcReduction.SplitPoint
