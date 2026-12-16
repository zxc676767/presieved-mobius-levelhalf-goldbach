import ReverseShort
import ReverseBudget
import ReverseLift

set_option autoImplicit false
namespace GoldbachZfcReduction.ReversePoint
noncomputable section
open Finset Real Filter ReverseRange ReverseModel ReverseShort ReverseLift Paper7Cut WeightedPan RoughTail
open CollarPower UniformTransfer SplitScale SplitPoint RoughLevels SplitGap Paper7Point Asymptotics
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def twin (X Y Z R D U : ℕ) := form X Y Z R D (fun m => highPart m U)
def drift (X Y Z R D U : ℕ) :=
  ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, smooth X Y R Z D p a
def modelSum (X Y Z R D U : ℕ) := twin X Y Z R D U + drift X Y Z R D U
def answer (X : ℕ) (ε : ℝ) := modelSum X (cut X ε) (pivot X) (edge X) (limit X 1) (K X)

theorem identity (X Y Z R D U : ℕ) :
    form X Y Z R D (fun m => vonMangoldt m) = twin X Y Z R D U +
      ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, raw X Y R Z D p a := by
  rw [twin,form,form,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← exchange,← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [RoughTail.split (show 0 < m by have := (mem_Ioc.mp hm).1;omega) U,mul_add,add_comm]

theorem finiteBound {X Y Z R D U : ℕ} (he : Even X) (hx : 2 ≤ X) (hy : 1 ≤ log Y) (hd : D ≤ X)
    (hu : U ≤ Y) :
    |form X Y Z R D (fun m => vonMangoldt m) - modelSum X Y Z R D U| ≤
      4*(log X)^2 * ∑ q ∈ Icc 1 (Z*U), cost X q D := by
  rw [identity X Y Z R D U,modelSum,drift,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (totalError he hx hy hd hu Z R)
  refine sum_le_sum fun p _ => ?_
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |longSum X ε - answer X ε| ≤ C * scale X A := by
  obtain ⟨C,hc,hC⟩ := ReverseLift.comparison (A:=A)
  obtain ⟨B,hb,hB⟩ := ReverseBudget.total (b:=A+2) (by linarith)
  refine ⟨C+4*B,by positivity,?_⟩
  filter_upwards [hC,hB,PowerWindow.window,ReverseBudget.cap,ReverseBudget.belowCut,
    eventually_ge_atTop 2] with X hC' hB' hw hd hu hx
  intro he ε h0 h1
  have hg := (hw ε h0 h1).1
  have hl : 0 < log X := by linarith [hg.big]
  have hy : 1 ≤ log (cut X ε) := by linarith [hg.big,hg.wide]
  have hv := (finiteBound (Z:=pivot X) (R:=edge X) he hx hy hd.2 (hu ε h0 h1)).trans
    (mul_le_mul_of_nonneg_left hB' (by positivity))
  have hs := BVMean.scale_add hl A 2
  rw [rpow_two] at hs
  have hh := hC' he ε h0 h1
  rw [abs_sub_comm] at hh
  unfold answer
  refine (abs_sub_le _ _ _).trans ((add_le_add hh hv).trans ?_)
  have ht := congrArg (fun z : ℝ => 4*B*z) hs
  dsimp only at ht
  linarith only [ht]

theorem moving {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => ProductPoint.remainder 1 X (u X) - answer X (u X))
      =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := uniform (A:=1) (by norm_num)
  have hh : (fun X => longSum X (u X) - answer X (u X)) =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc'
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [hC,hu,absorb 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (C/c))] with X h ha ht hl
    intro hx
    have hp : 0 < log X := by linarith [ht.2.1]
    have hl' : C/c ≤ log X := hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    apply (h hx _ ha.1 ha.2).trans
    rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc').mp hl') (Nat.cast_nonneg (α:=ℝ) X)]
  simpa only [Pi.add_apply,sub_add_sub_cancel] using (SplitPoint.negligible hu).add hh

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => answer X ε) =o[evens] (fun X => (X:ℝ)) := by
  rw [ProductPoint.criterion (by norm_num : (0:ℝ) < 1) hd]
  refine forall_congr' fun ε => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  have hv := moving (u:=fun _ => ε) (Eventually.of_forall fun _ => ⟨h0.le,h1.trans hd⟩)
  unfold ProductPoint.cancellation
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_cancel] using h.sub hv
  intro h
  simpa only [Pi.add_apply,sub_add_cancel] using hv.add h

end

#print axioms identity
#print axioms finiteBound
#print axioms uniform
#print axioms moving
#print axioms criterion
end GoldbachZfcReduction.ReversePoint
