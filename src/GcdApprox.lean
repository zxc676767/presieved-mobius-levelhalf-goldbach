import GcdTruncate
import GcdCriterion

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdApprox
noncomputable section
open Finset Real Filter ReverseRange ReverseLift CollarPower UniformTransfer RoughLevels SplitGap SplitScale GcdTruncate Paper7Point Asymptotics
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

theorem finite {X Y Z R D U : ℕ} (hl : 1 ≤ log X) (hk : 1 ≤ U) (hu : U ≤ X) :
    |form X Y Z R D (approx U)| ≤
      log X * (∑ p ∈ outer X Y Z, |GcdOne.row X Y Z R D p|) +
      (3*log X) * GcdRows.normSum X Y Z R D U := by
  rw [GcdTruncate.identity hk]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
    exact mul_le_mul (log_le_log (by exact_mod_cast (show 0 < U from hk)) (Nat.cast_le.mpr hu))
      (abs_sum_le_sum_abs _ _) (abs_nonneg _) (log_natCast_nonneg _)
  rw [GcdRows.normSum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p _ => ?_
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (GcdTruncate.size hl hu ha) (abs_nonneg _)

theorem short {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ R : ℕ, |form X (cut X ε) (pivot X) R (limit X 1) (approx (K X))| ≤ M * scale X A := by
  obtain ⟨B,hb,hB⟩ := GcdRows.absolute (by linarith : 0 < A+1)
  obtain ⟨C,hc,hC⟩ := GcdOne.absolute (by linarith : 0 < A+1)
  refine ⟨C+3*B,by positivity,?_⟩
  filter_upwards [hB,hC,SplitGap.bounds,SplitScale.basic,ProductLevel.available
    (by norm_num : (0:ℝ)<1),GcdWindow.small,eventually_ge_atTop 1] with X g h hk hl hd hu hx
  intro he ε h0 h1 R
  have hp : 0 < log X := by linarith [hl.1]
  apply (finite hl.1 hk.1 (GcdSavings.size hx hu)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (h he ε h0 h1 R) hp.le)
    (mul_le_mul_of_nonneg_left (g he ε h0 h1 R _ hd.1 le_rfl) (by positivity))).trans
  have hs := BVMean.scale_add hp A 1
  rw [rpow_one] at hs
  have ht := congrArg (fun z : ℝ => (C+3*B)*z) hs
  dsimp only at ht
  linarith only [ht]

def error (X : ℕ) (ε : ℝ) :=
  form X (cut X ε) (pivot X) (edge X) (limit X 1)
    (fun m => vonMangoldt m - approx (K X) m)

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |SplitPoint.longSum X ε - error X ε| ≤ M * scale X A := by
  obtain ⟨B,hb,hB⟩ := short ha
  obtain ⟨C,hc,hC⟩ := ReverseLift.comparison (A:=A)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hB,hC] with X g h
  intro he ε h0 h1
  have ht := h he ε h0 h1
  rw [abs_sub_comm] at ht
  rw [error,add_mul]
  apply (abs_sub_le _ _ _).trans
  refine add_le_add ht ?_
  simp only [form,mul_sub,sum_sub_distrib,sub_sub_cancel]
  exact g he ε h0 h1 (edge X)

theorem moving {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => ProductPoint.remainder 1 X (u X) - error X (u X))
      =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := uniform (A:=1) (by norm_num)
  have hh : (fun X => SplitPoint.longSum X (u X) - error X (u X)) =o[evens] (fun X => (X:ℝ)) := by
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
      (fun X => error X ε) =o[evens] (fun X => (X:ℝ)) := by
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

#print axioms finite
#print axioms short
#print axioms uniform
#print axioms moving
#print axioms criterion
end GoldbachZfcReduction.GcdApprox
