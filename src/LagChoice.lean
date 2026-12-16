import LineExact

set_option autoImplicit false
namespace GoldbachZfcReduction.LagChoice
noncomputable section
open Finset Real Filter ReverseRange ReverseLift CollarPower UniformTransfer RoughLevels SplitGap SplitScale GcdTruncate Paper7Point Asymptotics
open scoped Classical

open ArithmeticFunction (vonMangoldt)

theorem short {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ R U : ℕ, 1 ≤ U → U ≤ K X → |form X (cut X ε) (pivot X) R (limit X 1) (approx U)| ≤ M * scale X A := by
  obtain ⟨B,hb,hB⟩ := GcdRows.absolute (by linarith : 0 < A+1)
  obtain ⟨C,hc,hC⟩ := GcdOne.absolute (by linarith : 0 < A+1)
  refine ⟨C+3*B,by positivity,?_⟩
  filter_upwards [hB,hC,SplitScale.basic,ProductLevel.available
    (by norm_num : (0:ℝ)<1),GcdWindow.small,eventually_ge_atTop 1] with X g h hl hd hu hx
  intro he ε h0 h1 R U hU hk'
  have hp : 0 < log X := by linarith [hl.1]
  have hle : GcdRows.normSum X (cut X ε) (pivot X) R (limit X 1) U ≤
      GcdRows.normSum X (cut X ε) (pivot X) R (limit X 1) (K X) := by
    refine sum_le_sum fun p _ => ?_
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hk') fun _ _ _ => abs_nonneg _
  apply (GcdApprox.finite hl.1 hU (hk'.trans (GcdSavings.size hx hu))).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (h he ε h0 h1 R) hp.le)
    (mul_le_mul_of_nonneg_left (hle.trans (g he ε h0 h1 R _ hd.1 le_rfl)) (by positivity))).trans
  have hs := BVMean.scale_add hp A 1
  rw [rpow_one] at hs
  have ht := congrArg (fun z : ℝ => (C+3*B)*z) hs
  dsimp only at ht
  linarith only [ht]

def response (X : ℕ) (ε : ℝ) (U : ℕ) :=
  form X (cut X ε) (pivot X) (edge X) (limit X 1)
    (fun m => vonMangoldt m - approx U m)

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ U : ℕ, 1 ≤ U → U ≤ K X → |SplitPoint.longSum X ε - response X ε U| ≤ M * scale X A := by
  obtain ⟨B,hb,hB⟩ := short ha
  obtain ⟨C,hc,hC⟩ := ReverseLift.comparison (A:=A)
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hB,hC] with X g h
  intro he ε h0 h1 U hU hk'
  have ht := h he ε h0 h1
  rw [abs_sub_comm] at ht
  rw [response,add_mul]
  apply (abs_sub_le _ _ _).trans
  refine add_le_add ht ?_
  simp only [form,mul_sub,sum_sub_distrib,sub_sub_cancel]
  exact g he ε h0 h1 (edge X) U hU hk'

theorem identity (X : ℕ) (ε : ℝ) (U : ℕ) :
    response X ε U =
      LineExact.total X (cut X ε) (pivot X) (edge X) (limit X 1) U :=
  LineSequence.identity _ _ _ _ _ (LineMoment.err U)

theorem plain (X : ℕ) (ε : ℝ) :
    response X ε 1 = form X (cut X ε) (pivot X) (edge X) (limit X 1)
      (fun m => vonMangoldt m) := by
  simp [response,GcdTruncate.approx]

theorem small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X in evens, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ U : ℕ, 1 ≤ U → U ≤ K X →
      |SplitPoint.longSum X ε - LineExact.total X (cut X ε) (pivot X) (edge X) (limit X 1) U| ≤
        c*(X:ℝ) := by
  obtain ⟨C,_,hC⟩ := uniform (A:=1) (by norm_num)
  rw [evens,Filter.eventually_inf_principal]
  filter_upwards [hC,SplitScale.basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C/c))] with X h ht hl
  intro he ε h0 h1 U hk hu
  have hp : 0 < log X := by linarith [ht.1]
  have hl' : C/c ≤ log X := hl
  rw [← identity]
  apply (h he _ h0 h1 U hk hu).trans
  rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hl') (Nat.cast_nonneg (α:=ℝ) X)]

end

#print axioms short
#print axioms uniform
#print axioms identity
#print axioms plain
#print axioms small
end GoldbachZfcReduction.LagChoice
