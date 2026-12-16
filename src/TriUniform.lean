import TriMoving
import TriMainTerm
import TriLoss

set_option autoImplicit false
namespace GoldbachZfcReduction.TriUniform
noncomputable section
open Finset Real Filter Paper7Series Paper7PowerCut Paper7Point Asymptotics
open scoped Classical

theorem moving {δ : ℝ} (hd : δ ≤ 1/6) (h : TriTest.test δ)
    {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ δ) :
    (fun X => TriMainTerm.residual X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  have hv : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6 :=
    hu.mono fun _ hx => ⟨hx.1,hx.2.trans hd⟩
  have he := (SplitPoint.moving hv).mpr (TriMoving.linear hd h hu)
  simpa only [Pi.add_apply,sub_add_cancel] using (TriMainTerm.error hv).add he

theorem uniform {δ : ℝ} (hd : δ ≤ 1/6) (h : TriTest.test δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      |CollarPower.value X ε - coeff ε * singular X * X| ≤ c*X := by
  by_cases hd' : 0 ≤ δ
  · let P (X : ℕ) (ε : ℝ) := 0 ≤ ε ∧ ε ≤ δ ∧ c*X < |TriMainTerm.residual X ε|
    let u (X : ℕ) := if he : ∃ ε, P X ε then Classical.choose he else 0
    have hs (X : ℕ) (he : ∃ ε, P X ε) : P X (u X) := by
      rw [show u X = Classical.choose he from dif_pos he]
      exact Classical.choose_spec he
    have hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ δ := by
      apply Eventually.of_forall
      intro X
      by_cases he : ∃ ε, P X ε
      · exact ⟨(hs X he).1,(hs X he).2.1⟩
      simp [u,he,hd']
    filter_upwards [(moving hd h hu).def hc] with X hX
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast] at hX
    intro ε h0 hε
    apply le_of_not_gt
    intro he
    exact (hs X ⟨ε,h0,hε,he⟩).2.2.not_le hX
  exact Eventually.of_forall fun _ _ h0 hε => False.elim (hd' (h0.trans hε))

theorem from_deficit {δ : ℝ} (hd : δ ≤ 1/6) (h : TriLoss.test δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      |CollarPower.value X ε - coeff ε * singular X * X| ≤ c*X :=
  uniform hd ((TriLoss.equivalent δ).mpr h) hc

end

#print axioms moving
#print axioms uniform
#print axioms from_deficit
end GoldbachZfcReduction.TriUniform
