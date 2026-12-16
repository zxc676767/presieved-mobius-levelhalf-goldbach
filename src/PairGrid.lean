import PairOne
import PairMesh
import PairBand

set_option autoImplicit false
namespace GoldbachZfcReduction.PairGrid
noncomputable section
open Finset Real Filter PairMesh SplitScale RoughLevels Paper7Point Asymptotics
open scoped Classical

def test (ε : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, ∀ k ≤ ⌊(log X)^4⌋₊, PairMesh.gap X*k ≤ X →
    (log X)^5 * (PairOne.count X ε (PairMesh.gap X*k):ℝ) ≤ c*(X:ℝ)^2

theorem cancel {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (h : test ε) :
    (fun X => SplitPoint.longSum X ε) =o[evens] (fun X => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  let a := (c/2)^2 / 5376
  have ha : 0 < a := by unfold a; positivity
  have hv := h a ha
  rw [evens,Filter.eventually_inf_principal] at hv ⊢
  filter_upwards [hv,PairScale.small ha,PowerReciprocal.bounded,SplitScale.basic,PairMesh.sizes,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1792/c))] with X hX hE hB hl hw hT
  intro hx
  have hp : 0 < log X := by linarith [hl.1]
  have h0' : 1792/c ≤ log X := hT
  have hb := hB ε h0 h1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,SplitPoint.longSum]
  apply le_trans (b:=4*(c*X/(4*(log X)^2))*(log X)^2)
  · apply PairAbel.bound hx
    intro u t ht
    obtain ⟨k,hk,hv,hg⟩ := PairMesh.round hl.1 ht
    have hs := PairBand.bound hl.1 hb (hw _) hv hg (edge X) u
    have hq := hX hx k hk (hv.trans ht)
    rw [PairOne.count,← PairOne.identity hx] at hq
    have he := hE (CollarPower.cut X ε) (edge X)
      (PairPrefix.truncated X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) (PairMesh.gap X*k))
      (fun _ _ => PairSingle.bounded ..) hq
    have hu := PairSingle.cs hl.1 hb (pivot X) (edge X) (limit X 1) u (PairMesh.gap X*k)
    have hm : |PairPrefix.sum X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) u
        (PairMesh.gap X*k)| ≤ c/2*X/(4*(log X)^2) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_abs]
      unfold a at he
      linarith only [he,mul_le_mul_of_nonneg_right hu (show 0 ≤ 16*(log X)^4 by positivity)]
    have hn : 224*X/(log X)^3 ≤ c/2*X/(4*(log X)^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h0')
        (show 0 ≤ X * (log X)^2 by positivity)]
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (hs.trans hn)
    apply (sub_le_iff_le_add.mp hdiff).trans
    apply (add_le_add (le_refl _) hm).trans
    exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp; ring)

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → test ε) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply (SplitPoint.criterion hd).mpr
  exact fun ε h0 h1 => cancel h0.le (h1.trans hd) (h ε h0 h1)

end

#print axioms cancel
#print axioms sufficient
end GoldbachZfcReduction.PairGrid
