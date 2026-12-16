import TriEndpoint

set_option autoImplicit false
namespace GoldbachZfcReduction.TriMoving
noncomputable section
open Finset Real Filter TriTest SplitScale RoughLevels Paper7Point Asymptotics
open scoped Classical

theorem energy {δ c : ℝ} (h : TriTest.test δ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in evens, ∀ ε : ℝ, ε ≤ δ → ∀ k ∈ grid X,
      (log X)^5 * PairEnergy.norm X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1)
        (PairPrefix.truncated X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1)
          (PairMesh.gap X*k)) ≤ 4*c*(X:ℝ)^2 := by
  have hh := (TriEndpoint.endpoint δ).mp h c hc
  rw [evens,Filter.eventually_inf_principal] at hh ⊢
  filter_upwards [hh,TriDiagonal.saving 6,TriEndpoint.negligible hc] with X ht hd he
  intro hx ε hε k hk
  let z := PairPrefix.truncated X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1)
    (PairMesh.gap X*k)
  have hu := hd (CollarPower.cut X ε) (edge X) z (fun _ _ => PairSingle.bounded ..)
  have hv := (abs_le.mp (ht hx ε hε k hk)).2
  rw [← TriTest.value,TriClose.value,TriClose.full] at hv
  rw [TriFull.square]
  rw [mul_div_assoc] at hu
  unfold z at hu
  linarith only [hv,he,mul_le_mul_of_nonneg_left hu (pow_nonneg (log_natCast_nonneg X) 5)]

theorem linear {δ : ℝ} (hd : δ ≤ 1/6) (h : TriTest.test δ)
    {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ δ) :
    (fun X => SplitPoint.longSum X (u X)) =o[evens] (fun X => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  let a := (c/2)^2 / 7168
  have ha : 0 < a := by unfold a; positivity
  have hv := energy h ha
  rw [evens,Filter.eventually_inf_principal] at hv ⊢
  filter_upwards [hv,hu,PowerReciprocal.bounded,SplitScale.basic,PairMesh.sizes,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1792/c))] with X hX hU hB hl hw hT
  intro hx
  have hp : 0 < log X := by linarith [hl.1]
  have h0' : 1792/c ≤ log X := hT
  have hb := hB (u X) hU.1 (hU.2.trans hd)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,SplitPoint.longSum]
  apply le_trans (b:=4*(c*X/(4*(log X)^2))*(log X)^2)
  · apply PairAbel.bound hx
    intro j t ht
    obtain ⟨k,hk,hv,hg⟩ := PairMesh.round hl.1 ht
    have hs := PairBand.bound hl.1 hb (hw _) hv hg (edge X) j
    have he := hX hx (u X) hU.2 k (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hk⟩,hv.trans ht⟩)
    have hj := PairSingle.cs hl.1 hb (pivot X) (edge X) (limit X 1) j (PairMesh.gap X*k)
    have hm : |PairPrefix.sum X (CollarPower.cut X (u X)) (pivot X) (edge X) (limit X 1) j
        (PairMesh.gap X*k)| ≤ c/2*X/(4*(log X)^2) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_abs]
      unfold a at he
      linarith only [he,mul_le_mul_of_nonneg_right hj (show 0 ≤ 16*(log X)^4 by positivity)]
    have hn : 224*X/(log X)^3 ≤ c/2*X/(4*(log X)^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h0')
        (show 0 ≤ X * (log X)^2 by positivity)]
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (hs.trans hn)
    apply (sub_le_iff_le_add.mp hdiff).trans
    apply (add_le_add (le_refl _) hm).trans
    exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp; ring)

end

#print axioms energy
#print axioms linear
end GoldbachZfcReduction.TriMoving
