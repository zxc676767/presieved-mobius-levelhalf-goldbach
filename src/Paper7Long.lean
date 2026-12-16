import RoughPrimeSum

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Long
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower Paper7PowerCut
open QuarterRange UniformTransfer RoughLevels RoughTotal Paper7Series PowerPenalty Asymptotics
open Paper7PowerMain (cubicLaw)
open Paper7Divisor (tail)

def residual (X : ℕ) (ε : ℝ) :=
    RoughPrimeSum.pure X (cut X ε) (fun p => limit (stop X p) 1)

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → let Y := cut X ε
      ∀ D : ℕ → ℕ, admissible X Y A D →
        |pairSum X Y - RoughLength.length X Y * singular X - RoughPrimeSum.pure X Y D| ≤
          K * scale X A := by
  obtain ⟨B,hb,hB⟩ := RoughTotal.uniform ha
  obtain ⟨C,hc,hC⟩ := RoughPrimeSum.uniform ha
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hB,hC] with X h h'
  intro he ε h0 h1 Y D hd
  have ht := add_le_add (h he ε h0 h1 D hd) (h' ε h0 h1 D)
  rw [add_mul]
  simpa only [sub_add_sub_cancel] using (abs_add_le _ _).trans ht

theorem bridge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => tail X ε - residual X ε) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  obtain ⟨B,hb,hB⟩ := RoughPrimeSum.uniform (A:=1) (by norm_num)
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [hB,absorb 1,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (B/c))] with X h hx hl
  have hp : B/c ≤ log X := hl
  have hv : 0 < log X := by linarith [hx.2.1]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
  apply (h ε h0 h1 (fun p => limit (stop X p) 1)).trans
  rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hv]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hp) (Nat.cast_nonneg (α:=ℝ) X)]

theorem negligible {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => value X ε - coeff ε*singular X*X - residual X ε)
      =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) := by
  simpa only [Pi.add_apply,sub_add_sub_cancel] using
    (Paper7Divisor.negligible h0 h1).add ((bridge h0 h1).mono inf_le_left)

theorem same {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion tail ε b ↔ expansion residual ε b := by
  have hg : (fun X : ℕ => tail X ε - residual X ε)
      =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) :=
    (bridge h0 h1).mono inf_le_left
  unfold expansion
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_left] using h.sub hg
  · intro h
    simpa only [Pi.add_apply,sub_add_sub_cancel] using hg.add h

theorem criterion {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion value ε b ↔ expansion residual ε (b-coeff ε) :=
  (Paper7Divisor.criterion h0 h1 b).trans (same h0 h1 _)

theorem exact_iff {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    expansion value ε (coeff ε) ↔
    (fun X : ℕ => residual X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}]
      (fun X : ℕ => (X:ℝ)) := by
  rw [criterion h0 h1]
  simp only [expansion,sub_self,zero_mul,sub_zero]

theorem cubic_iff {δ : ℝ} (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ cubicLaw residual 0 δ := by
  rw [Paper7Divisor.cubic_iff hd]
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    intro ε he hδ
    obtain ⟨b,hb,hb'⟩ := h ε he hδ
    exact ⟨b,hb,(same he.le (hδ.trans hd) b).mp hb'⟩
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    intro ε he hδ
    obtain ⟨b,hb,hb'⟩ := h ε he hδ
    exact ⟨b,hb,(same he.le (hδ.trans hd) b).mpr hb'⟩

end

#print axioms uniform
#print axioms bridge
#print axioms negligible
#print axioms same
#print axioms criterion
#print axioms exact_iff
#print axioms cubic_iff
end GoldbachZfcReduction.Paper7Long
