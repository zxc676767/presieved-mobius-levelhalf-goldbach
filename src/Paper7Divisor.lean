import RoughTotal

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Divisor
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower PowerWindow Paper7PowerCut
open QuarterRange UniformTransfer RoughLevels RoughTotal Paper7Series PowerPenalty Asymptotics
open Paper7PowerMain (cubicLaw)

def tail (X : ℕ) (ε : ℝ) := big X (cut X ε) (fun p => limit (stop X p) 1)

def err (X : ℕ) (ε : ℝ) (D : ℕ → ℕ) :=
  value X ε - coeff ε * singular X * X - big X (cut X ε) D

theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ D : ℕ → ℕ, admissible X (cut X ε) 1 D →
        |err X ε D| ≤ K*singular X*X/log X := by
  obtain ⟨K,hk,hK⟩ := RoughTotal.uniform (A:=1) (by norm_num)
  refine ⟨680+K,by positivity,?_⟩
  filter_upwards [hK,PowerPenalty.comparison,RoughLength.approximation,absorb 1] with X h hp hl hx
  intro he ε h0 h1 D hd
  have hs := Paper7Series.positive X
  have hs' := zero_le_one.trans hs
  have hL : 0 < log X := by linarith [hx.2.1]
  have hh := h he ε h0 h1 D hd
  rw [scale,rpow_one] at hh
  obtain ⟨a,b⟩ := abs_le.mp hh
  obtain ⟨c,d⟩ := abs_le.mp (hp ε h0 h1)
  obtain ⟨e,f⟩ := abs_le.mp (hl ε h0 h1)
  have e' := mul_le_mul_of_nonneg_right e hs'
  have f' := mul_le_mul_of_nonneg_right f hs'
  have g := le_mul_of_one_le_right (show 0 ≤ (448+K)*X/log X by positivity) hs
  rw [err,abs_le]
  simp only [div_eq_mul_inv] at a b c d e' f' g ⊢
  constructor <;> linarith only [a,b,c,d,e',f',g]

theorem uniform_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ D : ℕ → ℕ, admissible X (cut X ε) 1 D → |err X ε D| ≤ c*X := by
  obtain ⟨K,hk,hK⟩ := uniform
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hK,(Paper7Collar.small (A:=1) (by norm_num) hk).def hc,
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ)),
      ht.eventually (eventually_ge_atTop (1:ℝ))] with X h h1 h2 h3
  intro hX ε h0 he D hd
  have hl : 1 ≤ log X := h3
  have hll : 1 ≤ log (log X) := h2
  have hs := zero_le_one.trans (Paper7Series.positive X)
  simp only [Real.norm_eq_abs,Nat.abs_cast] at h1
  apply (h hX ε h0 he D hd).trans
  apply le_trans _ ((le_abs_self _).trans h1)
  have hb : 1 ≤ (4*1+30)*log (log X) := by linarith
  have hn : 0 ≤ K * singular X * X / log X := by positivity
  apply (le_mul_of_one_le_left hn hb).trans
  unfold Paper7Collar.majorant
  exact le_of_eq (by ring)

theorem negligible {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => value X ε - coeff ε*singular X*X - tail X ε)
      =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  rw [Filter.eventually_inf_principal]
  filter_upwards [uniform_small hc,canonical (A:=1) (by norm_num)] with X h hd
  intro he
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  exact h he ε h0 h1 _ (hd ε h0 h1)

theorem compare {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => Paper7PowerMain.residual X ε - tail X ε)
      =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) := by
  have hm : (fun X : ℕ => Paper7PowerMain.error X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) := (Paper7PowerMain.negligible h0 h1).mono inf_le_left
  have hh := (negligible h0 h1).sub hm
  simpa only [Paper7PowerMain.error,Paper7PowerMain.residual,Pi.sub_apply,sub_sub_sub_cancel_left] using hh

theorem same {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion Paper7PowerMain.residual ε b ↔ expansion tail ε b := by
  have hg := compare h0 h1
  unfold expansion
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_left] using h.sub hg
  · intro h
    simpa only [Pi.add_apply,sub_add_sub_cancel] using hg.add h

theorem criterion {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion value ε b ↔ expansion tail ε (b-coeff ε) :=
  (Paper7PowerMain.criterion h0 h1 b).trans (same h0 h1 _)

theorem exact_iff {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    expansion value ε (coeff ε) ↔
    (fun X : ℕ => tail X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}]
      (fun X : ℕ => (X:ℝ)) := by
  rw [criterion h0 h1]
  simp only [expansion,sub_self,zero_mul,sub_zero]

theorem cubic_iff {δ : ℝ} (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ cubicLaw tail 0 δ := by
  rw [Paper7PowerMain.cubic_iff hd]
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
#print axioms uniform_small
#print axioms negligible
#print axioms compare
#print axioms same
#print axioms criterion
#print axioms exact_iff
#print axioms cubic_iff
end GoldbachZfcReduction.Paper7Divisor
