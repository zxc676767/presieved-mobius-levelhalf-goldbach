import PowerBilinear

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7PowerMain
noncomputable section
open Filter Asymptotics Real Paper7Series PowerBilinear Paper7PowerCut CollarPower

def error (X : ℕ) (ε : ℝ) :=
    value X ε - coeff ε * singular X * X - corr X (cut X ε)

theorem uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |error X ε| ≤ K * singular X * X / log X := by
  obtain ⟨K,hk,hK⟩ := PowerResidual.uniform
  refine ⟨K+74,by positivity,?_⟩
  filter_upwards [hK,PowerWindow.window,PowerExchange.wide] with X h hg hw
  intro ε h0 h1
  have hd := difference (hg ε h0 h1).1 (hw ε h0 h1)
  rw [error,show value X ε - coeff ε * singular X * X - corr X (cut X ε) =
      PowerResidual.remainder X ε -
        (corr X (cut X ε) - PowerResidual.centered X (cut X ε)) by
          rw [PowerResidual.remainder]; ring]
  exact (abs_sub _ _).trans ((add_le_add (h ε h0 h1) hd).trans (le_of_eq (by ring)))

theorem uniform_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → |error X ε| ≤ c * X := by
  obtain ⟨K,hk,hK⟩ := uniform
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hK,(Paper7Collar.small (A:=1) (by norm_num) hk).def hc,
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ)),
      ht.eventually (eventually_ge_atTop (1:ℝ))] with X h h1 h2 h3
  intro ε h0 he
  have hl : 1 ≤ log X := h3
  have hll : 1 ≤ log (log X) := h2
  have hs := zero_le_one.trans (Paper7Series.positive X)
  simp only [Real.norm_eq_abs,Nat.abs_cast] at h1
  apply (h ε h0 he).trans
  apply le_trans _ ((le_abs_self _).trans h1)
  have hb : 1 ≤ (4*1+30)*log (log X) := by linarith
  have hn : 0 ≤ K * singular X * X / log X := by positivity
  apply (le_mul_of_one_le_left hn hb).trans
  unfold Paper7Collar.majorant
  exact le_of_eq (by ring)

theorem negligible {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    (fun X : ℕ => error X ε) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [uniform_small hc] with X h
  simpa only [Real.norm_eq_abs,Nat.abs_cast] using h ε h0 h1

def residual (X : ℕ) (ε : ℝ) := corr X (cut X ε)

theorem criterion {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (b : ℝ) :
    expansion value ε b ↔ expansion residual ε (b-coeff ε) := by
  have hg : (fun X : ℕ => error X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}]
      (fun X : ℕ => (X:ℝ)) := (negligible h0 h1).mono inf_le_left
  unfold expansion
  constructor
  · intro h
    have ht : (fun X : ℕ => residual X ε - (b-coeff ε)*singular X*X) =
        (fun X : ℕ => (value X ε - b*singular X*X) - error X ε) := by
      funext X
      rw [residual,error]
      ring
    rw [ht]
    exact h.sub hg
  · intro h
    have ht : (fun X : ℕ => value X ε - b*singular X*X) =
        (fun X : ℕ => (residual X ε - (b-coeff ε)*singular X*X) + error X ε) := by
      funext X
      rw [residual,error]
      ring
    rw [ht]
    exact h.add hg

theorem exact_iff {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    expansion value ε (coeff ε) ↔
    (fun X : ℕ => corr X (cut X ε)) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}]
      (fun X : ℕ => (X:ℝ)) := by
  rw [criterion h0 h1]
  simp only [expansion,residual,sub_self,zero_mul,sub_zero]

def cubicLaw (f : ℕ → ℝ → ℝ) (a δ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
    ∃ b : ℝ, |b-a*ε| ≤ C*ε^3 ∧ expansion f ε b

theorem cubic_iff {δ : ℝ} (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ cubicLaw residual 0 δ := by
  constructor
  · rintro ⟨C,hc,hC⟩
    refine ⟨C+24,by positivity,?_⟩
    intro ε he hδ
    have hu := hδ.trans hd
    obtain ⟨b,hb,h⟩ := hC ε he hδ
    refine ⟨b-coeff ε,?_,(criterion he.le hu b).mp h⟩
    obtain ⟨h2,h3⟩ := abs_le.mp (cubic he.le hu)
    obtain ⟨h4,h5⟩ := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith only [h2,h3,h4,h5]
  · rintro ⟨C,hc,hC⟩
    refine ⟨C+24,by positivity,?_⟩
    intro ε he hδ
    have hu := hδ.trans hd
    obtain ⟨b,hb,h⟩ := hC ε he hδ
    refine ⟨b+coeff ε,?_,(criterion he.le hu _).mpr (by simpa only [add_sub_cancel_right] using h)⟩
    obtain ⟨h2,h3⟩ := abs_le.mp (cubic he.le hu)
    obtain ⟨h4,h5⟩ := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith only [h2,h3,h4,h5]

end

#print axioms uniform
#print axioms uniform_small
#print axioms negligible
#print axioms criterion
#print axioms exact_iff
#print axioms cubic_iff
end GoldbachZfcReduction.Paper7PowerMain
