import DualBracket

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Rigidity
noncomputable section
open Filter Finset Real DualCounting DualBracket
open CollarPower (value)
open Paper7Series (singular)
open Paper7PowerCut Paper7PowerMain Asymptotics

variable {ε b : ℝ}

theorem close (h : expansion value ε b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, Even X → (b-c)*singular X*X ≤ value X ε ∧
      value X ε ≤ (b+c)*singular X*X := by
  have hu := (show (fun X : ℕ => value X ε - b*singular X*X)
    =o[atTop ⊓ Filter.principal {n : ℕ | Even n}] (fun X : ℕ => (X:ℝ)) from h).def hc
  rw [Filter.eventually_inf_principal] at hu
  filter_upwards [hu] with X hx
  intro he
  specialize hx he
  simp only [Real.norm_eq_abs,Nat.abs_cast] at hx
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have hv := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (Paper7Series.positive X))
    (Nat.cast_nonneg (α:=ℝ) X)
  constructor <;> linarith only [hv,h1,h2]

theorem unique (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (h : expansion value ε b) :
    b = coeff ε := by
  by_contra hn
  let c := |b-coeff ε|/4
  have hc : 0 < c := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨T,hh,hs,ht⟩ := ((DualMean.eventual (close h hc)).and
    ((samples hc).and (eventually_ge_atTop 1))).exists
  obtain ⟨⟨X,hx⟩,⟨Y,hy⟩⟩ := hs ε h0 h1
  obtain ⟨hx,hX⟩ := mem_filter.mp hx
  obtain ⟨hy,hY⟩ := mem_filter.mp hy
  have hp (n : ℕ) (hn : n ∈ block T) : 0 < (n:ℝ) := by
    have := (inside hn).1
    exact_mod_cast (by omega : 0 < n)
  obtain ⟨hxt,_,hxe⟩ := inside hx
  obtain ⟨hyt,_,hye⟩ := inside hy
  have hl := le_of_mul_le_mul_right (le_of_mul_le_mul_right
    (hX.trans (hh X hxt hxe).2) (hp X hx)) (zero_lt_one.trans_le (Paper7Series.positive X))
  have hu := le_of_mul_le_mul_right (le_of_mul_le_mul_right
    ((hh Y hyt hye).1.trans hY) (hp Y hy)) (zero_lt_one.trans_le (Paper7Series.positive Y))
  have hv : |b-coeff ε| ≤ 2*c := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold c at hv hc
  linarith

theorem fixed (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) :
    expansion value ε b ↔ b = coeff ε ∧
      (fun X : ℕ => Paper7Long.residual X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}]
        (fun X : ℕ => (X:ℝ)) := by
  constructor
  · intro h
    have he := unique h0 h1 h
    exact ⟨he,(Paper7Long.exact_iff h0 h1).mp (he ▸ h)⟩
  · rintro ⟨rfl,hr⟩
    exact (Paper7Long.exact_iff h0 h1).mpr hr

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X : ℕ => Paper7Long.residual X ε) =o[atTop ⊓ Filter.principal {n : ℕ | Even n}]
        (fun X : ℕ => (X:ℝ)) := by
  constructor
  · rintro ⟨_,_,h⟩ ε h0 he
    obtain ⟨b,_,hb⟩ := h ε h0 he
    exact ((fixed h0.le (he.trans hd)).mp hb).2
  · intro h
    exact ⟨24,by norm_num,fun ε h0 he => ⟨coeff ε,cubic h0.le (he.trans hd),
      (Paper7Long.exact_iff h0.le (he.trans hd)).mpr (h ε h0 he)⟩⟩

end

#print axioms close
#print axioms unique
#print axioms fixed
#print axioms criterion
end GoldbachZfcReduction.Paper7Rigidity
