import ModThree

/- Quantitative PNT for every integer prefix. Only d = 3 is used. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PrefixPNT
noncomputable section
open Finset Filter ProgressionBridge Paper7Ordinary SquareScales UniformTransfer ModThree

def Saving (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |f n| ≤ C * scale n a

def PNT : Prop := ∀ c : ℝ, 0 < c → Saving err c

theorem rescale {X n : ℕ} {c : ℝ} (hc : 0 < c) (hl : 1 ≤ Real.log n)
    (hn : 1 ≤ n) (hx : n ≤ X) (hu : X ≤ 10*n) :
    scale X (2*c+5+1) ≤ 10*scale n c := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : 0 < Real.log n := by linarith
  have h1 := Real.log_le_log hp (by exact_mod_cast hx : (n:ℝ) ≤ X)
  have h2 := Real.rpow_le_rpow hl'.le h1 hc.le
  have h3 := Real.rpow_le_rpow_of_exponent_le (hl.trans h1) (by linarith : c ≤ 2*c+5+1)
  rw [scale,scale,← mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X)
    (Real.rpow_pos_of_pos hl' c) (h2.trans h3))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)

theorem log_error {c : ℝ} {n : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ Real.log n)
    (hs : (Real.log n)^(c+1) ≤ root n 1 / 2) :
    Real.log (3*n:ℕ) ≤ scale n c := by
  have h1 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 3) h1
  have h3 : 0 < Real.log n := by linarith
  rw [root,Real.rpow_one,Real.rpow_add h3,Real.rpow_one] at hs
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne',scale,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h3.le c),hs]

theorem all_prefixes (hp : Progressions) : PNT := by
  intro c hc
  obtain ⟨B,hb,hf⟩ := hp c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.and (level_three c))
  refine ⟨20*B+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,absorb c,margin (c+1) 1 (by norm_num)] with n hn ht hs
  obtain ⟨h9,hl,_⟩ := ht
  have h : ∀ X : ℕ, n ≤ X → X ≤ 10*n → Even X → ¬3 ∣ X →
      |prefixSum X 3 n - (n:ℝ)/2| ≤ B * (10*scale n c) := by
    intro X hx hu he hd
    obtain ⟨hg,hq⟩ := hN X (hn.trans hx)
    obtain ⟨F,hF⟩ := hg he
    exact (cell hq hF hx (Nat.prime_three.coprime_iff_not_dvd.mpr hd)).trans
      (mul_le_mul_of_nonneg_left (rescale hc hl (by omega) hx hu) hb)
  have h2 := h (6*n+2) (by omega) (by omega) (even_iff_two_dvd.mpr (by omega)) (by omega)
  have h4 := h (6*n+4) (by omega) (by omega) (even_iff_two_dvd.mpr (by omega)) (by omega)
  have h3 := (exceptional (by omega : 1 ≤ n)).trans (log_error (by omega) hl hs)
  obtain ⟨l2,u2⟩ := abs_le.mp h2
  obtain ⟨l4,u4⟩ := abs_le.mp h4
  obtain ⟨l3,u3⟩ := abs_le.mp h3
  rw [err,classes]
  exact abs_le.mpr ⟨by linarith only [l2,l4,l3],by linarith only [u2,u4,u3]⟩

end

#print axioms rescale
#print axioms log_error
#print axioms all_prefixes
end GoldbachZfcReduction.PrefixPNT
