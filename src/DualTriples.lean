import DualBracket

set_option autoImplicit false
namespace GoldbachZfcReduction.DualTriples
noncomputable section
open Filter Finset Real DualCounting Paper7PrimeRows UniformTransfer
open CollarPower Paper7Series Paper7PowerCut PowerWindow

def count (X Y : ℕ) := ∑ p ∈ active X Y, (mates X Y p).card

theorem cost (X : ℕ) (ε : ℝ) :
    total X ε ≤ count X (cut X ε) * (log X)^2 := by
  rw [total,count,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [weighted,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h,hm',hn⟩ := mem_filter.mp hm
  have hv := (mem_Ioc.mp h).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  rw [sq]
  exact mul_le_mul (log_le_log (by exact_mod_cast hn.pos) (by exact_mod_cast Nat.sub_le X (p*m)))
    (log_le_log (by exact_mod_cast hm'.pos) (by exact_mod_cast hv)) (log_natCast_nonneg _)
    (log_natCast_nonneg _)

theorem floor {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) : 3*ε ≤ coeff ε := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) h0
  linarith [(abs_le.mp (cubic h0 h1)).1]

theorem remove :
    ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1/6 → 4 ≤ ε*log T →
      ∀ X ∈ DualBracket.lower T ε (1*ε),
        ε*singular X*X / (log X)^2 ≤ count X (cut X ε) := by
  filter_upwards [DualMean.eventual (CollarPower.approximation 1),DualMean.eventual window]
    with T h hw
  intro ε h0 h1 hl X hx
  obtain ⟨hb,hu⟩ := mem_filter.mp hx
  obtain ⟨ht,hx',_⟩ := inside hb
  have hh := DualLevel.logs (hw X ht ε h0.le h1).1 ht hx'
  have hv : 0 < log X := by linarith [hh.1]
  have hk : 2/log X ≤ ε := by
    rw [div_le_iff₀ hv]
    linarith only [hl,mul_le_mul_of_nonneg_left
      (by linarith [hh.1,hh.2.2] : log T ≤ 2*log X) h0.le]
  have hs := Paper7Series.positive X
  have hm := (h X ht ε h0.le h1).2
  rw [scale,rpow_one] at hm
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (floor h0.le h1)
    (zero_le_one.trans hs)) (Nat.cast_nonneg (α:=ℝ) X)
  have hc := mul_le_mul_of_nonneg_right (hk.trans (le_mul_of_one_le_right h0.le hs))
    (Nat.cast_nonneg (α:=ℝ) X)
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (cost X ε)
  simp only [div_eq_mul_inv] at hm hc
  linarith only [hc,hf,hu,hm]

theorem positive :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1/6 →
      D ≤ ε*log T →
        δ*T ≤ ((block T).filter fun X =>
          ε*singular X*X / (log X)^2 ≤ count X (cut X ε)).card := by
  obtain ⟨δ,D,hδ,_,hD⟩ := DualBracket.relative (c:=1) (by norm_num)
  refine ⟨δ,max D 4,hδ,lt_max_of_lt_right (by norm_num),?_⟩
  filter_upwards [hD,remove] with T h hr
  intro ε h0 h1 ht
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  apply (h ε h0 h1 ha).1.trans
  exact Nat.cast_le.mpr (card_le_card fun X hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,hr ε h0 h1 hb X hx⟩)

end

#print axioms cost
#print axioms floor
#print axioms remove
#print axioms positive
end GoldbachZfcReduction.DualTriples
