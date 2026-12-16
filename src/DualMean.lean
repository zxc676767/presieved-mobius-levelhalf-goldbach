import DualGrid

set_option autoImplicit false
namespace GoldbachZfcReduction.DualMean
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange DualPairs
open CollarPower DualBand PowerWindow Paper7Series

def residual (X : ℕ) (ε : ℝ) :=
    value X ε - RoughLength.length X (cut X ε) * singular X

def evenPart (X : ℕ) (ε : ℝ) := if Even X then residual X ε else 0

theorem eventual {P : ℕ → Prop} (h : ∀ᶠ X : ℕ in atTop, P X) :
    ∀ᶠ T : ℕ in atTop, ∀ X : ℕ, T ≤ 2*X → P X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2*N)] with T ht
  exact fun X hx => hN X (by omega)

theorem move {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ X : ℕ, X ≤ T → T ≤ 2*X →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |evenPart X ε - ∑ z ∈ domain T, kernel T ε z X| ≤ C*scale T A := by
  obtain ⟨C,hc,hC⟩ := Paper7Hyperbola.expansion ha
  refine ⟨C*2^A,by positivity,?_⟩
  filter_upwards [eventual hC,eventual geometry,eventual window,eventual (DualLevel.range ha)]
    with T h hg hw hr
  intro X hx ht ε h0 h1
  have hgood := (hw X ht ε h0 h1).1
  have hs := DualLevel.logs hgood ht hx
  have hl : 0 < log X := by linarith [hs.1]
  have hl' : 0 < log T := hl.trans_le hs.2.1
  rw [← DualGrid.grid hgood (hg X ht ε h0 h1).1 hx ht,evenPart,lifted]
  split
  · rename_i he
    apply (h X ht he ε h0 h1 _ (hr X ht T hx ht ε h0 h1)).trans
    have hv := rpow_le_rpow hl'.le (by linarith [hs.1,hs.2.2] : log T ≤ 2*log X) ha.le
    rw [mul_rpow (by norm_num) hl.le] at hv
    rw [scale,scale,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hu := mul_le_mul (Nat.cast_le.mpr hx) hv (by positivity) (by positivity : 0 ≤ (T:ℝ))
    linarith only [mul_le_mul_of_nonneg_left hu hc.le]
  · rw [sub_zero,abs_zero,scale]
    positivity

theorem total {A : ℝ} (ha : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, T ≤ 2*L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |∑ X ∈ (Ioc L T).filter Even, residual X ε| ≤ B*T*scale T A := by
  obtain ⟨C,hc,hC⟩ := move ha
  obtain ⟨K,hk,hK⟩ := DualGrid.uniform ha
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [hC,hK,absorb A] with T h hb ht
  intro L hL ε h0 h1
  have hl : 0 < log T := by linarith [ht.2.1]
  have hh : |(∑ X ∈ Ioc L T, evenPart X ε) -
      ∑ X ∈ Ioc L T, ∑ z ∈ domain T, kernel T ε z X| ≤ T*(C*scale T A) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _X ∈ Ioc L T, C*scale T A)
    · refine sum_le_sum fun X hX => ?_
      exact h X (mem_Ioc.mp hX).2 (by linarith [(mem_Ioc.mp hX).1]) ε h0 h1
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T L) (by unfold scale; positivity)
  rw [sum_comm (s:=Ioc L T) (t:=domain T)] at hh
  have hh' := (abs_sum_le_sum_abs _ _).trans (hb ε h1 L)
  rw [sum_filter]
  change |∑ X ∈ Ioc L T, evenPart X ε| ≤ _
  obtain ⟨a,b⟩ := abs_le.mp hh
  obtain ⟨c,d⟩ := abs_le.mp hh'
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d]

end

#print axioms eventual
#print axioms move
#print axioms total
end GoldbachZfcReduction.DualMean
