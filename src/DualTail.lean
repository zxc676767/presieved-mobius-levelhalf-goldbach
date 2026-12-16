import DualMain

set_option autoImplicit false
namespace GoldbachZfcReduction.DualTail
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange DualMean
open DualCounting CollarPower PowerWindow Paper7Series RoughTotal PowerLengths RoughLevels

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, T ≤ 2*L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ D : ℕ → ℕ → ℕ,
      (∀ X ∈ segment L T, admissible X (cut X ε) A (D X)) →
      |∑ X ∈ segment L T, RoughPrimeSum.pure X (cut X ε) (D X)| ≤ K*T*scale T A := by
  obtain ⟨B,hb,hB⟩ := DualMean.total ha
  obtain ⟨C,hc,hC⟩ := Paper7Hyperbola.expansion ha
  refine ⟨B+C*2^A,by positivity,?_⟩
  filter_upwards [hB,eventual hC,eventual window,absorb A] with T hh h hw _hT
  intro L hL ε h0 h1 D hd
  have hu : |∑ X ∈ segment L T, (residual X ε -
      RoughPrimeSum.pure X (cut X ε) (D X))| ≤ T*(C*2^A*scale T A) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _X ∈ segment L T, C*2^A*scale T A)
    · refine sum_le_sum fun X hX => ?_
      obtain ⟨hz,he⟩ := mem_filter.mp hX
      obtain ⟨ha',hx⟩ := mem_Ioc.mp hz
      have ht : T ≤ 2*X := by omega
      have hs := DualLevel.logs (hw X ht ε h0 h1).1 ht hx
      have hl : 0 < log X := by linarith [hs.1]
      have hl' : 0 < log T := hl.trans_le hs.2.1
      apply (h X ht he ε h0 h1 _ (hd X hX)).trans
      have hv := rpow_le_rpow hl'.le (by linarith [hs.1,hs.2.2] : log T ≤ 2*log X) ha.le
      rw [mul_rpow (by norm_num) hl.le] at hv
      rw [scale,scale,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have hu := mul_le_mul (Nat.cast_le.mpr hx) hv (by positivity) (by positivity : 0 ≤ (T:ℝ))
      linarith only [mul_le_mul_of_nonneg_left hu hc.le]
    rw [sum_const,nsmul_eq_mul]
    have hn : (segment L T).card ≤ T := by
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card (subset L T)
    have hlog : 0 < log T := by linarith [_hT.2.1]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by unfold scale; positivity)
  rw [sum_sub_distrib] at hu
  have hb' : |∑ X ∈ segment L T, residual X ε| ≤ B*T*scale T A := hh L hL ε h0 h1
  obtain ⟨h2,h3⟩ := abs_le.mp hu
  obtain ⟨h4,h5⟩ := abs_le.mp hb'
  rw [abs_le]
  constructor <;> linarith only [h2,h3,h4,h5]

theorem canonical :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, T ≤ 2*L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |∑ X ∈ segment L T, Paper7Long.residual X ε| ≤ K*T^2/log T := by
  obtain ⟨K,hk,hK⟩ := uniform (A:=1) (by norm_num)
  refine ⟨K,hk,?_⟩
  filter_upwards [hK,eventual (RoughTotal.canonical (A:=1) (by norm_num))] with T h hu
  intro L hL ε h0 h1
  have hh := h L hL ε h0 h1 (fun X p => limit (stop X p) 1) (fun X hx =>
    hu X (by have := (mem_Ioc.mp (mem_filter.mp hx).1).1; omega) ε h0 h1)
  rw [scale,rpow_one] at hh
  exact hh.trans (le_of_eq (by ring))

end

#print axioms uniform
#print axioms canonical
end GoldbachZfcReduction.DualTail
