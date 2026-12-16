import DualMean
import DualCounting

set_option autoImplicit false
namespace GoldbachZfcReduction.DualMain
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange DualMean
open DualCounting CollarPower PowerWindow Paper7Series Paper7PowerCut

def error (X : ℕ) (ε : ℝ) := value X ε - coeff ε * singular X * X

theorem length_error :
    ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, T ≤ 2*L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |∑ X ∈ segment L T, (error X ε - residual X ε)| ≤ 464 * (T:ℝ) / log T * (DualSquare.J*T) := by
  filter_upwards [eventual RoughLength.approximation,eventual window,absorb 1] with T h hw hT
  intro L hL ε h0 h1
  have hl : 0 < log T := by linarith [hT.2.1]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (DualSquare.first (subset L T))
    (by positivity : 0 ≤ 464 * (T:ℝ) / log T))
  rw [mul_sum]
  refine sum_le_sum fun X hx => ?_
  obtain ⟨hs,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have ht : T ≤ 2*X := by omega
  have hh := DualLevel.logs (hw X ht ε h0 h1).1 ht hu
  have hlx : 0 < log X := by linarith [hh.1]
  have hp := zero_le_one.trans (Paper7Series.positive X)
  rw [show error X ε - residual X ε =
      (RoughLength.length X (cut X ε) - coeff ε*X)*singular X by
      unfold error DualMean.residual; ring,abs_mul,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_right _ hp
  apply (h X ht ε h0 h1).trans
  rw [div_le_div_iff₀ hlx hl]
  have hb := mul_le_mul (Nat.cast_le.mpr hu) (by linarith [hh.1,hh.2.2] : log T ≤ 2*log X)
    hl.le (Nat.cast_nonneg _)
  linarith only [hb]

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, T ≤ 2*L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |∑ X ∈ segment L T, error X ε| ≤ C*T^2 / log T := by
  obtain ⟨B,hb,hB⟩ := DualMean.total (A:=1) (by norm_num)
  have hj := DualSquare.pos
  refine ⟨464*DualSquare.J+B,by positivity,?_⟩
  filter_upwards [length_error,hB] with T h h'
  intro L hL ε h0 h1
  have hh := h L hL ε h0 h1
  have hu := h' L hL ε h0 h1
  rw [sum_sub_distrib] at hh
  rw [scale,rpow_one] at hu
  unfold DualCounting.segment at hh ⊢
  obtain ⟨a,b⟩ := abs_le.mp hh
  obtain ⟨c,d⟩ := abs_le.mp hu
  rw [abs_le]
  simp only [div_eq_mul_inv] at a b c d ⊢
  constructor <;> linarith only [a,b,c,d]

theorem small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ L : ℕ, T ≤ 2*L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |∑ X ∈ segment L T, error X ε| ≤ c*T^2 := by
  obtain ⟨B,_,hB⟩ := uniform
  filter_upwards [hB,absorb 1,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (B/c))] with T h ht h'
  intro L hL ε h0 h1
  have hl : 0 < log T := by linarith [ht.2.1]
  have hh : B/c ≤ log T := h'
  apply (h L hL ε h0 h1).trans
  rw [div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hh) (sq_nonneg (T:ℝ))]

end

#print axioms length_error
#print axioms uniform
#print axioms small
end GoldbachZfcReduction.DualMain
