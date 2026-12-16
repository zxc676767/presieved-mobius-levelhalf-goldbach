import StarWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.StarScale
noncomputable section
open Filter Finset Real UniformTransfer SquareScales DualCounting StarWindow
open Paper7PowerCut

def cost (b : ℝ) := 64*b^2+8*b

theorem bound {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℕ in atTop, ∀ r : ℝ, -1 ≤ r → r ≤ 1 →
      0 < edge T b r ∧ edge T b r ≤ 1/6 ∧ (edge T b r)^2 * log T ≤ 16*b^2 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (576*b^2)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (2:ℝ))]
    with T hh hh'
  intro r h0 h1
  have hl : 576*b^2 ≤ log T := hh
  have hl' : 2 ≤ log (log T) := hh'
  have hp : 0 < log T := lt_of_lt_of_le (by positivity) hl
  have h := log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at h
  have hu : log (log T)+r ≤ 4*√(log T) := by linarith
  have hv : 0 < log (log T)+r := by linarith
  have hs := pow_le_pow_left₀ hv.le hu 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hs
  have hx : (edge T b r)^2 * log T ≤ 16*b^2 := by
    rw [edge,div_pow,mul_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b^2*log T)]
  have hy : (edge T b r)^2 ≤ (1/6:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hl,hx]
  exact ⟨by unfold edge; positivity,by nlinarith [sq_nonneg (edge T b r-1/6)],hx⟩

theorem close {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℕ in atTop, ∀ r : ℝ, -1 ≤ r → r ≤ 1 → ∀ X ∈ block T,
      |coeff (edge T b r) - 4*near X b| ≤ cost b / log T := by
  filter_upwards [bound hb,comparison hb,absorb 1] with T hu h ht
  intro r h0 h1 X hx
  have hl : 0 < log T := by linarith [ht.2.1]
  obtain ⟨ha,he,hz⟩ := hu r h0 h1
  have hv : |coeff (edge T b r) - 4*edge T b r| ≤ 64*b^2/log T := by
    apply (cubic ha.le he).trans
    rw [le_div_iff₀ hl]
    have ht' := mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (edge T b r)^2 * log T)
    linarith only [hz,ht']
  apply (abs_sub_le _ (4*edge T b r) _).trans
  rw [cost,add_div]
  refine add_le_add hv ?_
  obtain ⟨hh,hh'⟩ := h X hx
  have hh1 : edge T b (-1) ≤ edge T b r := by
    unfold edge
    gcongr
  have hh2 : edge T b r ≤ edge T b 1 := by
    unfold edge
    gcongr
  have ht' : edge T b 1 - edge T b (-1) = 2*b/log T := by unfold edge; ring
  rw [abs_le]
  simp only [div_eq_mul_inv] at ht' ⊢
  constructor <;> linarith only [hh,hh',hh1,hh2,ht']

end

#print axioms bound
#print axioms close
end GoldbachZfcReduction.StarScale
