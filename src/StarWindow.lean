import DualMain

set_option autoImplicit false
namespace GoldbachZfcReduction.StarWindow
noncomputable section
open Filter Finset Real UniformTransfer SquareScales DualCounting DualMain
open CollarPower PowerWindow Paper7Series Paper7PowerCut

def near (X : ℕ) (b : ℝ) := b*log (log X)/log X
def edge (T : ℕ) (b r : ℝ) := b*(log (log T)+r)/log T

theorem identity {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ⌊cap X A⌋₊ = cut X (near X (4*A+30)) := by
  filter_upwards [Paper7Dual.location ha,absorb 1] with X h hx
  have hl : 0 < log X := by linarith [hx.2.1]
  have hp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hs := h.2.2
  rw [Paper7Dual.size,Real.sqrt_eq_rpow] at hs
  unfold cut root
  congr 1
  apply mul_left_cancel₀ (show (X:ℝ)^(1/2:ℝ)*(log X)^(4*A+30) ≠ 0 by positivity)
  rw [hs]
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hp,log_rpow hp,log_rpow hl,near]
  field_simp; ring

theorem comparison {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T,
      edge T b (-1) ≤ near X b ∧ near X b ≤ edge T b 1 := by
  filter_upwards [DualMean.eventual window] with T h
  intro X hx
  obtain ⟨ht,hu,_⟩ := inside hx
  have hh := DualLevel.logs (h X ht 0 le_rfl (by norm_num)).1 ht hu
  have hl : 0 < log X := by linarith [hh.1]
  have hl' := hl.trans_le hh.2.1
  have hz := log_nonneg hh.1
  have h1 := log_le_log hl hh.2.1
  have h2 := log_le_log hl' (by linarith [hh.1,hh.2.2] : log T ≤ 2*log X)
  rw [log_mul (by norm_num) hl.ne'] at h2
  have h3 : log (log T) - 1 ≤ log (log X) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold edge near
  constructor
  · rw [div_le_div_iff₀ hl' hl]
    have hh' := mul_le_mul h3 hh.2.1 hl.le hz
    linarith only [mul_le_mul_of_nonneg_left hh' hb.le]
  rw [div_le_div_iff₀ hl hl']
  have hv := mul_le_mul_of_nonneg_left hh.2.2 hz
  have hq := mul_le_mul_of_nonneg_right h1 hl.le
  have hr : log (log X) ≤ log X := by linarith [log_le_sub_one_of_pos hl]
  have : log (log X)*log T ≤ (log (log T)+1)*log X := by linarith only [hv,hq,hr]
  linarith only [mul_le_mul_of_nonneg_left this hb.le]

end

#print axioms identity
#print axioms comparison
end GoldbachZfcReduction.StarWindow
