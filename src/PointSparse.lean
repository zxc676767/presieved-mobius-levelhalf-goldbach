import PointCommon
import Paper7Point

set_option autoImplicit false
namespace GoldbachZfcReduction.PointSparse
noncomputable section
open Finset Filter Real UniformTransfer SquareScales DualPairs PointCommon PointShift
open scoped Classical

def weight (T : ℕ) (ε : ℝ) (e : Edge) := term T ε e.1 * term T ε e.2
def full (T : ℕ) := domain T ×ˢ domain T
def limit (T : ℕ) := ⌊(log T)^16⌋₊
def edges (T : ℕ) := (full T).filter fun e => e.2 ∉ group T (PointGraph.width T 1) e.1
def clean (T : ℕ) := edges T \ contaminated T (limit T)
def corr (ε : ℝ) (T : ℕ) := ∑ e ∈ clean T, weight T ε e

theorem energy (T : ℕ) (ε : ℝ) :
    ∑ e ∈ full T, (weight T ε e)^2 ≤ (2*ShiftEnergy.budget T)^2 := by
  have he : (∑ e ∈ full T, (weight T ε e)^2) =
      (∑ z ∈ domain T, (term T ε z)^2)^2 := by
    simp only [full,sum_product,weight,mul_pow,← mul_sum,← sum_mul]
    rw [sq]
  rw [he]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (PointShift.square T ε) 2

theorem sparse {T : ℕ} (hl : 1 ≤ log T) {s : Finset Edge} (hs : s ⊆ full T)
    (h : (s.card:ℝ) ≤ 64*T^2/(log T)^16) (ε : ℝ) :
    ∑ e ∈ s, |weight T ε e| ≤ 128*(T:ℝ)^2/log T := by
  have hp : 0 < log T := by linarith
  have hh : (∑ e ∈ s, |weight T ε e|)^2 ≤ (s.card:ℝ)*∑ e ∈ s, (weight T ε e)^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun e => |weight T ε e|)
  have hu := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (energy T ε)
  have hb : 2*ShiftEnergy.budget T ≤ 16*T*(log T)^7 := by
    have h1 := pow_le_pow_left₀ (VaughanDivisors.hpos T)
      (show VaughanDivisors.H T ≤ 2*log T by unfold VaughanDivisors.H; linarith) 3
    unfold ShiftEnergy.budget
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(T:ℝ)*(log T)^4)]
  have hn : 0 ≤ 2*ShiftEnergy.budget T := by
    have := VaughanDivisors.hpos T
    unfold ShiftEnergy.budget; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply (hh.trans (mul_le_mul h (hu.trans (pow_le_pow_left₀ hn hb 2))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans
  exact le_of_eq (by field_simp; ring)

theorem match_sum (T : ℕ) (ε : ℝ) :
    Paper7Point.far ε T = ∑ e ∈ edges T, weight T ε e := by
  rw [edges,sum_filter,full,sum_product,Paper7Point.far,PointGraph.remainder]
  refine sum_congr rfl fun z _ => ?_
  have he : domain T \ group T (PointGraph.width T 1) z =
      (domain T).filter (fun w => w ∉ group T (PointGraph.width T 1) z) := by ext; simp
  rw [he,sum_filter]
  rfl

theorem remove :
    ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ,
      |Paper7Point.far ε T - corr ε T| ≤ 128*(T:ℝ)^2/log T := by
  filter_upwards [absorb 1,margin 16 (1/4) (by norm_num)] with T h hm
  intro ε
  have ht : 0 < T := by linarith [h.1]
  have hl : 0 < log T := by linarith [h.2.1]
  have hh : (log T)^16 ≤ root T (1/4) := by
    have hv := hm.trans (half_le_self (by unfold root; positivity))
    exact_mod_cast hv
  have hw : (log T)^16 ≤ (limit T:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hv := PointCommon.all (by positivity) hw ht hh hl
  have he : clean T ⊆ edges T := sdiff_subset
  rw [match_sum,corr,← sum_sdiff he,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : edges T \ clean T ⊆ contaminated T (limit T) := by
    intro e he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp he
    by_contra hn
    exact h2 (mem_sdiff.mpr ⟨h1,hn⟩)
  exact sparse h.2.1 (sdiff_subset.trans (filter_subset _ _))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hv) ε

end

#print axioms energy
#print axioms sparse
#print axioms match_sum
#print axioms remove
end GoldbachZfcReduction.PointSparse
