import SplitScale

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitGap
noncomputable section
open Filter Real SplitScale RoughLevels WeightedPan

def K (X : ℕ) := ⌊gap X⌋₊
def top (X : ℕ) := max (pivot X) (dual X (limit X 1))

theorem grows (A : ℝ) : ∀ᶠ X : ℕ in atTop, (log X)^A ≤ (K X:ℝ) := by
  filter_upwards [saving (A+1),basic,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2),
    diverges.eventually (eventually_ge_atTop 2)] with X h hx hL ht
  have hl : 2 ≤ log X := hL
  have hp : 0 < log X := by linarith
  have hs := Nat.lt_floor_add_one (gap X)
  have hg : 2 ≤ gap X := by
    have he := add_one_le_exp (t X/2)
    unfold gap; linarith
  rw [rpow_add_one hp.ne'] at h
  unfold K
  linarith only [hs,hg,h,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (log X)^A)]

theorem bounds :
    ∀ᶠ X : ℕ in atTop, 1 ≤ K X ∧ (pivot X:ℝ)*(gap X)^2 ≤ √X ∧
      (top X:ℝ) ≤ √X*(log X)^10 ∧ 8*(log X)^19 ≤ gap X := by
  filter_upwards [size,saving 20,grows 0,eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)]
    with X hs hg hk hx hL
  have hl : 8 ≤ log X := hL
  have hp : 0 < log X := by linarith
  have ht : 1 ≤ log X := by linarith
  rw [rpow_zero] at hk
  have hd := ProductFlip.upper (X:=X) (A:=1) hx hp
  rw [show (1:ℝ)+1+8=↑(10:ℕ) by norm_num,rpow_natCast] at hd
  rw [show (20:ℝ)=↑(20:ℕ) by norm_num,rpow_natCast,pow_succ] at hg
  have he : 8*(log X)^19 ≤ gap X := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hg
  have hu : 1 ≤ gap X := by linarith [show (1:ℝ) ≤ (log X)^19 from one_le_pow₀ ht]
  have hv : (pivot X:ℝ) ≤ √X := (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (show (1:ℝ) ≤ (gap X)^2 from one_le_pow₀ hu)).trans hs
  rw [top,Nat.cast_max]
  exact ⟨by exact_mod_cast hk,hs,max_le (hv.trans
    (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ ht))) hd,he⟩

theorem spacing :
    ∀ᶠ X : ℕ in atTop, ∀ p ≤ pivot X, ∀ q ≤ top X, 8*p*q*K X ≤ edge X := by
  filter_upwards [bounds,basic] with X h hx
  intro p hp q hq
  have hl : 0 < log X := by linarith [hx.1]
  have hg : 0 < gap X := exp_pos _
  have hk : (K X:ℝ) ≤ gap X := Nat.floor_le hg.le
  have hs := (Nat.cast_le.mpr hq).trans h.2.2.1
  have hm := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (sq_nonneg (gap X))).trans h.2.1
  apply Nat.le_floor
  push_cast
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 8*(p:ℝ)*(√X*(log X)^10)*gap X*(log X)^9 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
        hk (by positivity) (by positivity)) (by positivity)
    _ = (p:ℝ)*gap X*(8*(log X)^19)*√X := by ring
    _ ≤ p*gap X*gap X*√X := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.2.2.2 (by positivity)) (by positivity)
    _ ≤ (X:ℝ) := by
      rw [mul_assoc (p:ℝ),← sq (gap X)]
      exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq
        (mul_self_sqrt (Nat.cast_nonneg _))

theorem square :
    ∀ᶠ X : ℕ in atTop, pivot X ^ 2 ≤ edge X := by
  filter_upwards [spacing,bounds] with X h ht
  have hv := h _ le_rfl (pivot X) (le_max_left _ _)
  rw [sq]
  rw [mul_assoc 8, mul_assoc 8] at hv
  have hu : pivot X*pivot X ≤ pivot X*pivot X*K X := Nat.le_mul_of_pos_right _ ht.1
  omega

end

#print axioms grows
#print axioms bounds
#print axioms spacing
#print axioms square
end GoldbachZfcReduction.SplitGap
