import TwistModel

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistBarrier
noncomputable section
open DirichletCharacter TwistCoeffs TwistTail TwistModel PerronBox

variable {q m : ℕ} {T L u x t : ℝ} {χ : DirichletCharacter ℂ q}

def shift (L : ℝ) := 1/L^13

theorem product (χ : DirichletCharacter ℂ q) (hu : 0 < u) (t : ℝ) :
    1 ≤ ‖LSeries (bare (1 : DirichletCharacter ℂ q)) (1+u)‖^3 *
      ‖LSeries (bare χ) (1+pt u t)‖^4 * ‖LSeries (bare (χ^2)) (1+pt u (2*t))‖ := by
  have h := norm_LSeries_product_ge_one χ hu t
  rw [norm_mul,norm_mul,norm_pow,norm_pow] at h
  rw [show 1+pt u t = 1+(u:ℂ)+Complex.I*t by unfold pt; ring,
    show 1+pt u (2*t) = 1+(u:ℂ)+2*Complex.I*t by unfold pt; push_cast; ring]
  exact h

variable (h : Range m T L)
include h

theorem safety :
    0 < shift L ∧ 2*shift L ≤ 1/2 ∧ 2*shift L*L ≤ 1 ∧
    1/T^6 + 6*(2*shift L)*L^2 ≤ 1/(32*L^10) := by
  have hl : 1 ≤ L := by linarith [h.big]
  have hp : 0 < L := by linarith
  have ht : 1 ≤ T := by linarith [high h]
  have hh : 1024 ≤ L^13 := h.big.trans (le_self_pow₀ hl (by decide))
  unfold shift
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h.big (show 0 ≤ L by positivity),
      pow_le_pow_right₀ hl (by decide : 2 ≤ 13)]
  have hu : L^11 ≤ T^6 := (pow_le_pow_right₀ hl (by decide : 11 ≤ 22)).trans
    (h.height.trans (le_self_pow₀ ht (by decide)))
  refine (add_le_add (one_div_le_one_div_of_le (by positivity) hu) le_rfl).trans ?_
  rw [show 1/L^11+6*(2*(1/L^13))*L^2 = 13/L^11 by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show 416 ≤ L by linarith [h.big])
    (pow_nonneg hp.le 10)]

theorem shifted [NeZero q] (hc : χ^2 ≠ 1) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ shift L) (ht : |t| ≤ T) :
    1/(16*L^10) ≤ ‖LSeries (bare χ) (1+pt (u+shift L) t)‖ := by
  obtain ⟨hd,hw,_,_⟩ := safety h
  have hl : 0 < L := by linarith [h.big]
  have hr := add_pos hu hd
  have hr' : u+shift L ≤ 1 := by linarith
  have ha : ‖LSeries (bare (1 : DirichletCharacter ℂ q)) (1+((u+shift L:ℝ):ℂ))‖ ≤
      16*L^13 := by
    refine (axis _ hr hr').trans ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16) hd
      (show shift L ≤ u+shift L by linarith)).trans_eq ?_)
    unfold shift
    field_simp
  have hb : ‖LSeries (bare (χ^2)) (1+pt (u+shift L) (2*t))‖ ≤ 2*L := by
    have hs : 1 < (1+pt (u+shift L) (2*t)).re := by simp [pt,hr]
    have he := small h (plain _ hc) hq hr hr'
      (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith : |2*t| ≤ 2*T)
      (bare_sum _ hs)
    have hh := norm_sub_le_norm_sub_add_norm_sub (LSeries (bare (χ^2)) (1+pt (u+shift L) (2*t)))
      (poly (bare (χ^2)) (1+pt (u+shift L) (2*t)) m) 0
    rw [sub_zero,sub_zero] at hh
    have hj : 1/T^6 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith [high h]))
    linarith only [hh,he,hj,head (χ^2) m hs.le,h.width,h.big]
  by_contra! hbad
  have hh : (1:ℝ) ≤ (16*L^13)^3 * (1/(16*L^10))^4 * (2*L) :=
    (product χ hr t).trans (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 3)
        (pow_le_pow_left₀ (norm_nonneg _) hbad.le 4) (by positivity) (by positivity))
      hb (by positivity) (by positivity))
  have he : (16*L^13)^3 * (1/(16*L^10))^4 * (2*L) = 1/8 := by
    field_simp
    ring
  linarith only [hh,he]

theorem clear [NeZero q] (hc : χ^2 ≠ 1) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ shift L) (ht : |t| ≤ T)
    (hx : x ∈ Set.Icc (-(shift L)) u) :
    1/(32*L^10) ≤ ‖poly (bare χ) (1+pt x t) m‖ := by
  obtain ⟨hd,hw,hl,hs⟩ := safety h
  have hn : χ ≠ 1 := fun he => hc (by rw [he,one_pow])
  have hr := add_pos hu hd
  have he := small h (plain _ hn) hq hr (by linarith) (ht.trans (by linarith [high h]))
    (bare_sum _ (by simp [pt,hr]))
  have hv := variation χ (by positivity : 0 < 2*shift L) h.width hl
    (show u+shift L ≤ 2*shift L by linarith)
    (show x ∈ Set.Icc (-(2*shift L)) (u+shift L) from ⟨by linarith [hx.1],by linarith [hx.2]⟩) t
  have hh := norm_sub_le_norm_sub_add_norm_sub (LSeries (bare χ) (1+pt (u+shift L) t))
    (poly (bare χ) (1+pt x t) m) 0
  rw [sub_zero,sub_zero] at hh
  have hb := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hv)
  have hw' := shifted h hc hq hu hu' ht
  rw [show 1/(16*L^10) = 1/(32*L^10) + 1/(32*L^10) by ring] at hw'
  linarith only [hh,hb,hw',hs]

end

#print axioms product
#print axioms safety
#print axioms shifted
#print axioms clear
end GoldbachZfcReduction.TwistBarrier
