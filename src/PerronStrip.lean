import PerronShift

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronStrip
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronModel PerronPole PerronSeries

def proxy (m : ℕ) (y : ℝ) (z : ℂ) := exp (z*y) / P m z

structure Data (m : ℕ) (y u T r L : ℝ) : Prop where
  uy : u*y = 1
  positive : 0 < u
  span : u ≤ r
  short : r ≤ 1
  high : 2 ≤ T
  order : T^4 ≤ (m:ℝ)
  width : L = 1 + Real.log m
  big : 1 ≤ L
  small : r*L ≤ 1
  safe : (4/T^3 + 18*r*L^2)*L^11 ≤ 1/2
  decay : 2*Real.log T ≤ r*y
  lower : ∀ t : ℝ, |t| ≤ T → 1+|t| ≤ L^11 * ‖D (pt u t)‖

variable {m : ℕ} {y u T r L : ℝ} (h : Data m y u T r L)
include h

theorem index : 1 ≤ m := by
  exact_mod_cast ((one_le_pow₀ (show 1 ≤ T by linarith [h.high])).trans h.order)

theorem clear {x t : ℝ} (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    1+|t| ≤ 2*L^11 * ‖P m (pt x t)‖ := by
  have hl : 0 < L := by linarith [h.big]
  have hu := h.positive
  have hu' := h.span.trans h.short
  have he := PerronModel.error hu hu' h.high ht h.order
  have hv := PerronShift.variation (index h) (hu.trans_le h.span) h.width h.small
    hu hu' h.span hx t
  have hw := (norm_sub_le_norm_sub_add_norm_sub (D (pt u t)) (P m (pt u t)) (P m (pt x t))).trans
    (add_le_add he hv)
  have hh := norm_sub_le_norm_sub_add_norm_sub (D (pt u t)) (P m (pt x t)) 0
  rw [sub_zero,sub_zero] at hh
  have hs := mul_le_mul_of_nonneg_left (hh.trans (add_le_add hw le_rfl))
    (by positivity : 0 ≤ L^11)
  linarith only [h.lower t ht,hs,mul_le_mul_of_nonneg_left h.safe (by positivity : 0 ≤ 1+|t|)]

theorem nonzero {x t : ℝ} (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    P m (pt x t) ≠ 0 := by
  intro hz
  have he := clear h hx ht
  rw [hz,norm_zero,mul_zero] at he
  linarith [abs_nonneg t]

theorem move_model :
    V (proxy m y) u T = edge (proxy m y) (-r) u T := by
  apply move
  intro z hz
  have hi := mem_reProdIm.mp hz
  rw [Set.uIcc_of_le (by linarith [h.positive,h.span] : -r ≤ u),
    Set.uIcc_of_le (by linarith [h.high] : -T ≤ T)] at hi
  have he : P m z ≠ 0 := by
    have hw := nonzero h hi.1 (abs_le.mpr hi.2)
    simpa [pt] using hw
  exact (DifferentiableAt.div (by fun_prop) (entire (index h) z) he).differentiableWithinAt

theorem size_proxy {x t : ℝ} (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    ‖proxy m y (pt x t)‖ ≤ Real.exp (x*y) * (2*L^11/(1+|t|)) := by
  have hp := norm_pos_iff.mpr (nonzero h hx ht)
  rw [proxy,norm_div,Complex.norm_eq_abs,Complex.abs_exp,
    show (pt x t * y).re = x*y by simp [pt],div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← one_div,div_le_div_iff₀ hp (by positivity),one_mul]
  exact clear h hx ht

theorem compare {t : ℝ} (ht : |t| ≤ T) :
    ‖integrand y (pt u t) - proxy m y (pt u t)‖ ≤ 24*(L^11)^2/T^3 := by
  let z := pt u t
  have hu := h.positive
  have hh := h.span
  have hx : u ∈ Set.Icc (-r) u := ⟨by linarith,le_rfl⟩
  have hp := nonzero h hx ht
  have hz : z ≠ 0 := nz (.inl hu.ne')
  have hd : D z ≠ 0 := mul_ne_zero hz (riemannZeta_ne_zero_of_one_le_re (by simp [z,pt,hu.le]))
  have he : integrand y z - proxy m y z =
      exp (z*y) * (P m z-D z) / (D z * P m z) := by
    change P m z ≠ 0 at hp
    rw [show integrand y z = exp (z*y)/D z by unfold integrand PerronBox.ker D; ring,proxy]
    field_simp
    ring
  change ‖integrand y z - proxy m y z‖ ≤ _
  rw [he,norm_div,norm_mul,norm_mul,norm_sub_rev,Complex.norm_eq_abs,Complex.abs_exp,
    show (z*y).re = 1 by simpa [z,pt] using h.uy]
  have ht0 : 0 < T := by linarith [h.high]
  have h0 : 0 < L := by linarith [h.big]
  have h1 := mul_le_mul (h.lower t ht) (clear h hx ht) (by positivity) (by positivity)
  have h2 : 1+|t| ≤ L^11 * ‖D z‖ * (2*L^11 * ‖P m z‖) :=
    le_trans (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])) h1
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])
    (PerronModel.error hu (hh.trans h.short) h.high ht h.order)
    (norm_nonneg _) (by norm_num)) (by positivity : 0 ≤ ‖D z‖ * ‖P m z‖)).trans ?_
  rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hp)) (by positivity)]
  rw [mul_assoc, mul_assoc,div_mul_cancel₀ _ (by positivity : T^3 ≠ 0)]
  linarith only [h2]

end

#print axioms index
#print axioms clear
#print axioms nonzero
#print axioms move_model
#print axioms size_proxy
#print axioms compare
end GoldbachZfcReduction.PerronStrip
