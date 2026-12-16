import PerronStrip

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronContour
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronModel PerronSeries PerronStrip

variable {m : ℕ} {y u T r L : ℝ} (h : Data m y u T r L)
include h

theorem comparison :
    ‖V (integrand y) u T - V (proxy m y) u T‖ ≤ 48*(L^11)^2/T^2 := by
  have hp : 0 < T := by linarith [h.high]
  have hu := h.positive
  have hx : u ∈ Set.Icc (-r) u := ⟨by linarith [h.span],le_rfl⟩
  have hc : Continuous (fun t => pt u t) := by unfold pt; fun_prop
  have hi : Continuous (fun t => integrand y (pt u t)) := by
    apply (cv hu.ne' y).mul
    refine Continuous.inv₀ (continuous_iff_continuousAt.mpr fun t => ?_) ?_
    · have hn : 1+pt u t ≠ 1 := by simpa using (nz (x:=u) (t:=t) (.inl hu.ne'))
      exact (differentiableAt_riemannZeta hn).continuousAt.comp (f:=fun v => 1+pt u v)
        (continuous_const.add hc).continuousAt
    exact fun t => riemannZeta_ne_zero_of_one_le_re (by simp [pt,hu.le])
  have hj : ContinuousOn (fun t => proxy m y (pt u t)) (Set.uIcc (-T) T) := by
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)]
    exact ContinuousOn.div (by unfold pt; fun_prop)
      (((entire (index h)).continuous.comp hc).continuousOn)
      (fun _ ht => nonzero h hx (abs_le.mpr ht))
  unfold V
  rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) hj.intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=24*(L^11)^2/T^3) ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
    exact fun t ht => PerronStrip.compare h (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [abs_of_pos (by linarith : 0 < T - -T)]
  exact le_of_eq (by field_simp; ring)

theorem side {t : ℝ} (ht : |t| = T) : ‖H (proxy m y) (-r) u t‖ ≤ 12*L^11/T := by
  have hu := h.positive
  have hr := h.span
  have hp : 0 < T := by linarith [h.high]
  have hy : 0 < y := pos_of_mul_pos_right (by rw [h.uy]; norm_num : 0 < u*y) hu.le
  have hl : 0 < L := by linarith [h.big]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => proxy m y (pt x t)) (a:=-r) (b:=u) (C:=3*(2*L^11/T)) ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith : -r ≤ u)]
    intro x hx
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 hy.le)
    rw [h.uy] at he
    refine (size_proxy h ⟨hx.1.le,hx.2⟩ ht.le).trans (mul_le_mul
      (by linarith [Real.exp_one_lt_d9]) ?_ (by positivity) (by norm_num))
    exact div_le_div_of_nonneg_left (by positivity) hp (by linarith)
  rw [abs_of_pos (by linarith : 0 < u - -r)]
  exact (mul_le_mul_of_nonneg_left (show u - -r ≤ 2 by linarith [h.short])
    (by positivity)).trans_eq (by ring)

theorem far : ‖V (proxy m y) (-r) T‖ ≤ 4*L^11/T := by
  have hu := h.positive
  have hr := h.span
  have hp : 0 < T := by linarith [h.high]
  have hl : 0 < L := by linarith [h.big]
  have he : Real.exp (-r*y) ≤ 1/T^2 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hd := Real.exp_le_exp.mpr h.decay
    rw [two_mul,Real.exp_add,Real.exp_log hp] at hd
    rwa [sq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => proxy m y (pt (-r) t)) (a:=-T) (b:=T) (C:=1/T^2*(2*L^11)) ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
    intro t ht
    refine (size_proxy h (x:=-r) ⟨le_rfl,by linarith⟩ (abs_le.mpr ⟨ht.1.le,ht.2⟩)).trans
      (mul_le_mul he ?_ (by positivity) (by positivity))
    exact div_le_self (by positivity) (by linarith [abs_nonneg t])
  rw [abs_of_pos (by linarith : 0 < T - -T)]
  exact le_of_eq (by field_simp; ring)

theorem bound : ‖V (integrand y) u T‖ ≤ 76*L^22/T := by
  have hp : 1 ≤ T := by linarith [h.high]
  have hl := h.big
  have he := norm_sub_le_norm_sub_add_norm_sub (V (integrand y) u T) (V (proxy m y) u T) 0
  rw [sub_zero,sub_zero] at he
  refine he.trans ((add_le_add (comparison h) le_rfl).trans ?_)
  rw [move_model h,edge]
  have hw := norm_add_le (V (proxy m y) (-r) T)
    (I*(H (proxy m y) (-r) u (-T)-H (proxy m y) (-r) u T))
  rw [norm_mul,norm_I,one_mul] at hw
  have hs := hw.trans (add_le_add (far h) ((norm_sub_le _ _).trans
    (add_le_add (side h (by rw [abs_neg, _root_.abs_of_nonneg (by linarith : 0 ≤ T)]))
      (side h (_root_.abs_of_nonneg (by linarith : 0 ≤ T))))))
  refine (add_le_add le_rfl hs).trans ?_
  have hh : L^11 ≤ L^22 := pow_le_pow_right₀ hl (by decide)
  rw [← pow_mul,show 11*2 = 22 by decide]
  have hh' := div_le_div_of_nonneg_left (by positivity : 0 ≤ 48*L^22)
    (by linarith : 0 < T) (le_self_pow₀ hp (by decide : 2 ≠ (0:ℕ)))
  have ht := div_le_div_of_nonneg_right hh (by linarith : 0 ≤ T)
  simp only [div_eq_mul_inv] at ht hh' ⊢
  linarith only [ht,hh']

end

#print axioms comparison
#print axioms side
#print axioms far
#print axioms bound
end GoldbachZfcReduction.PerronContour
