import PerronBox

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronEdges
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox

theorem modulus (x t b : ℝ) :
    ‖ker b (pt x t)‖ = Real.exp (x*b) / ‖pt x t‖ := by
  rw [ker,norm_div,Complex.norm_eq_abs,Complex.abs_exp]
  simp [pt]

theorem horizontal {a u T t b : ℝ} (ht : 0 < T) (he : |t| = T)
    (ha : a*b ≤ u*b) (hl : |u-a| ≤ 2*T) :
    (1+T*|b|)*‖H (ker b) a u t‖ ≤ 3*Real.exp (u*b) := by
  have h : ∀ x : ℝ, ‖ker b (pt x t)‖ ≤ Real.exp (x*b)/T := by
    intro x
    rw [modulus]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht
      (by simpa [pt,he] using abs_im_le_abs (pt x t))
  have h1 : ‖H (ker b) a u t‖ ≤ 2*Real.exp (u*b) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x => ker b (pt x t)) (a:=a) (b:=u) (C:=Real.exp (u*b)/T) ?_).trans ?_
    · intro x hx
      refine (h x).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) ht.le)
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hx) with hx|hx <;>
        rcases le_total b 0 with hb|hb <;> nlinarith [hx.1,hx.2]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by field_simp; ring)
  have h2 : T*|b| *‖H (ker b) a u t‖ ≤ Real.exp (u*b) := by
    by_cases hb : b = 0
    · simp [hb]
    have hi : Continuous (fun x : ℝ => Real.exp (x*b)/T) := by fun_prop
    have hn : ‖H (ker b) a u t‖ ≤ |∫ x in a..u, Real.exp (x*b)/T| :=
      intervalIntegral.norm_integral_le_of_norm_le (Filter.Eventually.of_forall h)
        (hi.intervalIntegrable _ _)
    rw [intervalIntegral.integral_div,integral_comp_mul_right Real.exp hb,integral_exp,
      smul_eq_mul,abs_div,abs_mul,abs_inv,abs_of_pos ht,
      _root_.abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ha))] at hn
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ T*|b|)).trans ?_
    have hn' := abs_pos.mpr hb
    refine le_trans (b:=Real.exp (u*b) - Real.exp (a*b)) (le_of_eq ?_) (by linarith [Real.exp_pos (a*b)])
    field_simp [hn'.ne']
    ring
  linarith

theorem vertical {a u T b : ℝ} (ht : 0 < T) (he : |a| = T)
    (h : T*|b| ≤ 2*(u*b-a*b)) :
    (1+T*|b|)*‖V (ker b) a T‖ ≤ 4*Real.exp (u*b) := by
  have hv : ‖V (ker b) a T‖ ≤ 2 * Real.exp (a*b) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => ker b (pt a t)) (a:=-T) (b:=T) (C:=Real.exp (a*b)/T) ?_).trans ?_
    · intro t _
      rw [modulus]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht
        (by simpa [pt,he] using abs_re_le_abs (pt a t))
    rw [abs_of_pos (by linarith : 0 < T - -T)]
    exact le_of_eq (by field_simp; ring)
  have h1 := Real.add_one_le_exp (u*b-a*b)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h1
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+T*|b|)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (a*b)).le,Real.exp_pos (a*b)]

theorem sides {a u T b : ℝ} (ht : 0 < T) (he : |a| = T) (hl : |u-a| ≤ 2*T)
    (h : T*|b| ≤ 2*(u*b-a*b)) :
    (1+T*|b|)*‖edge (ker b) a u T‖ ≤ 10*Real.exp (u*b) := by
  have ha : a*b ≤ u*b := by linarith [show 0 ≤ T*|b| by positivity]
  have h1 := horizontal ht (show |-T| = T by rw [abs_neg,abs_of_pos ht]) ha hl
  have h2 := horizontal ht (abs_of_pos ht) ha hl
  have h3 := vertical ht he h
  have h4 := norm_add_le (V (ker b) a T) (I*(H (ker b) a u (-T) - H (ker b) a u T))
  rw [norm_mul,norm_I,one_mul] at h4
  refine (mul_le_mul_of_nonneg_left (h4.trans
    (add_le_add le_rfl (norm_sub_le _ _))) (by positivity : 0 ≤ 1+T*|b|)).trans ?_
  linarith only [h1,h2,h3]

theorem kernel {u T : ℝ} (hu : 0 < u) (ht : 2*u ≤ T) (b : ℝ) :
    (1+T*|b|)*‖V (ker b) u T - (if 0 ≤ b then mass u T else 0)‖ ≤
      10*Real.exp (u*b) := by
  have hp : 0 < T := by linarith
  split
  next hb =>
    rw [PerronBox.left hu hp]
    apply sides hp (by rw [abs_neg,abs_of_pos hp]) (by rw [abs_le]; constructor <;> linarith)
    rw [_root_.abs_of_nonneg hb]
    nlinarith
  next hb =>
    rw [sub_zero,PerronBox.right hu hp]
    apply sides hp (abs_of_pos hp) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_neg (lt_of_not_ge hb)]
    nlinarith [lt_of_not_ge hb]

end

#print axioms modulus
#print axioms horizontal
#print axioms vertical
#print axioms sides
#print axioms kernel
end GoldbachZfcReduction.PerronEdges
