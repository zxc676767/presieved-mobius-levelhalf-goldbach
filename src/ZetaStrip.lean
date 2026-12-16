import ZetaApprox

set_option autoImplicit false
namespace GoldbachZfcReduction.ZetaStrip
noncomputable section
open ZetaCell ZetaApprox

def line (x y : ℝ) : ℂ := 1 + (x:ℂ) + Complex.I * y

theorem product {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1+(x:ℂ))‖^3 * ‖riemannZeta (line x y)‖^4 *
      ‖riemannZeta (line x (2*y))‖ := by
  have h := DirichletCharacter.norm_LSeries_product_ge_one
    (1 : DirichletCharacter ℂ 1) hx y
  have h1 : 1 < (1+(x:ℂ)).re := by simp [hx]
  have h2 : 1 < (1+(x:ℂ)+Complex.I*y).re := by simp [hx]
  have h3 : 1 < (1+(x:ℂ)+2*Complex.I*y).re := by simp [hx]
  rw [one_pow] at h
  simp only [DirichletCharacter.LSeries_modOne_eq,LSeries_one_eq_riemannZeta h1,
    LSeries_one_eq_riemannZeta h2,LSeries_one_eq_riemannZeta h3,norm_mul,norm_pow] at h
  rw [show line x (2*y)=1+(x:ℂ)+2*Complex.I*y by unfold line; push_cast; ring]
  exact h

theorem axis {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) :
    ‖riemannZeta (1+(x:ℂ))‖ ≤ 16/x := by
  have hr : 1 < (1+(x:ℂ)).re := by simp [hx]
  have h := truncation hr (le_refl 1)
  have ht : ‖1+(x:ℂ)‖ ≤ 3 := (norm_add_le _ _).trans (by
    rw [norm_one,Complex.norm_real,Real.norm_of_nonneg hx.le]; linarith)
  rw [part,Finset.Icc_self,Finset.sum_singleton,Nat.cast_one,Nat.cast_one,Complex.one_cpow,
    div_one,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hx.le] at h
  have he := norm_sub_le_norm_sub_add_norm_sub (riemannZeta (1+(x:ℂ))) 1 0
  rw [sub_zero,sub_zero,norm_one] at he
  have hi : 7 + 2/x ≤ 16/x := by
    rw [← le_sub_iff_add_le, show (16:ℝ)/x-2/x=14/x by ring,le_div_iff₀ hx]
    linarith
  linarith

theorem approx {N : ℕ} {x t y : ℝ} (hx : 0 < x) (hu : x ≤ 2)
    (ht : 3 ≤ t) (hn : t^2 ≤ (N:ℝ)) (hy : t ≤ |y|) (hv : |y| ≤ 2*t) :
    ‖riemannZeta (line x y) - part (line x y) N‖ ≤ 12/t := by
  have hr : 1 < (line x y).re := by simp [line,hx]
  have hp : 0 < t := by linarith
  have hN : (1:ℝ) ≤ N := by nlinarith
  have h2 : t ≤ ‖line x y-1‖ := hy.trans (by
    simpa [line] using (Complex.abs_im_le_abs (line x y-1)))
  have h3 : ‖line x y‖ ≤ 3*t := by
    unfold line
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg hx.le,Complex.norm_real,Real.norm_eq_abs]
    linarith
  refine (truncation hr (show 1 ≤ N by exact_mod_cast hN)).trans ?_
  have he : 2*‖line x y‖/(N:ℝ) ≤ 2*(3*t)/t^2 :=
    div_le_div₀ (by positivity) (by linarith) (by positivity) hn
  have hw := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp h2
  refine (add_le_add he hw).trans ?_
  rw [show 2*(3*t)/t^2=6/t by field_simp; ring]
  linarith [show 0 ≤ 1/t by positivity,show (6:ℝ)/t=6*(1/t) by ring,
    show (2:ℝ)/t=2*(1/t) by ring,show (12:ℝ)/t=12*(1/t) by ring]

theorem comparison {N : ℕ} {u y δ : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hy : 3 ≤ |y|) (hn : |y|^2 ≤ (N:ℝ)) :
    ‖riemannZeta (line (u+δ) y)‖ ≤ ‖riemannZeta (line u y)‖ +
      (24/|y| + δ*(1+Real.log N)^2) := by
  have h1 := approx hu (by linarith) hy hn le_rfl (by linarith)
  have h2 := approx (add_pos hu hd) (by linarith) hy hn le_rfl (by linarith)
  have hN : 1 ≤ N := by exact_mod_cast (show (1:ℝ) ≤ N by nlinarith)
  have he := variation hd.le (s:=line u y) (by simp [line,hu.le]) hN
  rw [show line u y+δ=line (u+δ) y by unfold line; push_cast; ring] at he
  have ht := (norm_sub_le_norm_sub_add_norm_sub (riemannZeta (line (u+δ) y))
    (part (line (u+δ) y) N) (riemannZeta (line u y))).trans
    (add_le_add h2 ((norm_sub_le_norm_sub_add_norm_sub _ (part (line u y) N) _).trans
      (add_le_add he (by rw [norm_sub_rev]))))
  have hh := norm_sub_le_norm_sub_add_norm_sub (riemannZeta (line (u+δ) y)) (riemannZeta (line u y)) 0
  rw [sub_zero,sub_zero] at hh
  rw [show (24:ℝ)/|y|=12/|y|+12/|y| by ring]
  linarith

end

#print axioms product
#print axioms axis
#print axioms approx
#print axioms comparison
end GoldbachZfcReduction.ZetaStrip
