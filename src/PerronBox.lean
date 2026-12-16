import ZetaGlobal
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronBox
noncomputable section
open Complex intervalIntegral MeasureTheory 

def pt (x t : ℝ) : ℂ := x + t*I
def ker (b : ℝ) (z : ℂ) := exp (z*b) / z
def V (f : ℂ → ℂ) (x T : ℝ) := ∫ t in -T..T, f (pt x t)
def H (f : ℂ → ℂ) (a u t : ℝ) := ∫ x in a..u, f (pt x t)
def edge (f : ℂ → ℂ) (a u T : ℝ) :=
  V f a T + I * (H f a u (-T) - H f a u T)
def mass (u T : ℝ) := V (ker 0) u T - edge (ker 0) (-T) u T

theorem move (f : ℂ → ℂ) (a u T : ℝ)
    (hf : DifferentiableOn ℂ f (Set.uIcc a u ×ℂ Set.uIcc (-T) T)) :
    V f u T = edge f a u T := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (pt a (-T)) (pt u T)
    (by simpa [pt] using hf)
  simp only [pt,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,mul_I_im,
    zero_add,smul_eq_mul] at h
  unfold edge V H pt
  apply mul_left_cancel₀ I_ne_zero
  rw [mul_add,← mul_assoc,I_mul_I]
  linear_combination h

theorem nz {x t : ℝ} (h : x ≠ 0 ∨ t ≠ 0) : pt x t ≠ 0 := by
  intro e
  rcases h with hx|ht
  · exact hx (by simpa [pt] using congrArg re e)
  · exact ht (by simpa [pt] using congrArg im e)

theorem cv {x : ℝ} (hx : x ≠ 0) (b : ℝ) :
    Continuous (fun t => ker b (pt x t)) :=
  Continuous.div (by unfold pt; fun_prop) (by unfold pt; fun_prop) (fun _ => nz (.inl hx))

theorem ch {t : ℝ} (ht : t ≠ 0) (b : ℝ) :
    Continuous (fun x => ker b (pt x t)) :=
  Continuous.div (by unfold pt; fun_prop) (by unfold pt; fun_prop) (fun _ => nz (.inr ht))

theorem left {u T : ℝ} (hu : 0 < u) (ht : 0 < T) (b : ℝ) :
    V (ker b) u T - mass u T = edge (ker b) (-T) u T := by
  let f := dslope (fun z : ℂ => exp (z*b)) 0
  have hd : DifferentiableOn ℂ f Set.univ :=
    (Complex.differentiableOn_dslope (Filter.univ_mem)).mpr
      (Differentiable.differentiableOn (by fun_prop))
  have he : ∀ z : ℂ, z ≠ 0 → f z = ker b z - ker 0 z := by
    intro z hz
    simp [f,dslope_of_ne _ hz,slope_def_field,ker,sub_div]
  have hv : ∀ x : ℝ, x ≠ 0 → V f x T = V (ker b) x T - V (ker 0) x T := by
    intro x hx
    unfold V
    rw [← integral_sub ((cv hx b).intervalIntegrable _ _) ((cv hx 0).intervalIntegrable _ _)]
    exact integral_congr fun _ _ => he _ (nz (.inl hx))
  have hh : ∀ t : ℝ, t ≠ 0 → H f (-T) u t = H (ker b) (-T) u t - H (ker 0) (-T) u t := by
    intro t h
    unfold H
    rw [← integral_sub ((ch h b).intervalIntegrable _ _) ((ch h 0).intervalIntegrable _ _)]
    exact integral_congr fun _ _ => he _ (nz (.inr h))
  have h := move f (-T) u T (hd.mono (Set.subset_univ _))
  rw [edge,hv u hu.ne',hv _ (neg_ne_zero.mpr ht.ne'),hh _ ht.ne',hh _ (neg_ne_zero.mpr ht.ne')] at h
  unfold mass edge
  linear_combination h

theorem right {u T : ℝ} (hu : 0 < u) (ht : 0 < T) (b : ℝ) :
    V (ker b) u T = edge (ker b) T u T := by
  apply move
  intro z hz
  have hp := (lt_min ht hu).trans_le (mem_reProdIm.mp hz).1.1
  have h : z ≠ 0 := by intro e; simp [e] at hp
  exact (DifferentiableAt.div (by fun_prop) (differentiableAt_id') h).differentiableWithinAt

end

#print axioms move
#print axioms nz
#print axioms cv
#print axioms ch
#print axioms left
#print axioms right
end GoldbachZfcReduction.PerronBox
