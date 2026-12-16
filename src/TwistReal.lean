import TwistMean

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistAway
noncomputable section
open DirichletCharacter TwistCoeffs TwistTail TwistModel PerronBox
open TwistBarrier (shift product)

variable {q m : ℕ} {T L u x t B : ℝ} {χ : DirichletCharacter ℂ q}

structure Wide (m : ℕ) (T B L : ℝ) : Prop where
  param : Range m T B
  le : B ≤ L
  big : 1024 ≤ L
  height : L^22 ≤ T

variable (h : Wide m T B L)
include h

theorem safety :
    0 < shift L ∧ 2*shift L ≤ 1/2 ∧ 2*shift L*L ≤ 1 ∧
    1/T^6 + 6*(2*shift L)*L^2 ≤ 1/(32*L^10) := by
  have hl : 1 ≤ L := by linarith [h.big]
  have hp : 0 < L := by linarith
  have ht : 1 ≤ T := (one_le_pow₀ hl).trans h.height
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

theorem shifted [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ shift L) (ht : |t| ≤ T) (ha' : 1/L ≤ |t|) :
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
  have hb := TwistMean.twice (χ^2) h.param hq hr hr' ht h.le ha'
  by_contra! hbad
  have hh : (1:ℝ) ≤ (16*L^13)^3 * (1/(16*L^10))^4 * (4*L) :=
    (product χ hr t).trans (mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 3)
        (pow_le_pow_left₀ (norm_nonneg _) hbad.le 4) (by positivity) (by positivity))
      hb (by positivity) (by positivity))
  have he : (16*L^13)^3 * (1/(16*L^10))^4 * (4*L) = 1/4 := by
    field_simp
    ring
  linarith only [hh,he]

theorem clear [NeZero q] (hn : χ ≠ 1) (hq : (q:ℝ) ≤ T)
    (hu : 0 < u) (hu' : u ≤ shift L) (ht : |t| ≤ T) (ha' : 1/L ≤ |t|)
    (hx : x ∈ Set.Icc (-(shift L)) u) :
    1/(32*L^10) ≤ ‖poly (bare χ) (1+pt x t) m‖ := by
  obtain ⟨hd,hw,hl,hs⟩ := safety h
  have hr := add_pos hu hd
  have he := small h.param (plain _ hn) hq hr (by linarith) (ht.trans (by linarith [high h.param]))
    (bare_sum _ (by simp [pt,hr]))
  have hv := variation χ (by positivity : 0 < 2*shift L) h.param.width ((mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 2*shift L)).trans hl)
    (show u+shift L ≤ 2*shift L by linarith)
    (show x ∈ Set.Icc (-(2*shift L)) (u+shift L) from ⟨by linarith [hx.1],by linarith [hx.2]⟩) t
  have hh := norm_sub_le_norm_sub_add_norm_sub (LSeries (bare χ) (1+pt (u+shift L) t))
    (poly (bare χ) (1+pt x t) m) 0
  rw [sub_zero,sub_zero] at hh
  have hb := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hv)
  have hw' := shifted h χ hq hu hu' ht ha'
  rw [show 1/(16*L^10) = 1/(32*L^10) + 1/(32*L^10) by ring] at hw'
  have hv' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [h.param.big]) h.le 2)
    (by positivity : 0 ≤ 6*(2*shift L))
  linarith only [hh,hb,hw',hs,hv']

end

#print axioms safety
#print axioms shifted
#print axioms clear
end GoldbachZfcReduction.TwistAway

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistAxis
noncomputable section
open Filter Finset DirichletCharacter TwistCoeffs TwistTail TwistModel PerronBox
open scoped Topology

variable {q m : ℕ} {T B w t x : ℝ} {χ : DirichletCharacter ℂ q}

theorem limit [NeZero q] (h : Range m T B) (hq : (q:ℝ) ≤ T) (hn : χ ≠ 1) :
    ‖LFunction χ 1 - poly (bare χ) 1 m‖ ≤ 1/T^6 := by
  have h1 : ContinuousAt (fun u : ℝ => LFunction χ (1+(u:ℂ))) 0 := by
    have he : ContinuousAt (LFunction χ) (1+((0:ℝ):ℂ)) :=
      (differentiableAt_LFunction χ _ (.inr hn)).continuousAt
    exact he.comp (f:=fun u : ℝ => 1+(u:ℂ)) (by fun_prop)
  have h2 : ContinuousAt (fun u : ℝ => poly (bare χ) (1+(u:ℂ)) m) 0 :=
    ((entire (bare χ) m).continuous.comp Complex.continuous_ofReal).continuousAt
  have hw := ((h1.sub h2).norm.continuousWithinAt (s:=Set.Ioi 0))
  simp only [ContinuousWithinAt,Complex.ofReal_zero,add_zero] at hw
  apply le_of_tendsto hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))] with u hu hu'
  have hu0 : 0 < u := hu
  have ht : |(0:ℝ)| ≤ 2*T := by rw [abs_zero]; linarith [high h]
  have he := small h (plain χ hn) hq hu0 hu' ht (bare_sum χ (by simp [pt,hu0]))
  rw [LFunction_eq_LSeries χ (by simp [hu0])]
  simpa only [pt,Complex.ofReal_zero,zero_mul,add_zero] using he

theorem deviation {z : ℂ} (χ : DirichletCharacter ℂ q) (hw : B = 1+Real.log m)
    (hz : ‖z‖*B ≤ 1) :
    ‖poly (bare χ) (1+z) m - poly (bare χ) 1 m‖ ≤ 2*‖z‖*B^2 := by
  have hb : 0 < B := by linarith [Real.log_natCast_nonneg m]
  have hj : ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹ ≤ B := by rw [hw]; exact DivisorTail.harmonic m
  unfold poly
  rw [← sum_sub_distrib,show 2*‖z‖*B^2 = (2*‖z‖*B)*B by ring]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*‖z‖*B)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp := (mem_Icc.mp hn).1
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hp
  have hl : ‖Complex.log n * -z‖ ≤ ‖z‖*B := by
    rw [norm_mul,norm_neg,mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg n),
      Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (log_cap hw hn) (norm_nonneg _)
  have he : ‖(n:ℂ)^(-z)-1‖ ≤ 2*‖z‖*B := by
    rw [Complex.cpow_def_of_ne_zero h0,mul_assoc]
    exact (Complex.abs_exp_sub_one_le (hl.trans hz)).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  rw [← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (show ‖bare χ n‖ ≤ 1 from χ.norm_le_one _)).trans
  rw [PerronShift.factor hp,Complex.cpow_neg (n:ℂ) 1,Complex.cpow_one,← mul_sub_one,
    norm_mul,norm_inv,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem near [NeZero q] (h : Range m T B) (hq : (q:ℝ) ≤ T) (hn : χ ≠ 1)
    (hw : B^22 ≤ w) (ht : w ≤ T) (hv : 1/w ≤ ‖LFunction χ 1‖)
    (he : |t| ≤ 1/w^2) (hx : |x| ≤ 1/w^2) :
    1/(2*w) ≤ ‖poly (bare χ) (1+pt x t) m‖ := by
  have hb : 1 ≤ B := by linarith [h.big]
  have hb0 : 0 < B := by linarith
  have hw' : 1024 ≤ w := h.big.trans ((le_self_pow₀ hb (by decide)).trans hw)
  have hp : 0 < w := by linarith
  have ht0 : 0 < T := by linarith
  have hm : 16*B^2 ≤ w := by
    refine le_trans (b:=B^3) ?_ ((pow_le_pow_right₀ hb (by decide : 3 ≤ 22)).trans hw)
    rw [pow_succ' B 2]
    exact mul_le_mul_of_nonneg_right (by linarith [h.big]) (by positivity)
  have hz : ‖pt x t‖ ≤ 2/w^2 := by
    refine (norm_add_le (x:ℂ) (t*Complex.I)).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,show 2/w^2=1/w^2+1/w^2 by ring]
    exact add_le_add hx he
  have hd : ‖pt x t‖*B ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hz hb0.le).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [le_self_pow₀ hb (by decide : 2 ≠ (0:ℕ))]
  have hf : 2*‖pt x t‖*B^2 ≤ 1/(4*w) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm hp.le]
  have ha : 1/T^6 ≤ 1/(4*w) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine le_trans (b:=T^2) ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 2 ≤ 6))
    nlinarith
  have h1 := norm_sub_le_norm_sub_add_norm_sub (LFunction χ 1) (poly (bare χ) 1 m) 0
  have h2 := norm_sub_le_norm_sub_add_norm_sub (poly (bare χ) 1 m) (poly (bare χ) (1+pt x t) m) 0
  rw [sub_zero,sub_zero] at h1 h2
  rw [norm_sub_rev] at h2
  linarith only [hv,h1,h2,limit h hq hn,ha,deviation χ h.width hd,hf,
    show 1/w = 1/(2*w)+1/(4*w)+1/(4*w) by ring]

end

#print axioms limit
#print axioms deviation
#print axioms near
end GoldbachZfcReduction.TwistAxis
