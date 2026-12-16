import TwistMass
import TwistModel

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistSharp
noncomputable section
open Finset Filter MeasureTheory intervalIntegral PerronBox PerronWindow TwistCoeffs TwistMass

variable {q N : ℕ} {u T d : ℝ} (χ : DirichletCharacter ℂ q)

def signal (y : ℝ) (z : ℂ) := Complex.exp (z*y) / (1+z) * LSeries (mang χ) (1+z)
def piece (N M : ℕ) (z : ℂ) :=
  ∑ n ∈ Icc 1 M, mang χ n / N * ker (gap N n) (1+z)

theorem split_term {n : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (z : ℂ) :
    mang χ n / N * ker (gap N n) (1+z) =
    Complex.exp (z * Real.log N) / (1+z) * (mang χ n * (n:ℂ)^(-(1+z))) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [PerronBox.ker,gap,Complex.ofReal_sub,mul_sub,Complex.exp_sub,
    add_mul (1:ℂ) z (Real.log N),one_mul,Complex.exp_add,← Complex.ofReal_exp,
    Real.exp_log (by exact_mod_cast hN : (0:ℝ) < N),Complex.ofReal_natCast,
    Complex.cpow_neg,Complex.cpow_def_of_ne_zero hn0,
    Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast,mul_comm (1+z) (Complex.log n)]
  conv_rhs =>
    rw [← one_mul (Complex.exp _ / _ * _)]
    lhs
    rw [← inv_mul_cancel₀ hN0]
  ring

theorem point_limit (hN : 1 ≤ N) (hu : 0 < u) (t : ℝ) :
    Tendsto (fun M => piece χ N M (pt u t)) atTop (nhds (signal χ (Real.log N) (pt u t))) := by
  have hs := TwistTail.series (mang_sum χ (by simp [pt,hu] : 1 < (1+pt u t).re))
  refine (hs.const_mul (Complex.exp (pt u t * Real.log N) / (1+pt u t))).congr'
    (Eventually.of_forall fun M => ?_)
  change Complex.exp (pt u t * Real.log N) / (1+pt u t) *
    TwistTail.poly (mang χ) (1+pt u t) M = piece χ N M (pt u t)
  rw [TwistTail.poly,mul_sum,piece]
  exact sum_congr rfl fun n hn => (split_term χ (mem_Icc.mp hn).1 hN _).symm

theorem plus (u t : ℝ) : 1 + pt u t = pt (1+u) t := by
  unfold pt
  push_cast
  ring

theorem dom (hN : 1 ≤ N) (hu : 0 < u) (hu' : u ≤ 1) (hy : u*Real.log N = 1)
    (M : ℕ) (t : ℝ) : ‖piece χ N M (pt u t)‖ ≤ 3*(64/u^2) := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (total_log hu hu' M) (by norm_num : (0:ℝ) ≤ 3)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul,plus,PerronEdges.modulus]
  have hz : 1 ≤ ‖pt (1+u) t‖ := by
    have he := Complex.abs_re_le_abs (pt (1+u) t)
    simpa [pt,abs_of_pos (show 0 < 1+u by linarith)] using
      (le_trans (by simp [pt,abs_of_pos (show 0 < 1+u by linarith),hu.le] :
        1 ≤ |(pt (1+u) t).re|) he)
  exact (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hz)
    (norm_nonneg _)).trans (term_bound χ hN (mem_Icc.mp hn).1 hy)

theorem inversion (hN : 1 ≤ N) (hu : 0 < u) (hu' : u ≤ 1) (hy : u*Real.log N = 1) (T : ℝ) :
    Tendsto (fun M => ∑ n ∈ Icc 1 M, mang χ n / N * V (ker (gap N n)) (1+u) T)
      atTop (nhds (V (signal χ (Real.log N)) u T)) := by
  have hp : 0 < 1+u := by linarith
  have hh : Tendsto (fun M => V (piece χ N M) u T)
      atTop (nhds (V (signal χ (Real.log N)) u T)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 3*(64/u^2))
    · refine Eventually.of_forall fun M => Continuous.aestronglyMeasurable ?_
      simp only [piece,plus]
      exact continuous_finset_sum _ fun _ _ => continuous_const.mul (cv hp.ne' _)
    · exact Eventually.of_forall fun M => Eventually.of_forall fun t _ => dom χ hN hu hu' hy M t
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ => point_limit χ hN hu t
  refine hh.congr' (Eventually.of_forall fun M => ?_)
  unfold V piece
  simp only [plus]
  rw [intervalIntegral.integral_finset_sum]
  · exact sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  exact fun n _ => (continuous_const.mul (cv hp.ne' (gap N n))).intervalIntegrable _ _

theorem cutoff {M : ℕ} (hm : N ≤ M) (u T : ℝ) :
    (∑ n ∈ Icc 1 M, mang χ n / N * (if n ≤ N then mass u T else 0)) =
      BVCharacter.twist χ N / N * mass u T := by
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul,← sum_div]
  have hf : (Icc 1 M).filter (fun n => n ≤ N) = Icc 1 N := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [hf]
  rfl

theorem sharp (hN : 1 ≤ N) (hu : 0 < u) (hu' : u ≤ 1) (ht : 2*(1+u) ≤ T)
    (hy : u*Real.log N = 1) (hd : 0 < d) (hs : d ≤ 1/2) :
    ‖BVCharacter.twist χ N‖ / N ≤ ‖V (signal χ (Real.log N)) u T‖ +
      ((180*d+60/(N:ℝ))*Real.log N+30/(T*d)*(64/u^2)) := by
  let z := BVCharacter.twist χ N / (N:ℂ)
  have h : ‖V (signal χ (Real.log N)) u T - z*mass (1+u) T‖ ≤
      (180*d+60/(N:ℝ))*Real.log N+30/(T*d)*(64/u^2) := by
    apply le_of_tendsto (((inversion χ hN hu hu' hy T).sub_const (z*mass (1+u) T)).norm)
    filter_upwards [eventually_ge_atTop N] with M hm
    unfold z
    rw [← cutoff χ hm,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun n hn => coefficient χ (mem_Icc.mp hn).1 hN hu hu' ht hy hd hs)).trans ?_)
    rw [sum_add_distrib,← mul_sum,← sum_mul]
    have hp : 0 < T := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_right (cost hN hd hs M) (Real.log_natCast_nonneg N))
      (mul_le_mul_of_nonneg_left (total_log hu hu' M) (by positivity))
  have hb := norm_sub_le_norm_sub_add_norm_sub (z*mass (1+u) T) (V (signal χ (Real.log N)) u T) 0
  rw [sub_zero,sub_zero,norm_sub_rev,norm_mul] at hb
  have hz : ‖BVCharacter.twist χ N‖ / N = ‖z‖ := by unfold z; rw [norm_div,Complex.norm_natCast]
  rw [hz]
  linarith only [h,hb,le_mul_of_one_le_right (norm_nonneg z)
    (PerronMass.lower (by positivity : 0 < 1+u) (by linarith : 0 < T))]

end

#print axioms split_term
#print axioms point_limit
#print axioms plus
#print axioms dom
#print axioms inversion
#print axioms cutoff
#print axioms sharp
end GoldbachZfcReduction.TwistSharp

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistStrip
noncomputable section
open Complex Filter DirichletCharacter TwistCoeffs TwistTail TwistModel PerronBox

variable {q m : ℕ} {y u T L r x t : ℝ} {χ : DirichletCharacter ℂ q}

def ratio (χ : DirichletCharacter ℂ q) (m : ℕ) (z : ℂ) :=
  poly (logs χ) (1+z) m / poly (bare χ) (1+z) m

def proxy (χ : DirichletCharacter ℂ q) (m : ℕ) (y : ℝ) (z : ℂ) :=
  exp (z*y) / (1+z) * ratio χ m z

structure Data (χ : DirichletCharacter ℂ q) (m : ℕ) (y u T L r : ℝ) : Prop where
  param : Range m T L
  big : L^22 ≤ y
  top : y ≤ T
  scale : u*y = 1
  pos : 0 < u
  span : u ≤ r
  short : r ≤ 1/2
  tiny : r*L ≤ 1
  decay : 2*Real.log T ≤ r*y
  level : (q:ℝ) ≤ T
  nontriv : χ ≠ 1
  lower : ∀ t : ℝ, |t| ≤ T → ∀ x ∈ Set.Icc (-r) u,
    1/y ≤ ‖poly (bare χ) (1+pt x t) m‖

theorem norm_plus (hx : -(1/2) ≤ x) (t : ℝ) : 1/2 ≤ ‖1+pt x t‖ := by
  refine (le_trans (b:=|(1+pt x t).re|) ?_ (Complex.abs_re_le_abs _))
  apply le_trans _ (le_abs_self _)
  simp [pt]
  linarith

theorem l_cont (χ : DirichletCharacter ℂ q) (hu : 0 < u) :
    Continuous (fun t => LSeries (mang χ) (1+pt u t)) := by
  have hb := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f:=mang χ) (x:=1) (fun _ h => mang_sum χ (by simpa using h))
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs := lt_of_le_of_lt hb (EReal.coe_lt_coe_iff.mpr
    (show 1 < (1+pt u t).re by simp [pt,hu]))
  exact (LSeries_hasDerivAt hs).continuousAt.comp (f:=fun t => 1+pt u t)
    (by unfold pt; fun_prop)

variable (h : Data χ m y u T L r)
include h

theorem y_big : 1 ≤ y := (one_le_pow₀ (by linarith [h.param.big] : 1 ≤ L)).trans h.big

theorem nonzero (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    poly (bare χ) (1+pt x t) m ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (one_div_pos.mpr (by linarith [y_big h])) (h.lower t ht x hx))

theorem bound (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    ‖ratio χ m (pt x t)‖ ≤ 3*y^2 := by
  have hy : 0 < y := by linarith [y_big h]
  have hr := h.pos.trans_le h.span
  have hl : L^2 ≤ y := (pow_le_pow_right₀ (by linarith [h.param.big] : 1 ≤ L)
    (by decide : 2 ≤ 22)).trans h.big
  rw [ratio,norm_div]
  exact (div_le_div₀ (by positivity)
    ((numerator χ hr h.param.width h.tiny hx.1 t).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity) (h.lower t ht x hx)).trans_eq
      (by field_simp; ring)

theorem move_proxy : V (proxy χ m y) u T = edge (proxy χ m y) (-r) u T := by
  apply move
  intro z hz
  have hi := mem_reProdIm.mp hz
  rw [Set.uIcc_of_le (by linarith [h.pos,h.span] : -r ≤ u),
    Set.uIcc_of_le (by linarith [high h.param] : -T ≤ T)] at hi
  have he : poly (bare χ) (1+z) m ≠ 0 := by
    simpa [pt] using nonzero h hi.1 (abs_le.mpr hi.2)
  have hz' : 1+z ≠ 0 := by
    intro hh
    have ha := congrArg Complex.re hh
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at ha
    linarith [hi.1.1,h.short]
  apply DifferentiableAt.differentiableWithinAt
  unfold proxy ratio
  exact DifferentiableAt.mul (DifferentiableAt.div (by fun_prop) (by fun_prop) hz')
    (DifferentiableAt.div (entire (logs χ) m z) (entire (bare χ) m z) he)

theorem compare [NeZero q] (ht : |t| ≤ T) :
    ‖LSeries (mang χ) (1+pt u t) - ratio χ m (pt u t)‖ ≤ 65/T^3 := by
  let s := 1+pt u t
  let F := LSeries (mang χ) s
  let P := poly (bare χ) s m
  let Q := poly (logs χ) s m
  have hy := y_big h
  have hT : 1 ≤ T := hy.trans h.top
  have hp : 0 < T := by linarith
  have hu' : u ≤ 1 := by linarith [h.span,h.short]
  have hs : 1 < s.re := by simp [s,pt,h.pos]
  have hx : u ∈ Set.Icc (-r) u := ⟨by linarith [h.pos,h.span],le_rfl⟩
  have hn : P ≠ 0 := nonzero h hx ht
  have he : F-Q/P = (F*(P-LSeries (bare χ) s)+(LSeries (logs χ) s-Q))/P := by
    rw [← TwistCoeffs.identity χ hs]
    change F-Q/P = (F*(P-LSeries (bare χ) s)+(F*LSeries (bare χ) s-Q))/P
    field_simp
    ring
  have ht' : |t| ≤ 2*T := by linarith
  have ha := small h.param (plain _ h.nontriv) h.level h.pos hu' ht' (bare_sum χ hs)
  have hb := small h.param (weighted _ h.nontriv) h.level h.pos hu' ht' (logs_sum χ hs)
  have hf : ‖F‖ ≤ 64*T^2 := by
    refine (TwistMass.l_bound χ h.pos hu' t).trans ?_
    have hu : 1/u = y := (div_eq_iff h.pos.ne').mpr (by rw [mul_comm,h.scale])
    rw [show 64/u^2 = 64*(1/u)^2 by ring,hu]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h.top 2) (by norm_num)
  change ‖F-Q/P‖ ≤ _
  rw [he,norm_div]
  have hd : 1/T ≤ ‖P‖ := (one_div_le_one_div_of_le (by linarith) h.top).trans (h.lower t ht u hx)
  refine (div_le_div₀ (by positivity : 0 ≤ 64*T^2*(1/T^6)+1/T^6)
    ((norm_add_le _ _).trans (add_le_add ?_ hb)) (by positivity) hd).trans ?_
  · rw [norm_mul,norm_sub_rev]
    exact mul_le_mul hf ha (norm_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right
    (add_le_add le_rfl (show 1/T^6 ≤ T^2*(1/T^6) from
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT))) (by positivity)).trans_eq ?_
  field_simp
  ring

end

#print axioms norm_plus
#print axioms l_cont
#print axioms y_big
#print axioms nonzero
#print axioms bound
#print axioms move_proxy
#print axioms compare
end GoldbachZfcReduction.TwistStrip

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistContour
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox TwistCoeffs TwistSharp TwistStrip TwistModel

variable {q m : ℕ} {χ : DirichletCharacter ℂ q} {y u T L r : ℝ} (h : Data χ m y u T L r)
include h

theorem comparison [NeZero q] :
    ‖V (signal χ y) u T - V (proxy χ m y) u T‖ ≤ 780/T^2 := by
  have hp : 0 < T := by linarith [high h.param]
  have hu := h.pos
  have hx : u ∈ Set.Icc (-r) u := ⟨by linarith [h.span],le_rfl⟩
  have hc : Continuous (fun t => pt u t) := by unfold pt; fun_prop
  have hd : Continuous (fun t => exp (pt u t*y) / (1+pt u t)) := by
    refine Continuous.div (by unfold pt; fun_prop) (by unfold pt; fun_prop) fun t => ?_
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_plus (by linarith : -(1/2) ≤ u) t))
  have hi : Continuous (fun t => signal χ y (pt u t)) := hd.mul (l_cont χ hu)
  have hj : ContinuousOn (fun t => proxy χ m y (pt u t)) (Set.uIcc (-T) T) := by
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)]
    exact hd.continuousOn.mul (ContinuousOn.div (((entire (logs χ) m).continuous.comp hc).continuousOn)
      (((entire (bare χ) m).continuous.comp hc).continuousOn)
      (fun _ ht => nonzero h hx (abs_le.mpr ht)))
  unfold V
  rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) hj.intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=6*(65/T^3)) ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
    intro t ht
    rw [signal,proxy,← mul_sub,norm_mul,norm_div,Complex.norm_eq_abs,Complex.abs_exp,
      show (pt u t*y).re = 1 by simpa [pt] using h.scale]
    exact mul_le_mul ((div_le_div₀ (by norm_num : (0:ℝ) ≤ 3)
      (by linarith [Real.exp_one_lt_d9]) (by norm_num)
      (norm_plus (by linarith : -(1/2) ≤ u) t)).trans (by norm_num))
      (TwistStrip.compare h (abs_le.mpr ⟨ht.1.le,ht.2⟩)) (norm_nonneg _) (by norm_num)
  rw [abs_of_pos (by linarith : 0 < T - -T)]
  exact le_of_eq (by field_simp; ring)

theorem size {x t : ℝ} (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    ‖proxy χ m y (pt x t)‖ ≤ Real.exp (x*y)/‖1+pt x t‖ * (3*y^2) := by
  rw [proxy,norm_mul,norm_div,Complex.norm_eq_abs,Complex.abs_exp,
    show (pt x t*y).re = x*y by simp [pt]]
  exact mul_le_mul_of_nonneg_left (TwistStrip.bound h hx ht) (by positivity)

theorem side {t : ℝ} (ht : |t| = T) : ‖H (proxy χ m y) (-r) u t‖ ≤ 18*y^2/T := by
  have hu := h.pos
  have hr := h.span
  have hp : 0 < T := by linarith [high h.param]
  have hy : 0 < y := by linarith [y_big h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => proxy χ m y (pt x t)) (a:=-r) (b:=u) (C:=3/T*(3*y^2)) ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith : -r ≤ u)]
    intro x hx
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 hy.le)
    rw [h.scale] at he
    have hw : T ≤ ‖1+pt x t‖ := by
      simpa [pt,ht] using abs_im_le_abs (1+pt x t)
    exact (size h ⟨hx.1.le,hx.2⟩ ht.le).trans (mul_le_mul_of_nonneg_right
      (div_le_div₀ (by norm_num) (by linarith [Real.exp_one_lt_d9]) hp hw) (by positivity))
  rw [abs_of_pos (by linarith : 0 < u - -r)]
  exact (mul_le_mul_of_nonneg_left (show u - -r ≤ 2 by linarith [h.short])
    (by positivity)).trans_eq (by ring)

theorem far : ‖V (proxy χ m y) (-r) T‖ ≤ 12*y^2/T := by
  have hp : 0 < T := by linarith [high h.param]
  have he : Real.exp (-r*y) ≤ 1/T^2 := by
    rw [neg_mul,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have hd := Real.exp_le_exp.mpr h.decay
    rw [two_mul,Real.exp_add,Real.exp_log hp] at hd
    rwa [sq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => proxy χ m y (pt (-r) t)) (a:=-T) (b:=T) (C:=(1/T^2)/(1/2)*(3*y^2)) ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
    intro t ht
    refine (size h (x:=-r) ⟨le_rfl,by linarith [h.pos,h.span]⟩
      (abs_le.mpr ⟨ht.1.le,ht.2⟩)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) he (by norm_num)
      (norm_plus (by linarith [h.short] : -(1/2) ≤ -r) t)) (by positivity)
  rw [abs_of_pos (by linarith : 0 < T - -T)]
  exact le_of_eq (by field_simp; ring)

theorem bound [NeZero q] : ‖V (signal χ y) u T‖ ≤ 828*y^2/T := by
  have hp : 1 ≤ T := by linarith [high h.param]
  have he := norm_sub_le_norm_sub_add_norm_sub (V (signal χ y) u T) (V (proxy χ m y) u T) 0
  rw [sub_zero,sub_zero] at he
  refine he.trans ((add_le_add (comparison h) le_rfl).trans ?_)
  rw [move_proxy h,edge]
  have hw := norm_add_le (V (proxy χ m y) (-r) T)
    (I*(H (proxy χ m y) (-r) u (-T)-H (proxy χ m y) (-r) u T))
  rw [norm_mul,norm_I,one_mul] at hw
  have hs := hw.trans (add_le_add (far h) ((norm_sub_le _ _).trans
    (add_le_add (side h (by rw [abs_neg, _root_.abs_of_nonneg (by linarith : 0 ≤ T)]))
      (side h (_root_.abs_of_nonneg (by linarith : 0 ≤ T))))))
  refine (add_le_add le_rfl hs).trans ?_
  refine (add_le_add (div_le_div₀ (by positivity : (0:ℝ) ≤ 780*y^2)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (y_big h)))
    (by linarith : 0 < T) (le_self_pow₀ hp (by decide))) le_rfl).trans_eq ?_
  ring

end

#print axioms comparison
#print axioms size
#print axioms side
#print axioms far
#print axioms bound
end GoldbachZfcReduction.TwistContour
