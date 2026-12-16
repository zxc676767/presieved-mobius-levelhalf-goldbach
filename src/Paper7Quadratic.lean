import TwistRectangle
import TwistBarrier
import Paper7OddSW

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistScale
noncomputable section
open Filter DirichletCharacter TwistCoeffs TwistTail TwistModel TwistBarrier PerronBox ZetaHeights

variable {q m : ℕ} {y T L : ℝ}

structure Box (m : ℕ) (y T L : ℝ) : Prop where
  param : Range m T L
  large : L^22 ≤ y
  top : y ≤ T

theorem setup {k : ℝ} (hk : 1 ≤ k) :
    ∀ᶠ y : ℝ in atTop, ∃ m L, Box m y (y^k) L := by
  have hp : 0 < k*5 := by linarith
  filter_upwards [PerronScales.logs hp,
    eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1024)]
    with y hs hy hb
  let T := y^k
  let m := cut ((y^(k*5))^2)
  let L := width ((y^(k*5))^2)
  have ht' : y ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy hk
  have hm : T^10 ≤ (m:ℝ) := by
    unfold m cut
    refine le_trans ?_ (Nat.le_ceil _)
    rw [Real.rpow_mul (by linarith : 0 ≤ y),show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (hy.trans ht') (by decide : 10 ≤ 5*(2*2))
  have hw : y ≤ (m:ℝ) := ht'.trans ((le_self_pow₀ (hy.trans ht') (by decide)).trans hm)
  have hl : 1024 ≤ L := by
    change 1024 ≤ 1+Real.log m
    linarith [Real.log_le_log (by linarith : 0 < y) hw]
  exact ⟨m,L,⟨hl,hs.trans ht',hm,rfl⟩,hs,ht'⟩

theorem balance {R X : ℝ} (hy : 2 ≤ y) (hr : 1 ≤ R)
    (ht : y^3*R^2 ≤ T) (hn : y*R ≤ X) :
    828*y^2/T + ((180*(1/(y*R))+60/X)*y+30/(T*(1/(y*R)))*(64/(1/y)^2)) ≤ 2988/R := by
  have hp : 0 < y := by linarith
  have hq : 0 < R := by linarith
  have h1 : y^2*R ≤ T := by
    refine le_trans ?_ ht
    rw [show y^3*R^2 = (y^2*R)*(y*R) by ring]
    exact le_mul_of_one_le_right (by positivity) (hr.trans (le_mul_of_one_le_left (by linarith : 0 ≤ R) (by linarith)))
  have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 828*y^2) (by positivity) h1
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 60) (by positivity) hn
  have h4 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 30)
    (by positivity) (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1/(y*R)))
  exact (add_le_add h2 (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h3) hp.le)
    (mul_le_mul_of_nonneg_right h4 (by positivity)))).trans_eq (by field_simp; ring)

theorem scales {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∃ m T L, Box m (Real.log N) T L ∧ (Real.log N)^c ≤ T ∧
      (Real.log N)^3*((Real.log N)^b)^2 ≤ T ∧ Real.log N*(Real.log N)^b ≤ N ∧ 1 ≤ N := by
  let k := 3+(b+b)+c
  have hk : 1 ≤ k := by unfold k; linarith
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 2),
    SquareScales.margin (1+b) 1 (by norm_num),hl.eventually (setup hk)] with N hn hy hw h
  let y := Real.log N
  change 2 ≤ y at hy
  change ∃ m L, Box m y (y^k) L at h
  obtain ⟨m,L,hm⟩ := h
  have hp : 0 < y := by linarith
  refine ⟨m,y^k,L,hm,Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y)
    (by unfold k; linarith),?_,?_,hn⟩
  · have he := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y)
      (show 3+(b+b) ≤ k by unfold k; linarith)
    rw [Real.rpow_add hp,Real.rpow_add hp,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← sq] at he
    exact he
  rw [SquareScales.root,Real.rpow_one,Real.rpow_add hp,Real.rpow_one] at hw
  exact hw.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])

variable (h : Box m y T L)
include h

theorem y_high : 1024 ≤ y :=
  h.param.big.trans ((le_self_pow₀ (by linarith [h.param.big] : 1 ≤ L) (by decide)).trans h.large)

theorem log_top : 2*Real.log T ≤ L := by
  have hh : T^2 ≤ (m:ℝ) :=
    (pow_le_pow_right₀ (by linarith [high h.param] : 1 ≤ T) (by decide : 2 ≤ 10)).trans h.param.length
  have hp : 0 < T := by linarith [high h.param]
  have hv := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Nat.cast_ofNat] at hv
  linarith [h.param.width]

theorem room : 1/y ≤ shift L ∧ 2*Real.log T ≤ shift L*y ∧ 1/y ≤ 1/(32*L^10) := by
  have hl : 1 ≤ L := by linarith [h.param.big]
  have hp : 0 < L := by linarith
  unfold shift
  refine ⟨one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hl (by decide : 13 ≤ 22)).trans h.large),?_,
    one_div_le_one_div_of_le (by positivity) ?_⟩
  · apply (log_top h).trans
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,← pow_succ']
    exact (pow_le_pow_right₀ hl (by decide : 14 ≤ 22)).trans h.large
  refine le_trans (b:=L^11) ?_ ((pow_le_pow_right₀ hl (by decide : 11 ≤ 22)).trans h.large)
  rw [pow_succ' L 10]
  exact mul_le_mul_of_nonneg_right (by linarith [h.param.big] : 32 ≤ L) (pow_nonneg hp.le 10)

end

#print axioms setup
#print axioms balance
#print axioms scales
#print axioms y_high
#print axioms log_top
#print axioms room
end GoldbachZfcReduction.TwistScale

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistDecay
noncomputable section
open Filter DirichletCharacter TwistScale TwistBarrier TwistStrip BVCharacter UniformTransfer

variable {q m N : ℕ} {y T L b c r : ℝ} {χ : DirichletCharacter ℂ q}

theorem data [NeZero q] (h : Box m y T L) (hq : (q:ℝ) ≤ T) (hc : χ^2 ≠ 1) :
    Data χ m y (1/y) T L (shift L) := by
  have hy : 0 < y := by linarith [y_high h]
  obtain ⟨hu,hd,hl⟩ := room h
  obtain ⟨hp,hw,hs,_⟩ := safety h.param
  refine ⟨h.param,h.large,h.top,one_div_mul_cancel hy.ne',by positivity,hu,by linarith,
    ?_,hd,hq,fun he => hc (by rw [he,one_pow]),?_⟩
  · linarith [show 0 ≤ shift L * L by have := h.param.big; positivity]
  intro t ht x hx
  exact hl.trans (TwistBarrier.clear h.param hc hq (by positivity) hu ht hx)

theorem recover [NeZero q] (hb : 0 < b) (hn : 1 ≤ N)
    (h : Data χ m (Real.log N) (1/Real.log N) T L r)
    (ht : (Real.log N)^3*((Real.log N)^b)^2 ≤ T)
    (hN : Real.log N*(Real.log N)^b ≤ N) :
    ‖twist χ N‖ ≤ 2988 * scale N b := by
  let y := Real.log N
  let R := y^b
  have hy : 2 ≤ y := by
    have he : Box m y T L := ⟨h.param,h.big,h.top⟩
    linarith [y_high he]
  have hp : 0 < y := by linarith
  have hr : 1 ≤ R := Real.one_le_rpow (by linarith) hb.le
  have h2 : 2 ≤ y*R := hy.trans (le_mul_of_one_le_right hp.le hr)
  have hu : 1/y ≤ 1 := div_le_self zero_le_one (by linarith)
  have h1 := TwistSharp.sharp (T:=T) χ hn (by positivity : 0 < 1/y) hu
    (by linarith [TwistModel.high h.param]) (one_div_mul_cancel hp.ne')
    (by positivity : 0 < 1/(y*R)) (one_div_le_one_div_of_le (by norm_num) h2)
  have h3 := h1.trans ((add_le_add (TwistContour.bound h) le_rfl).trans
    (balance hy hr ht hN))
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < N)] at h3
  exact h3.trans_eq (by unfold scale; ring)

/-- Uniform in every modulus in the indicated range. Primitivity is unnecessary. -/
theorem nonreal (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^c →
      ∀ χ : DirichletCharacter ℂ q, χ^2 ≠ 1 → ‖twist χ N‖ ≤ 2988*scale N b := by
  filter_upwards [scales hb hc] with N he
  obtain ⟨m,T,L,h,hq,ht,hN,hn⟩ := he
  intro q hq0 hq' χ hχ
  letI : NeZero q := ⟨hq0.ne'⟩
  exact recover hb hn (data h (hq'.trans hq) hχ) ht hN

def Quadratic (b c : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 2 ≤ q → _root_.Odd q →
    Squarefree q → (q:ℝ) ≤ (Real.log N)^c →
    ∀ χ : DirichletCharacter ℂ q, IsPrimitive χ → χ^2 = 1 → ‖twist χ N‖ ≤ B*scale N b

theorem reduction (hb : 0 < b) (hc : 0 < c) : OddReverse.Control b c ↔ Quadratic b c := by
  constructor
  · rintro ⟨B,hb',h⟩
    refine ⟨B,hb',?_⟩
    filter_upwards [h] with N hn
    exact fun q hq ho hf hu χ hp _ => hn q hq ho hf hu χ hp
  rintro ⟨B,hb',h⟩
  refine ⟨max B 2988,le_trans hb' (le_max_left _ _),?_⟩
  filter_upwards [h,nonreal hb hc] with N hn hr
  intro q hq ho hf hu χ hp
  have hs : 0 ≤ scale N b := by unfold scale; have := Real.log_natCast_nonneg N; positivity
  by_cases he : χ^2 = 1
  · exact (hn q hq ho hf hu χ hp he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  exact (hr q (by omega) hu χ he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)

theorem paper7 : Paper7OddSW.Both ↔ ∀ b c : ℝ, 0 < b → 0 < c → Quadratic b c := by
  rw [Paper7OddSW.both_iff]
  exact ⟨fun h b c hb hc => (reduction hb hc).mp (h b c hb hc),
    fun h b c hb hc => (reduction hb hc).mpr (h b c hb hc)⟩

end

#print axioms data
#print axioms recover
#print axioms nonreal
#print axioms reduction
#print axioms paper7
end GoldbachZfcReduction.TwistDecay
