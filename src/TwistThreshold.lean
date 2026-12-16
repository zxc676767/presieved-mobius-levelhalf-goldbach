import Paper7Quadratic
import TwistReal

set_option autoImplicit false
namespace GoldbachZfcReduction.TwistThreshold
noncomputable section
open Filter DirichletCharacter TwistScale TwistStrip TwistModel TwistBarrier BVCharacter UniformTransfer

def root (y : ℝ) := y^(1/44:ℝ)

theorem root_lim : Tendsto root atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/44)

theorem power {y : ℝ} (hy : 0 < y) : (root y)^44 = y := by
  have h := Real.rpow_mul hy.le (1/44) ((44:ℕ):ℝ)
  rw [Real.rpow_natCast] at h
  rw [root,← h]
  norm_num

variable {q m : ℕ} {y T B w b c : ℝ} {χ : DirichletCharacter ℂ q}

theorem data [NeZero q] (h : Box m w T B) (he : w^44 = y) (ht : y ≤ T)
    (hq : (q:ℝ) ≤ T) (hn : χ ≠ 1) (hv : 1/w ≤ ‖LFunction χ 1‖) :
    Data χ m y (1/y) T B (shift (w^2)) := by
  have hw := y_high h
  have hw0 : 1 ≤ w := by linarith
  have hB0 : 1 ≤ B := by linarith [h.param.big]
  have hB : B ≤ w^2 := ((le_self_pow₀ hB0 (by decide)).trans h.large).trans
    (le_self_pow₀ hw0 (by decide))
  have hl : 1024 ≤ w^2 := hw.trans (le_self_pow₀ hw0 (by decide))
  have hl' : 1 ≤ w^2 := by linarith
  have hp : 0 < w := by linarith
  have hy : 0 < y := by rw [← he]; positivity
  have hw' : w ≤ y := (le_self_pow₀ hw0 (by decide)).trans_eq he
  have hy' : (w^2)^22 = y := by rw [← pow_mul]; exact he
  have hg : TwistAway.Wide m T B (w^2) := ⟨h.param,hB,hl,hy'.le.trans ht⟩
  obtain ⟨hd,hs,hr,_⟩ := TwistAway.safety hg
  have hu : 1/y ≤ shift (w^2) := one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hl' (by decide : 13 ≤ 22)).trans_eq hy')
  have ht' : 2*Real.log T ≤ shift (w^2)*y := by
    apply ((log_top h).trans hB).trans
    rw [shift,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,← pow_succ']
    exact (pow_le_pow_right₀ hl' (by decide : 14 ≤ 22)).trans_eq hy'
  have hs' := mul_le_mul_of_nonneg_left hB hd.le
  refine ⟨h.param,h.large.trans hw',ht,one_div_mul_cancel hy.ne',by positivity,hu,by linarith,
    by linarith,ht',hq,hn,?_⟩
  intro t ht0 x hx
  rcases le_total |t| (1/w^2) with ht1|ht1
  · have hu' : shift (w^2) ≤ 1/w^2 := one_div_le_one_div_of_le
      (by positivity) (le_self_pow₀ hl' (by decide))
    have hx' : |x| ≤ 1/w^2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hw2 : 2*w ≤ y := by
      refine le_trans (b:=w^2) (by nlinarith) ?_
      exact (pow_le_pow_right₀ hw0 (by decide : 2 ≤ 44)).trans_eq he
    exact (one_div_le_one_div_of_le (by positivity) hw2).trans
      (TwistAxis.near h.param hq hn h.large h.top hv ht1 hx')
  have hw2 : 32*(w^2)^10 ≤ y := by
    refine le_trans (b:=(w^2)^11) ?_ ((pow_le_pow_right₀ hl' (by decide : 11 ≤ 22)).trans_eq hy')
    rw [pow_succ' (w^2) 10]
    exact mul_le_mul_of_nonneg_right (by linarith : 32 ≤ w^2) (by positivity)
  exact (one_div_le_one_div_of_le (by positivity) hw2).trans
    (TwistAway.clear hg hn hq (by positivity) hu ht0 ht1 hx)

theorem wide_scales {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∃ m T L, Box m (root (Real.log N)) T L ∧ Real.log N ≤ T ∧ (Real.log N)^c ≤ T ∧
      (Real.log N)^3*((Real.log N)^b)^2 ≤ T ∧ Real.log N*(Real.log N)^b ≤ N ∧ 1 ≤ N := by
  let k := 3+(b+b)+c
  have hk : 1 ≤ k := by unfold k; linarith
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 2),
    SquareScales.margin (1+b) 1 (by norm_num),hl.eventually (root_lim.eventually (setup (show 1 ≤ 44*k by linarith)))] with N hn hy hw h
  let y := Real.log N
  change 2 ≤ y at hy
  have hp : 0 < y := by linarith
  change ∃ m L, Box m (root y) ((root y)^(44*k)) L at h
  have he : (root y)^(44*k) = y^k := by
    rw [Real.rpow_mul (by unfold root; positivity : 0 ≤ root y),show (44:ℝ) = ((44:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,power hp]
  rw [he] at h
  obtain ⟨m,L,hm⟩ := h
  have ht : y ≤ y^k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y) hk
  refine ⟨m,y^k,L,hm,ht,Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y)
    (by unfold k; linarith),?_,?_,hn⟩
  · have he := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y)
      (show 3+(b+b) ≤ k by unfold k; linarith)
    rw [Real.rpow_add hp,Real.rpow_add hp,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← sq] at he
    exact he
  rw [SquareScales.root,Real.rpow_one,Real.rpow_add hp,Real.rpow_one] at hw
  exact hw.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])


/-- Uniform except when the character has a small L-value at 1. -/
theorem ordinary (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ (Real.log N)^c →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → 1/root (Real.log N) ≤ ‖LFunction χ 1‖ →
      ‖twist χ N‖ ≤ 2988 * scale N b := by
  filter_upwards [wide_scales hb hc] with N hh
  obtain ⟨m,T,B,h,ht,hq,hs,hN,hn⟩ := hh
  intro q _ hq' χ hχ hv
  have hp : 0 < Real.log N := by
    by_contra! hu
    have hz := le_antisymm hu (Real.log_natCast_nonneg N)
    have hw := y_high h
    rw [hz,root,Real.zero_rpow (by norm_num : (1/44:ℝ) ≠ 0)] at hw
    norm_num at hw
  exact TwistDecay.recover hb hn (data h (power hp) ht (hq'.trans hq) hχ hv) hs hN

def Exceptional (b c : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ [NeZero q], 2 ≤ q → _root_.Odd q →
    Squarefree q → (q:ℝ) ≤ (Real.log N)^c →
    ∀ χ : DirichletCharacter ℂ q, IsPrimitive χ → χ^2 = 1 →
      ‖LFunction χ 1‖ < 1/root (Real.log N) → ‖twist χ N‖ ≤ K*scale N b

theorem exceptional_iff (hb : 0 < b) (hc : 0 < c) :
    OddReverse.Control b c ↔ Exceptional b c := by
  rw [TwistDecay.reduction hb hc]
  constructor
  · rintro ⟨K,hk,h⟩
    refine ⟨K,hk,?_⟩
    filter_upwards [h] with N he
    intro q _ hq ho hf ht χ hp hs _
    exact he q hq ho hf ht χ hp hs
  rintro ⟨K,hk,h⟩
  refine ⟨max K 2988,le_trans hk (le_max_left _ _),?_⟩
  filter_upwards [h,ordinary hb hc] with N hn he
  intro q hq ho hf ht χ hp hs
  letI : NeZero q := ⟨by omega⟩
  have h0 : 0 ≤ scale N b := by unfold scale; have := Real.log_natCast_nonneg N; positivity
  rcases lt_or_ge ‖LFunction χ 1‖ (1/root (Real.log N)) with hv|hv
  · exact (hn q hq ho hf ht χ hp hs hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  have hu : χ ≠ 1 := by
    rintro rfl
    have hh := (isPrimitive_def _).mp hp
    rw [conductor_one (by omega : q ≠ 0)] at hh
    omega
  exact (he q ht χ hu hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)

theorem both : Paper7OddSW.Both ↔ ∀ b c : ℝ, 0 < b → 0 < c → Exceptional b c := by
  rw [Paper7OddSW.both_iff]
  exact ⟨fun h b c hb hc => (exceptional_iff hb hc).mp (h b c hb hc),
    fun h b c hb hc => (exceptional_iff hb hc).mpr (h b c hb hc)⟩

end

#print axioms root_lim
#print axioms power
#print axioms data
#print axioms wide_scales
#print axioms ordinary
#print axioms exceptional_iff
#print axioms both
end GoldbachZfcReduction.TwistThreshold
