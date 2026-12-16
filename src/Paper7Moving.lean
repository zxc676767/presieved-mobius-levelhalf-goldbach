import MovingScale

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Moving
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias MovingMoment WeightedPan MovingCompare

open MovingScale (index power K)
def roof (X : ℕ) (A : ℝ) := Real.sqrt X/(Real.log X)^index A
def commonValue (X : ℕ) (A : ℝ) := model X (MovingScale.level X A) X

theorem contains {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, cap X A ≤ roof X A := by
  filter_upwards [SquareWindow.inclusion ha (le_refl (16:ℝ)),absorb A] with X hi hh
  apply hi.2.2.2.trans
  unfold SquareWindow.top roof
  have hl := hh.2.1
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by
    exact Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hl (by unfold index; linarith))

theorem window {A : ℝ} (ha : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, root X (1/4) ≤ y → y ≤ roof X A →
      |discrepancy X (dual X ⌊y⌋₊) ⌊y⌋₊| ≤ B * scale X A ∧
      |S1 X ⌊y⌋₊ - commonValue X A| ≤ B * scale X A := by
  have hi : 0 < index A := by unfold index; linarith
  have hp : 0 < power A-3 := by unfold power index; linarith
  obtain ⟨C,hc,hC⟩ := OrdinaryUniform.uniform PerronDecay.ordinary_decay hp
  have hk : 0 ≤ K := by unfold MovingScale.K; have := VaughanMoment.positive; positivity
  have hu := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4:ℝ))
  refine ⟨2*K+1+2*C+4,by positivity,?_⟩
  filter_upwards [hC,absorb A,hu,QuarterRange.range (by linarith : 0 < A+1+4*index A),
    ConductorTail.uniform (by linarith : 0 < A+1)] with X hM hX h4 hQ hT
  obtain ⟨h9,hl,hm⟩ := hX
  obtain ⟨hr,hr'⟩ := MovingScale.levels ha hl
  have h0 : 0 < Real.log X := by linarith
  have h5 : 4 ≤ root X (1/4) := h4
  obtain ⟨_,_,_,h1,h2,h3⟩ := hQ
  have hv := (h3 _ le_rfl (h1.trans h2)).2.2
  let R := MovingScale.level X A
  let η := C/(Real.log X)^(power A)
  have hη : 0 ≤ η := by unfold η; positivity
  have hplain : Plain X η := by
    unfold Plain η
    rw [sub_add_cancel] at hM
    exact hM
  have hz := MovingScale.size hl hc hr'
  have hs : 0 ≤ scale X A := by unfold scale; positivity
  intro y hy hy'
  let Y := ⌊y⌋₊
  have hY : 4 ≤ Y := Nat.le_floor (by simpa using h5.trans hy)
  have hyu : (Y:ℝ) ≤ roof X A := (Nat.floor_le (by linarith)).trans hy'
  have hys : Y ≤ Nat.sqrt X := by
    have h := hyu.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl hi.le))
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
    exact Nat.le_sqrt'.mpr (by exact_mod_cast h)
  have hb := MovingScale.room hl hr' (hv.trans (mul_le_mul_of_nonneg_left
    (show (↑⌊root X (1/4)⌋₊:ℝ) ≤ Y by exact_mod_cast Nat.floor_mono hy) (by norm_num)))
  have ht := MovingScale.inside ha hl hr hY hb
  have hcost := MovingScale.errors hl hys hm (hT Y hyu)
  have hyx := hys.trans (Nat.sqrt_le_self X)
  have he := CompositeExcess.dual_pos h9 hys
  constructor
  · have hw := (edge_estimate h9 hl hr (by omega : 1 ≤ Y) hys).trans hcost
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hw
    rw [abs_neg] at hh
    have hrow := (MovingRows.total hr he ht hyx hplain hη).trans
      (add_le_add hz (MovingScale.border hl hb))
    change |discrepancy X (dual X Y) Y| ≤ _
    linarith only [hh,hrow]
  · apply (abs_sub_le _ (model X R Y) _).trans
    apply (add_le_add ((full_estimate h9 hl hr hyx).trans hcost)
      ((common hr ht hyx hplain hη).trans hz)).trans
    linarith only [hs]

theorem original {A : ℝ} (ha : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ,
      (X:ℝ)^(1/4:ℝ) ≤ y → y ≤ max 2 (Real.sqrt X/(Real.log X)^(4*A+30)) →
      |∑ e ∈ Icc 1 ((X-2)/(⌊y⌋₊+1)), (S2 X e (X-2) - S2 X e (X-e*(⌊y⌋₊+1)))| ≤
        B*((X:ℝ)/(Real.log X)^A) := by
  obtain ⟨B,hb,h⟩ := window ha
  refine ⟨B,hb,?_⟩
  filter_upwards [h,contains ha] with X hX ht
  exact fun _ y hy hu => (hX y hy (le_trans hu ht)).1

end

#print axioms contains
#print axioms window
#print axioms original
end GoldbachZfcReduction.Paper7Moving
