import ShiftSquare

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftOff
noncomputable section
open Filter Finset Real UniformTransfer DualCounting ShiftSquare ShiftStrip DualPairs
open QuarterRange SquareScales

def radius (T : ℕ) (A : ℝ) := ⌊scale T (2*A+7)⌋₊

def whole (A : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ, valid T ε →
    normSq T (target ε) ≤ C*unitCost T A

def distant (A : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ, valid T ε →
    far T (radius T A) ε ≤ C*unitCost T A

theorem trim (A : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ,
    |energy T ε - far T (radius T A) ε| ≤ 128*unitCost T A := by
  filter_upwards [ShiftStrip.uniform,absorb A,margin (2*A+7) 1 (by norm_num)] with T h ht hm
  intro ε
  have hl : 0 < log T := by linarith [ht.2.1]
  have hu : 1 ≤ scale T (2*A+7) := by
    rw [scale,le_div_iff₀ (by positivity),one_mul]
    rw [root,rpow_one] at hm
    linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hh : (radius T A:ℝ)+1 ≤ 2*scale T (2*A+7) :=
    by linarith only [hu,Nat.floor_le (show 0 ≤ scale T (2*A+7) by linarith),
      show (radius T A:ℝ) = (⌊scale T (2*A+7)⌋₊:ℝ) by rfl]
  apply (h _ ε).trans
  apply le_trans (b:=64*(2*scale T (2*A+7))*T^2*(log T)^7)
  · gcongr
  rw [cost,scale,rpow_add hl,show (log T)^(7:ℝ) = (log T)^7 by norm_cast]
  exact le_of_eq (by field_simp; ring)

theorem comparison {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℕ → ℝ, valid T ε →
    normSq T (target ε) ≤ 2*far T (radius T A) ε + C*unitCost T A ∧
    far T (radius T A) ε ≤ 2*normSq T (target ε) + C*unitCost T A := by
  obtain ⟨C,_,hC⟩ := DualMean.move ha
  refine ⟨256+2*C^2,by positivity,?_⟩
  filter_upwards [hC,trim A] with T h ht
  intro ε he
  let f := fun X => ∑ z ∈ domain T, DualBand.kernel T (ε X) z X
  have hh (X : ℕ) (hx : X ∈ block T) : |target ε X - f X| ≤ C * scale T A := by
    obtain ⟨h1,h2,h3⟩ := inside hx
    have hv := h X h2 h1 _ (he X hx).1 (he X hx).2
    rw [DualMean.evenPart,if_pos h3] at hv
    exact hv
  have hh' (X : ℕ) (hx : X ∈ block T) : |f X - target ε X| ≤ C * scale T A :=
    (abs_sub_comm _ _).le.trans (hh X hx)
  have hu : |normSq T f - far T (radius T A) ε| ≤ 128*unitCost T A := ht ε
  have hp : 0 ≤ unitCost T A := by unfold unitCost; positivity
  constructor
  · linarith only [transfer hh,(abs_le.mp hu).2]
  · linarith only [transfer hh',(abs_le.mp hu).1,hp]

theorem equivalent {A : ℝ} (ha : 0 < A) : whole A ↔ distant A := by
  obtain ⟨C,hc,hC⟩ := comparison ha
  constructor
  · rintro ⟨K,hk,hK⟩
    refine ⟨2*K+C,by positivity,?_⟩
    filter_upwards [hC,hK] with T h h'
    intro ε he
    linarith only [(h ε he).2,h' ε he]
  rintro ⟨K,hk,hK⟩
  refine ⟨2*K+C,by positivity,?_⟩
  filter_upwards [hC,hK] with T h h'
  intro ε he
  linarith only [(h ε he).1,h' ε he]

end

#print axioms trim
#print axioms comparison
#print axioms equivalent
end GoldbachZfcReduction.ShiftOff
