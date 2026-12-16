import ShiftExcept
import DualTriples
import Paper7StarMean

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Almost
noncomputable section
open scoped Classical
open Filter Finset Real UniformTransfer DualCounting ShiftSquare ShiftOff ShiftExcept
open CollarPower PowerWindow Paper7Series Paper7PowerCut

def accurate (X : ℕ) :=
  ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
    |DualMain.error X ε| ≤ 234*singular X*X/log X ∧
    (coeff ε - 236/log X)*singular X*X/(log X)^2 ≤ DualTriples.count X (cut X ε)

theorem rows :
    ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T, X ∉ outliers T 1 → accurate X := by
  filter_upwards [DualMean.eventual RoughLength.approximation,DualMean.eventual window,
    DualMean.eventual (CollarPower.approximation 1)] with T h hw hu
  intro X hx ho ε h0 h1
  obtain ⟨ht,hx',_⟩ := inside hx
  have hh := DualLevel.logs (hw X ht ε h0 h1).1 ht hx'
  have hl : 0 < log X := by linarith [hh.1]
  have hl' := hl.trans_le hh.2.1
  have hs := Paper7Series.positive X
  have hs' := zero_le_one.trans hs
  have hv : |DualMean.residual X ε| ≤ scale T 1 :=
    le_of_not_gt fun hg => ho (mem_filter.mpr ⟨hx,ε,h0,h1,hg⟩)
  have hb : scale T 1 ≤ 2*singular X*X/log X := by
    rw [scale,rpow_one,div_le_div_iff₀ hl' hl]
    have he : (T:ℝ) ≤ 2*X := by exact_mod_cast ht
    have he' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) hs)
      (Nat.cast_nonneg (α:=ℝ) X)
    exact mul_le_mul (he.trans he') hh.2.1 hl.le (by positivity)
  have hm : |DualMain.error X ε| ≤ 234*singular X*X/log X := by
    rw [show DualMain.error X ε = DualMean.residual X ε +
      (RoughLength.length X (cut X ε)-coeff ε*X)*singular X by
        unfold DualMain.error DualMean.residual; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hs']
    apply (add_le_add (hv.trans hb) (mul_le_mul_of_nonneg_right (h X ht ε h0 h1) hs')).trans
    exact le_of_eq (by ring)
  refine ⟨hm,?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (DualTriples.cost X ε)
  have ha := (hu X ht ε h0 h1).2
  have hL := (abs_le.mp hm).1
  rw [scale,rpow_one] at ha
  have hS := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity :
    0 ≤ (X:ℝ)) hs) (inv_nonneg.mpr hl.le)
  unfold DualMain.error at hL
  simp only [div_eq_mul_inv] at hL ha ⊢
  linarith only [hL,ha,hS]

theorem power {a : ℝ} (h : whole (1+a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∃ E : Finset ℕ, E ⊆ block T ∧
      (E.card:ℝ) ≤ C*T/(log T)^(2*a) ∧ ∀ X ∈ block T, X ∉ E → accurate X := by
  obtain ⟨C,hc,hC⟩ := saving h
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,rows] with T h hr
  exact ⟨outliers T 1,filter_subset _ _,h,hr⟩

theorem davenport (hd : Paper7Joint.Davenport) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∃ E : Finset ℕ, E ⊆ block T ∧
      (E.card:ℝ) ≤ C*T/(log T)^A ∧ ∀ X ∈ block T, X ∉ E → accurate X := by
  have hh := power (a:=A/2) (ShiftSquare.maximal hd (by positivity))
  rwa [show 2*(A/2) = A by ring] at hh

theorem star {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, accurate X →
      |Paper7StarMean.gap X b| ≤ (234+64*(4*b+30)^2)*singular X*X/log X := by
  let β := 4*b+30
  have hp : 0 < β := by unfold β; positivity
  filter_upwards [StarWindow.identity hb,StarScale.bound hp,absorb 1] with X h hu ht
  intro ha
  let ε := StarWindow.near X β
  have hh := hu 0 (by norm_num) (by norm_num)
  rw [show StarWindow.edge X β 0 = ε by simp [ε,StarWindow.edge,StarWindow.near]] at hh
  obtain ⟨he,h1,h2⟩ := hh
  have hl : 0 < log X := by linarith [ht.2.1]
  have hs := zero_le_one.trans (Paper7Series.positive X)
  have hv : |coeff ε - 4*ε| ≤ 64*β^2/log X := by
    apply (cubic he.le h1).trans
    rw [le_div_iff₀ hl]
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε^2*log X)]
  have hy : Paper7Collar.contribution X b = value X ε := by
    rw [Paper7Collar.contribution,h]; rfl
  have hz : Paper7Collar.majorant X b = ε*singular X*X := rfl
  rw [show Paper7StarMean.gap X b = DualMain.error X ε +
      (coeff ε-4*ε)*singular X*X by rw [Paper7StarMean.gap,hy,hz,DualMain.error]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hs,Nat.abs_cast]
  apply (add_le_add (ha ε he.le h1).1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv hs) (Nat.cast_nonneg X))).trans
  exact le_of_eq (by unfold β; ring)

theorem simultaneous (hd : Paper7Joint.Davenport) {A b : ℝ} (ha : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∃ E : Finset ℕ, E ⊆ block T ∧
      (E.card:ℝ) ≤ C*T/(log T)^A ∧ ∀ X ∈ block T, X ∉ E → accurate X ∧
      |Paper7StarMean.gap X b| ≤ (234+64*(4*b+30)^2)*singular X*X/log X := by
  obtain ⟨C,hc,hC⟩ := davenport hd ha
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,DualMean.eventual (star hb)] with T h h'
  obtain ⟨E,he,h1,h2⟩ := h
  exact ⟨E,he,h1,fun X hx ho => ⟨h2 X hx ho,h' X (inside hx).1 (h2 X hx ho)⟩⟩

end

#print axioms rows
#print axioms power
#print axioms davenport
#print axioms star
#print axioms simultaneous
end GoldbachZfcReduction.Paper7Almost
