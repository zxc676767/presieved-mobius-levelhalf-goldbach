import StarScale
import StarOrder

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7StarMean
noncomputable section
open Filter Finset Real UniformTransfer SquareScales DualCounting StarWindow
open CollarPower (value)
open Paper7Series (singular)
open Paper7PowerCut (coeff)
open Paper7Collar (contribution majorant)

def gap (X : ℕ) (A : ℝ) := contribution X A - 4*majorant X A
def shifted (X : ℕ) (A ε : ℝ) := value X ε - 4*majorant X A

theorem endpoints {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ r : ℝ, -1 ≤ r → r ≤ 1 →
      |∑ X ∈ block T, shifted X A (edge T (4*A+30) r)| ≤ C*T^2/log T := by
  let b := 4*A+30
  have hb : 0 < b := by unfold b; positivity
  have hj := DualSquare.pos
  have hk : 0 < StarScale.cost b := by unfold StarScale.cost; positivity
  obtain ⟨C,hc,hC⟩ := DualMain.uniform
  refine ⟨C+StarScale.cost b*DualSquare.J,by positivity,?_⟩
  filter_upwards [hC,StarScale.bound hb,StarScale.close hb,absorb 1] with T h hu hv ht
  intro r h0 h1
  have hl : 0 < log T := by linarith [ht.2.1]
  let ε := edge T b r
  obtain ⟨he,he',_⟩ := hu r h0 h1
  have hm : |∑ X ∈ block T, DualMain.error X ε| ≤ C*T^2/log T :=
    h (half T) (by unfold half; omega) ε he.le he'
  have hh : |∑ X ∈ block T, (shifted X A ε - DualMain.error X ε)| ≤
      StarScale.cost b / log T * (DualSquare.J*T) * T := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (DualSquare.first (subset (half T) T)) (by positivity : 0 ≤ StarScale.cost b/log T))
      (Nat.cast_nonneg _))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun X hx => ?_
    have hs := zero_le_one.trans (Paper7Series.positive X)
    rw [show shifted X A ε - DualMain.error X ε =
        (coeff ε - 4*near X b)*singular X*X by
        unfold shifted DualMain.error majorant near b; ring,
      abs_mul,abs_mul,Nat.abs_cast,abs_of_nonneg hs]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hv r h0 h1 X hx) hs)
      (Nat.cast_le.mpr (inside hx).2.1) (Nat.cast_nonneg _) (by positivity)
  change |∑ X ∈ block T, shifted X A ε| ≤ _
  rw [sum_sub_distrib] at hh
  obtain ⟨h2,h3⟩ := abs_le.mp hh
  obtain ⟨h4,h5⟩ := abs_le.mp hm
  rw [abs_le]
  simp only [div_eq_mul_inv] at h2 h3 h4 h5 ⊢
  constructor <;> linarith only [h2,h3,h4,h5]

theorem average {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      |∑ X ∈ block T, gap X A| ≤ C*T^2/log T := by
  obtain ⟨C,hc,hC⟩ := endpoints ha
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,DualMean.eventual (StarWindow.identity ha),
    comparison (show 0 < 4*A+30 by positivity)] with T h he hv
  have hh : ∀ X ∈ block T,
      shifted X A (edge T (4*A+30) (-1)) ≤ gap X A ∧
      gap X A ≤ shifted X A (edge T (4*A+30) 1) := by
    intro X hx
    have hx' : 1 ≤ X := (mem_Icc.mp (subset _ _ hx)).1
    have hu := StarOrder.monotone hx'
    have hm : contribution X A = value X (near X (4*A+30)) := by
      rw [contribution,he X (inside hx).1]; rfl
    rw [gap,hm,shifted,shifted]
    exact ⟨sub_le_sub_right (hu (hv X hx).1) _,sub_le_sub_right (hu (hv X hx).2) _⟩
  rw [abs_le]
  exact ⟨(abs_le.mp (h (-1) le_rfl (by norm_num))).1.trans (sum_le_sum fun X hx => (hh X hx).1),
    (sum_le_sum fun X hx => (hh X hx).2).trans (abs_le.mp (h 1 (by norm_num) le_rfl)).2⟩

end

#print axioms endpoints
#print axioms average
end GoldbachZfcReduction.Paper7StarMean
