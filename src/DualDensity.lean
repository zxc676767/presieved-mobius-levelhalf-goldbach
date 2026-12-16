import DualMain

set_option autoImplicit false
namespace GoldbachZfcReduction.DualDensity
noncomputable section
open Filter Finset Real UniformTransfer DualCounting DualMain
open CollarPower PowerWindow Paper7Series Paper7PowerCut

def K := (2+48*CollarSift.K)*3 + 8

theorem pos : 0 < K := by unfold K CollarSift.K; positivity

theorem slope {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) : |coeff ε| ≤ 8*ε := by
  have h := pow_le_pow_left₀ h0 h1 2
  obtain ⟨h2,h3⟩ := abs_le.mp (cubic h0 h1)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right h h0]

theorem control :
    ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ η : ℝ, ε ≤ η → 1 ≤ η*log T → |error X ε| ≤ K*η*singular X*X := by
  filter_upwards [DualMean.eventual CollarPower.upper,DualMean.eventual window] with T hu hw
  intro X hx ε h0 h1 η he hη
  obtain ⟨ht,hx',_⟩ := inside hx
  have hh := DualLevel.logs (hw X ht ε h0 h1).1 ht hx'
  have hl : 0 < log X := by linarith [hh.1]
  have hv : 1/log X ≤ 2*η := by
    rw [div_le_iff₀ hl]
    linarith only [hη,mul_le_mul_of_nonneg_left
      (by linarith [hh.1,hh.2.2] : log T ≤ 2*log X) (h0.trans he)]
  obtain ⟨ha,hb⟩ := hu X ht ε h0 h1
  have hs := zero_le_one.trans (Paper7Series.positive X)
  have hk : 0 ≤ 2+48*CollarSift.K := by unfold CollarSift.K; positivity
  have hu' := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : ε + 1/log X ≤ 3*η) hk) hs) (Nat.cast_nonneg X))
  have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((slope h0 h1).trans (by linarith : 8*ε ≤ 8*η)) hs) (Nat.cast_nonneg (α:=ℝ) X)
  rw [error]
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  rw [abs_of_nonneg ha,abs_mul,abs_mul,abs_of_nonneg hs,Nat.abs_cast,K]
  linarith only [hu',hb']

def hits (T : ℕ) (ε η c s : ℝ) :=
    (block T).filter fun X => -(c*singular X*X) ≤ s * error X ε / η

theorem uniform {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ η : ℝ, 0 < η → ε ≤ η → D ≤ η*log T →
        ∀ s : ℝ, |s| = 1 → fraction c K*T ≤ (hits T ε η c s).card := by
  obtain ⟨C,hc',hC⟩ := DualMain.uniform
  refine ⟨1+32*C/c,by positivity,?_⟩
  filter_upwards [hC,control,absorb 1,eventually_ge_atTop 16] with T h hu hl ht
  intro ε h0 h1 η hη he hd s hs
  have hl' : 0 < log T := by linarith [hl.2.1]
  have hv : 1 ≤ η*log T := by linarith [show 0 < 32*C/c by positivity]
  refine density ht pos hc _ ?_ ?_
  · intro X hx
    apply (le_abs_self _).trans
    rw [abs_div,abs_mul,hs,one_mul,abs_of_pos hη,div_le_iff₀ hη]
    linarith only [hu X hx ε h0 h1 η he hv]
  · rw [← sum_div,← mul_sum]
    rw [neg_mul,neg_le]
    apply (neg_le_abs _).trans
    rw [abs_div,abs_mul,hs,one_mul,abs_of_pos hη,div_le_iff₀ hη]
    apply (h (half T) (by unfold half; omega) ε h0 h1).trans
    rw [div_le_iff₀ hl']
    have hh := (div_le_iff₀ hc).mp (by linarith : 32*C/c ≤ η*log T)
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (T:ℝ))]

end

#print axioms pos
#print axioms slope
#print axioms control
#print axioms uniform
end GoldbachZfcReduction.DualDensity
