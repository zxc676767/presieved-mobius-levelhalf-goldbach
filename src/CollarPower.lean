import CollarSift

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarPower
noncomputable section
open Filter Finset Real Paper7PrimeRows Paper7Balanced WeightedPan SquareScales Paper7Series UniformTransfer

def cut (X : ℕ) (ε : ℝ) := ⌊root X (1/2-ε)⌋₊
def total (X : ℕ) (ε : ℝ) := ∑ p ∈ active X (cut X ε), weighted X (cut X ε) p
def value (X : ℕ) (ε : ℝ) := balanced X (cut X ε)

theorem geometry :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ⌊root X (1/3)⌋₊ ≤ cut X ε ∧ (dual X (cut X ε):ℝ) ≤ root X (2/3) ∧
      (∑ p ∈ active X (cut X ε), ((p:ℝ)-1)⁻¹) ≤ 48*(ε+1/log X) := by
  filter_upwards [absorb 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ))] with X hx h2
  intro ε he hu
  let y := root X (1/2-ε)
  let d := root X (1/2+ε)
  let Y := cut X ε
  let E := max Y (dual X Y)
  have hl : 0 < log X := by linarith [hx.2.1]
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by linarith [hx.1])
  have hp : (0:ℝ) < X := by linarith
  have hy : root X (1/3) ≤ y := rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hd : y ≤ d := rpow_le_rpow_of_exponent_le h1 (by linarith)
  have ht : 2 ≤ y := le_trans (show 2 ≤ root X (1/3) from h2) hy
  have hy0 : 0 < y := by linarith
  have hd0 : 0 < d := hy0.trans_le hd
  have hh : d*y = X := by
    unfold d y root
    rw [← rpow_add hp,show 1/2+ε+(1/2-ε) = 1 by ring,rpow_one]
  have hv : (dual X Y:ℝ) ≤ d := (div_le_one hd0).mp (Paper7Dual.rounding ht hd hh).2
  refine ⟨Nat.floor_mono hy,hv.trans (rpow_le_rpow_of_exponent_le h1 (by linarith)),?_⟩
  have hY : 1 ≤ Y := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hE : (E:ℝ) ≤ d := by
    unfold E
    rw [Nat.cast_max]
    exact max_le ((Nat.floor_le hy0.le).trans hd) hv
  have hP : ∀ p ∈ active X Y, log X / 3 ≤ log p := by
    intro p h
    have hlt : y < p := (Nat.floor_lt hy0.le).mp (mem_Ioc.mp (mem_filter.mp h).1).1
    have ha := log_le_log (rpow_pos_of_pos hp (1/3:ℝ)) (hy.trans hlt.le)
    rw [log_rpow hp] at ha
    linarith
  have hr := CollarReciprocal.range_bound hY (le_max_right Y (dual X Y)) (le_max_left Y (dual X Y)) hP
  have hY' : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have h3 := log_le_log hy0 (by linarith [show y < (Y:ℝ)+1 from Nat.lt_floor_add_one _] : y ≤ 2*(Y:ℝ))
  have h4 := log_le_log (by exact_mod_cast hY.trans (le_max_left Y (dual X Y)) : (0:ℝ) < E) hE
  rw [log_mul (by norm_num) (by linarith),show y = (X:ℝ)^(1/2-ε) by rfl,log_rpow hp] at h3
  rw [show d = (X:ℝ)^(1/2+ε) by rfl,log_rpow hp] at h4
  change _ ≤ 24*(1+log E-log Y) at hr
  apply le_of_mul_le_mul_right _ hl
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hl.ne']
  change (∑ p ∈ active X Y, ((p:ℝ)-1)⁻¹)*log X ≤ _
  linarith only [hr,h3,h4,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem approximation (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      0 ≤ value X ε - total X ε ∧ value X ε - total X ε ≤ 2*scale X C := by
  filter_upwards [geometry,absorb C,margin (2+C) (1/3) (by norm_num)] with X h hx hm
  intro ε he hu
  let Y := cut X ε
  have hl : 0 < log X := by linarith [hx.2.1]
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [hx.1])
  have hh : main X Y = total X ε := (move X Y).trans (sum_congr rfl fun _ h => row_eq h)
  unfold value
  rw [← hh]
  refine ⟨(gap X Y).1,(gap X Y).2.trans ?_⟩
  have hd : 2*(dual X Y:ℝ)*(log X)^2 ≤ scale X C := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h ε he hu).2.1
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans
    rw [scale,le_div_iff₀ (by positivity)]
    rw [rpow_add hl,rpow_two] at hm
    have hz : root X (2/3)*root X (1/3) = X := by
      unfold root
      rw [← rpow_add hp,show (2:ℝ)/3+1/3=1 by norm_num,rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ root X (2/3) by unfold root; positivity),hz]
  have hs := hx.2.2
  unfold minorCost at hs
  linarith only [hs,hd,show 0 ≤ (Nat.sqrt X:ℝ)*(log X)^2 by positivity]

theorem upper :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      0 ≤ value X ε ∧ value X ε ≤
        (2+48*CollarSift.K)*(ε+1/log X)*singular X*X := by
  filter_upwards [geometry,approximation 1,CollarSift.generic_rows,absorb 1] with X h hx hr h1
  intro ε he hu
  let Y := cut X ε
  have hl : 0 < log X := by linarith [h1.2.1]
  obtain ⟨hy,_,hs⟩ := h ε he hu
  have hk : 0 ≤ CollarSift.K := by unfold CollarSift.K; positivity
  have ha := Paper7Series.positive X
  have hp := zero_le_one.trans ha
  have ht : total X ε ≤ CollarSift.K*singular X*X * (48*(ε+1/log X)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun p hh => (row_le hh).trans (by rw [← div_eq_mul_inv]; exact hr _ hy p hh)
  refine ⟨Paper7Balanced.nonneg _ _,?_⟩
  have hv := (hx ε he hu).2
  rw [scale,rpow_one,div_eq_mul_inv] at hv
  have hm := mul_le_mul_of_nonneg_right (show 1/log X ≤ (ε+1/log X)*singular X from
    (le_add_of_nonneg_left he).trans (le_mul_of_one_le_right (by positivity) ha)) (Nat.cast_nonneg (α:=ℝ) X)
  simp only [one_div] at ht hm ⊢
  linarith only [hv,ht,hm]

end

#print axioms geometry
#print axioms approximation
#print axioms upper
end GoldbachZfcReduction.CollarPower
