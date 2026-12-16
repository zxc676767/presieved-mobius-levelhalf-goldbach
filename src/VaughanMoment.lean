import VaughanTail
import BVLarge

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanMoment
noncomputable section
open Filter Real SquareScales UniformTransfer BVConductor BVMean BVAbel
open VaughanProduct VaughanScale

def C : ℝ := 12 + 96*K

theorem positive : 0 ≤ C := by have := kpos; unfold C; positivity

theorem margin_cut {X : ℕ} {v : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ log X)
    (hm : (log X)^(v+v) ≤ root X (1/8) / 2) : ((log X)^v)^2 ≤ (cutoff X:ℝ) := by
  have hp : 0 < log X := by linarith
  rw [pow_two,← Real.rpow_add hp]
  have hh := root_bounds hx
  have he : (1:ℝ) ≤ cutoff X := by exact_mod_cast hh.1
  exact hm.trans (by unfold root; linarith [hh.2.2])

theorem large {X Q : ℕ} {s : ℝ} (hs : 0 < s) (hx : 1 ≤ X) (hl : 1 ≤ log X)
    (hq : 1 ≤ Q) (hb : (log X)^(s+5) ≤ (Q:ℝ))
    (hu : (Q:ℝ) ≤ √X/(log X)^(s+5))
    (hd : ((log X)^(s+5))^2 ≤ (cutoff X:ℝ)) :
    moment (weight X) Q ≤ C*scale X s*Q := by
  have hp : 0 < log X := by linarith
  have ha := Real.rpow_pos_of_pos hp (s+5)
  have hq' : (Q:ℝ) ≤ √X := hu.trans (div_le_self (sqrt_nonneg _) (one_le_rpow hl (by linarith)))
  have ht := VaughanScale.mean hx hl hq hq'
  have he := VaughanTail.full hx hl hq ha hb ((le_div_iff₀ ha).mp hu) hd
  have hall := (comparison X Q).trans (add_le_add (ht.trans (add_le_add le_rfl he)) le_rfl)
  have h1 := BVLarge.first hp hb
  have h2 := BVLarge.last hu
  have h3 : (log X)^5 * scale X (s+5) = scale X s := by
    have h := scale_add hp s 5
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    exact h
  have h4 : log X ≤ (log X)^5 := le_self_pow₀ hl (by decide : (5:ℕ) ≠ 0)
  have h5 : (log X)^2 ≤ (log X)^5 := pow_le_pow_right₀ hl (by decide)
  have h6 : 0 ≤ scale X (s+5)*Q := by unfold scale; positivity
  have h7 := mul_le_mul h1 h4 hp.le h6
  have h8 := mul_le_mul h2 h5 (sq_nonneg _) h6
  refine hall.trans ?_
  unfold C
  change _ + 96*K*scale X (s+5)*Q*(log X)^5 + _ ≤ _
  have h10 : (X:ℝ) ≤ scale X s * Q :=
    BVLarge.first hp ((Real.rpow_le_rpow_of_exponent_le hl (by linarith : s ≤ s+5)).trans hb)
  rw [← h3] at h10 ⊢
  linarith only [h7,h8,h10]

theorem uniform (sw : BVSmall.SiegelWalfisz) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Q : ℕ, 1 ≤ Q → (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(s+5) →
      moment (weight X) Q ≤ B*scale X s*Q := by
  obtain ⟨H,hh,hsw⟩ := BVSmall.maximal sw (b:=s+(s+5)) (c:=s+5) (by linarith) (by linarith)
  have hc := positive
  refine ⟨H+C,by positivity,?_⟩
  filter_upwards [hsw,margin ((s+5)+(s+5)) (1/8) (by norm_num),absorb s] with X hw hm hx
  intro Q hq hu
  have hl := hx.2.1
  have hp : 0 < Real.log X := by linarith
  have hz : 0 ≤ scale X s := by unfold scale; positivity
  have hX : 1 ≤ X := by have := hx.1; omega
  by_cases hd : (Q:ℝ) ≤ (log X)^(s+5)
  · exact (small hl hd hw).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hc) hz) (Nat.cast_nonneg _))
  exact (large hs hX hl hq (le_of_not_ge hd) hu (margin_cut hX hl hm)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hh) hz) (Nat.cast_nonneg _))

end

#print axioms positive
#print axioms margin_cut
#print axioms large
#print axioms uniform
end GoldbachZfcReduction.VaughanMoment
