import BVMean

set_option autoImplicit false
namespace GoldbachZfcReduction.BVLarge
noncomputable section
open Filter Finset SquareScales UniformTransfer BVAbel BVConductor BVMean
open BVSmall

theorem first {X N : ℕ} {a : ℝ} (hl : 0 < Real.log X)
    (hd : (Real.log X)^a ≤ (N:ℝ)) :
    (X:ℝ) ≤ scale X a*N := by
  have hp := Real.rpow_pos_of_pos hl a
  rw [scale,div_mul_eq_mul_div,le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

theorem middle {X : ℕ} {a : ℝ} (hl : 0 < Real.log X) (hx : 1 ≤ X)
    (hm : (Real.log X)^a ≤ root X (1/6)/2) :
    root X (5/6) ≤ scale X a := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  rw [scale,le_div_iff₀ (Real.rpow_pos_of_pos hl a)]
  have hu : (Real.log X)^a ≤ root X (1/6) := by linarith [Real.rpow_pos_of_pos hl a]
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (Nat.cast_nonneg _) (5/6))).trans ?_
  unfold root
  rw [← Real.rpow_add hp,show (5:ℝ)/6+1/6=1 by norm_num,Real.rpow_one]

theorem last {X N : ℕ} {a : ℝ}
    (hn : (N:ℝ) ≤ Real.sqrt X/(Real.log X)^a) :
    Real.sqrt X*(N:ℝ)^2 ≤ scale X a*N := by
  have ht := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg X)
  rw [← mul_div_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at ht
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)

theorem large {X N : ℕ} {s C : ℝ} (hl : 1 ≤ Real.log X) (hx : 1 ≤ X)
    (hc : 0 ≤ C) (hd : (Real.log X)^(s+5) ≤ (N:ℝ))
    (hm : (Real.log X)^(s+5) ≤ root X (1/6)/2)
    (hn : (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(s+5))
    (ht : T X N ≤ C*((X:ℝ)+root X (5/6)*N+Real.sqrt X*(N:ℝ)^2)*(Real.log X)^5) :
    moment (weight X) N ≤ (3*C+1)*scale X s*N := by
  have hp : 0 < Real.log X := by linarith
  have h1 := first hp hd
  have h2 := mul_le_mul_of_nonneg_right (middle hp hx hm) (Nat.cast_nonneg (α:=ℝ) N)
  have h3 := last hn
  have he : (X:ℝ)+root X (5/6)*N+Real.sqrt X*(N:ℝ)^2 ≤ 3*scale X (s+5)*N := by
    linarith only [h1,h2,h3]
  have ha := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hc) (by positivity))
  have hb := first hp ((Real.rpow_le_rpow_of_exponent_le hl (by linarith : s ≤ s+5)).trans hd)
  have hs := scale_add hp s 5
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  norm_num only [Nat.cast_ofNat] at hs
  apply (comparison X N).trans
  apply (add_le_add ha hb).trans
  exact le_of_eq (by
    rw [show C*(3*scale X (s+5)*N)*(Real.log X)^5 =
      3*C*((Real.log X)^5*scale X (s+5))*N by ring,hs]
    ring)

theorem uniform (sw : SiegelWalfisz) (bm : BasicMean) {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(s+5) →
      moment (weight X) N ≤ K*scale X s*N := by
  obtain ⟨C,hc,hbm⟩ := bm
  obtain ⟨H,hh,hsw⟩ := maximal sw (b:=s+(s+5)) (c:=s+5) (by linarith) (by linarith)
  refine ⟨H+(3*C+1),by positivity,?_⟩
  filter_upwards [hbm,hsw,margin (s+5) (1/6) (by norm_num),absorb s] with X ht hw hm hx
  intro N hn hn'
  have hl := hx.2.1
  have hp : 0 < Real.log X := by linarith
  have hz : 0 ≤ scale X s := by unfold scale; positivity
  by_cases hd : (N:ℝ) ≤ (Real.log X)^(s+5)
  · refine (small hl hd hw).trans ?_
    gcongr
    linarith
  have hne : (N:ℝ) ≤ Real.sqrt X :=
    hn'.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
  have hv := large hl (by have := hx.1; omega) hc (le_of_not_ge hd) hm hn' (ht N hn hne)
  exact hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hh) hz) (Nat.cast_nonneg _))

end

#print axioms first
#print axioms middle
#print axioms last
#print axioms large
#print axioms uniform
end GoldbachZfcReduction.BVLarge
