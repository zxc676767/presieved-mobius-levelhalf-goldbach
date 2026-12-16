import PsiHyperbola

set_option autoImplicit false
namespace GoldbachZfcReduction.PsiFromMobius
noncomputable section
open Finset Filter Real SquareScales UniformTransfer CoprimeKernel

theorem threshold {X : ℕ} (hx : 1 ≤ X) (hm : 2 ≤ root X (1/3)) :
    root X (1/12) ≤ (Nat.sqrt X:ℝ) := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hs : 1 ≤ root X (1/12) := one_le_rpow h1 (by norm_num)
  let b := ⌊root X (1/12)⌋₊ + 1
  have hb : (b:ℝ) ≤ 2*root X (1/12) := by
    unfold b
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ root X (1/12) by linarith)]
  have hq : (b:ℝ) ≤ root X (1/2) := by
    apply hb.trans
    apply (mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ root X (1/12))).trans
    unfold root
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hu : (b:ℝ)^2 ≤ X := by
    apply (pow_le_pow_left₀ (by positivity) hq 2).trans
    rw [sq,root,← rpow_add hp]
    norm_num
  have hn : b ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by exact_mod_cast hu)
  apply le_trans _ (show (b:ℝ) ≤ Nat.sqrt X by exact_mod_cast hn)
  unfold b
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem transfer (hdec : OrdinaryRange.Decay) : PrefixPNT.PNT := by
  intro c hc
  have hc' : 0 < c+2 := by linarith
  obtain ⟨K,hk,h⟩ := hdec (c+2) hc'
  let B := K*24^(c+2)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨1 + 36*B,by positivity,?_⟩
  filter_upwards [absorb c,margin 0 (1/3) (by norm_num),OrdinaryRange.at_scale hc' hk h]
    with X ht hm hs
  obtain ⟨h9,hl,hcost⟩ := ht
  have hx : 1 ≤ X := by omega
  have hp : 0 < log X := by linarith
  have hy : 1 ≤ root X (1/48) := one_le_rpow (by exact_mod_cast hx) (by norm_num)
  rw [rpow_zero] at hm
  have hz := threshold hx (by linarith)
  have hD : (1:ℝ) ≤ Nat.sqrt X := by
    exact_mod_cast (Nat.le_sqrt'.mpr (by simpa : (1:ℕ)^2 ≤ X))
  have ht' : ∀ t : ℕ, Nat.sqrt X ≤ t → t ≤ X → |ordinary t| ≤ B/(log X)^(c+2) := by
    intro t hd _
    simpa only [Nat.div_one,B] using (hs t 1 (hz.trans (by exact_mod_cast hd)) Nat.one_pos
      (by simpa only [Nat.cast_one] using hy))
  apply (PsiHyperbola.finite hx (Nat.sqrt_le_self X) hl (by positivity) ht').trans
  have hb1 : (5*(Nat.sqrt X:ℝ)+2)*log X ≤ scale X c := by
    apply le_trans _ hcost
    unfold minorCost
    have hs1 := mul_le_mul_of_nonneg_right (by linarith : 5*(Nat.sqrt X:ℝ)+2 ≤
      16*(Nat.sqrt X:ℝ)) hp.le
    apply hs1.trans
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [add_mul 1,one_mul]
  refine add_le_add hb1 (le_of_eq ?_)
  rw [scale,rpow_add hp,rpow_two]
  field_simp
  ring

theorem quantitative : PrefixPNT.PNT := transfer PerronDecay.ordinary_decay

theorem deletion : Paper7MassRepair.Corrected := Paper7MassRepair.corrected quantitative

end

#print axioms threshold
#print axioms transfer
#print axioms quantitative
#print axioms deletion
end GoldbachZfcReduction.PsiFromMobius
