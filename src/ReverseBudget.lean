import ReverseModel

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseBudget
noncomputable section
open Finset Real Filter ReverseModel ReversePrime SplitScale SplitGap RoughPrimitive BVCharacter UniformTransfer RoughLevels
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def Q (X : ℕ) := pivot X * K X

theorem sieveLevel (b : ℝ) : ∀ᶠ X : ℕ in atTop, (Q X:ℝ) ≤ √X/(log X)^(b+8) := by
  filter_upwards [SplitScale.size,saving (b+8),basic] with X h hs hl
  have hh : 0 < log X := by linarith [hl.1]
  have hk : (K X:ℝ) ≤ gap X := Nat.floor_le (exp_pos _).le
  rw [Q,Nat.cast_mul,le_div_iff₀ (by positivity),mul_assoc]
  apply le_trans _ h
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hk hs (by positivity) (exp_pos _).le) (Nat.cast_nonneg _)

theorem belowCut : ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → K X ≤ CollarPower.cut X ε := by
  filter_upwards [PowerWindow.window,diverges.eventually (eventually_ge_atTop 2)] with X h ht
  intro ε h0 h1
  have hg := (h ε h0 h1).1
  have hl : 0 ≤ log X := by linarith [hg.big]
  have hh : t X / 2 ≤ log X / 4 := by
    nlinarith only [show 2 ≤ t X from ht,show (t X)^2=log X from sq_sqrt hl]
  have hr := hh.trans hg.wide
  rw [← exp_le_exp,exp_log (by exact_mod_cast (by linarith [hg.low] : 0 < CollarPower.cut X ε))] at hr
  unfold K gap
  exact_mod_cast ((Nat.floor_le (exp_pos _).le).trans hr)

theorem cap : ∀ᶠ X : ℕ in atTop, (limit X 1:ℝ) ≤ √X ∧ limit X 1 ≤ X := by
  filter_upwards [basic,eventually_ge_atTop 1] with X h hx
  have hh : 0 < log X := by linarith [h.1]
  have hd : (limit X 1:ℝ) ≤ √X := (Nat.floor_le (by positivity :
    0 ≤ √X/(log X)^((1:ℝ)+1+8))).trans (div_le_self (sqrt_nonneg _) (one_le_rpow h.1 (by norm_num)))
  have hs : (1:ℝ) ≤ √X := one_le_sqrt.mpr (by exact_mod_cast hx)
  exact ⟨hd,by exact_mod_cast (hd.trans ((le_mul_of_one_le_right (sqrt_nonneg _) hs).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg _))))⟩

theorem total {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∑ q ∈ Icc 1 (Q X), cost X q (limit X 1) ≤ C*scale X b := by
  obtain ⟨B,hb',hB⟩ := RoughModuli.uniform hb
  refine ⟨2*B+3,by positivity,?_⟩
  filter_upwards [hB,cap,sieveLevel b,basic,eventually_ge_atTop 1] with X h hd hq hl hx
  have h1 := hl.1
  have hh : 0 < log X := by linarith
  have hs : (1:ℝ) ≤ √X := one_le_sqrt.mpr (by exact_mod_cast hx)
  have hu : (Q X:ℝ)*√X*log X ≤ scale X b := by
    rw [scale,le_div_iff₀ (by positivity)]
    have hv := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h1 (show b+1 ≤ b+8 by linarith)) (Nat.cast_nonneg (α:=ℝ) (Q X))
    have hw := hv.trans ((le_div_iff₀ (by positivity)).mp hq)
    rw [rpow_add_one hh.ne'] at hw
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hw (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _)))
  have hv := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (Q X)) hs) hh.le).trans hu
  have hw := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.1
    (Nat.cast_nonneg (α:=ℝ) (Q X))) hh.le).trans hu
  simp only [cost,fee,sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  linarith only [h _ hq,hv,hw]

end

#print axioms sieveLevel
#print axioms belowCut
#print axioms cap
#print axioms total
end GoldbachZfcReduction.ReverseBudget
