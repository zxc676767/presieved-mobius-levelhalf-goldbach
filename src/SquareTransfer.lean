import SquareMeanBound

/- Express the entire nonsquarefree branch through independent finite inputs. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareTransfer
noncomputable section
open Finset WeightedPan SquareCoordinates SquareProgressions SquareMeanBound UniformTransfer
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def branch (X Y : ℕ) := movingSum X Y (fun n => vonMangoldt n * bad (X-n))

theorem split {X Z : ℕ} (hz : 1 ≤ Z) (hu : Z ≤ X) (Y : ℕ) :
    branch X Y = powers X + (∑ a ∈ Icc 2 Z, block Y a (psi X)) +
      ∑ a ∈ Icc (Z+1) X, block Y a (psi X) := by
  have hs : Icc 2 X = Icc 2 Z ∪ Icc (Z+1) X := by
    ext a
    simp only [mem_Icc,mem_union]
    omega
  have hd : Disjoint (Icc 2 Z) (Icc (Z+1) X) := by
    refine disjoint_left.mpr fun a ha h => ?_
    have := (mem_Icc.mp ha).2
    have := (mem_Icc.mp h).1
    omega
  rw [branch,sqful_split,hs,sum_union hd,add_assoc]
  rfl

theorem truncate {X Z : ℕ} (hz : 1 ≤ Z) (hu : Z ≤ X) {Y : ℕ} (hy : Y ≤ X) :
    |branch X Y - powers X - (∑ a ∈ Icc 2 Z, block Y a (psi X))| ≤
      2*X*(Real.log X)^2*(1+Real.log X)^2/((Z:ℝ)+1) := by
  rw [split hz hu,show ∀ x y z : ℝ, x+y+z-x-y=z from fun _ _ _ => by ring]
  exact (abs_sum_le_sum_abs _ _).trans (SquareTail.absolute_tail (hz.trans hu) hy hu)

theorem power_abs {X : ℕ} (hx : 1 ≤ X) :
    |powers X| ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X := by
  have h0 : 0 ≤ powers X := by
    apply sum_nonneg
    intro n _
    have hb : 0 ≤ bad (X-n) := by unfold bad; split <;> norm_num
    exact mul_nonneg (mul_nonneg vonMangoldt_nonneg hb) vonMangoldt_nonneg
  rw [abs_of_nonneg h0]
  exact ProperMass.powers_sharp X hx

theorem finite {X Y Z : ℕ} {ε : ℝ} (hz : 1 ≤ Z) (hu : Z ≤ Y) (hy : Y ≤ X)
    (hl : 1 ≤ Real.log X) (he : 0 ≤ ε) (hm : Mean X Y Z ε)
    {F : ℕ → ℝ} (hf : ProgressionBridge.Envelope X (Z^2*Y) F) :
    |branch X Y| ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X +
      cost X Y Z F + 12*X*ε*(Real.log X)^3 +
      ∑ a ∈ Icc (Z+1) X, |block Y a (psi X)| := by
  have hx := hz.trans (hu.trans hy)
  rw [split hz (hu.trans hy)]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (abs_sum_le_sum_abs _ _)
  rw [add_assoc]
  apply (abs_add_le _ _).trans
  refine add_le_add (power_abs hx) ?_
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (add_le_add (small_error hx hy hf) (total hu hy hl he hm))
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)

theorem estimate {X Y Z : ℕ} {A B C : ℝ} (hz : 1 ≤ Z) (hu : Z ≤ Y) (hy : Y ≤ X)
    (hl : 1 ≤ Real.log X) (hZ : Z = ⌊(Real.log X)^(A+4)⌋₊)
    (hq : Z^2*Y ≤ Nat.sqrt X) (hc : minorCost X ≤ scale X A)
    (hp : 0 ≤ C) (hm : Mean X Y Z (C/(Real.log X)^(A+3))) {F : ℕ → ℝ}
    (hf : PrefixInput X (Z^2*Y) (2*A+5) B F) :
    |branch X Y| ≤ (10+2*B+12*C)*scale X A := by
  have hx := hz.trans (hu.trans hy)
  have hL : 0 < Real.log X := by linarith
  have hlo : (Z:ℝ) ≤ (Real.log X)^(A+4) := by rw [hZ]; exact Nat.floor_le (by positivity)
  have hhi : (Real.log X)^(A+4) ≤ (Z:ℝ)+1 := by rw [hZ]; exact (Nat.lt_floor_add_one _).le
  have htotal := hf.total
  rw [show 2*A+5+1=2*A+6 by ring] at htotal
  have hcost := cost_bound hl hz (hu.trans hy) hlo hq hc hf.bounds htotal
  have hmain := SquareMeanBound.log_bound hu hy hl hp hm
  have htail := SquareTail.log_tail hx hl hy (hu.trans hy) A hhi
  have hpow := (small_costs hl (Nat.zero_le _)).2.1.trans hc
  simp only [Nat.cast_zero,zero_mul,add_zero] at hpow
  have hb : |branch X Y| ≤ |powers X| +
      ((∑ a ∈ Icc 2 Z, |block Y a (psi X)-block Y a (model X)|) +
       ∑ a ∈ Icc 2 Z, |block Y a (model X)|) +
       ∑ a ∈ Icc (Z+1) X, |block Y a (psi X)| := by
    rw [split hz (hu.trans hy)]
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (abs_sum_le_sum_abs _ _)
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  linarith only [hb,(power_abs hx).trans hpow,(small_error hx hy hf.bounds).trans hcost,hmain,htail]

end

#print axioms split
#print axioms truncate
#print axioms power_abs
#print axioms finite
#print axioms estimate
end GoldbachZfcReduction.SquareTransfer
