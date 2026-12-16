import MovingRows

set_option autoImplicit false
namespace GoldbachZfcReduction.MovingCompare
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias MovingMoment WeightedPan

def interval (X R d L : ℕ) := ConductorBias.low X (X-2) R d -
  ConductorBias.low X (L-1) R d

theorem compare_one {X R d L : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ Real.log X) (hr : 1 ≤ R)
    (hd : 2 ≤ d) (hu : d ≤ X) (hL : 1 ≤ L) (hU : L ≤ X-1) :
    |prog X d L - interval X R d L| ≤ 2*excess X R d + 2*Real.log X := by
  have hp := excess_pos X R d
  by_cases hc : Nat.Coprime d X
  · have hu1 := abs_le.mp (estimate (R:=R) hl (Nat.sub_le X 2) hr (by omega) hu hc)
    have hu2 := abs_le.mp (estimate (t:=L-1) (R:=R) hl (by omega) hr (by omega) hu hc)
    rw [difference hL hU,interval]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh : localFactor X d = 0 := if_neg hc
  simp only [interval,ConductorBias.low,hh,mul_zero,sub_self,sub_zero]
  exact (BadModulus.prog_nonunit (by omega : 1 ≤ X) hc L).trans (by linarith)

theorem restore (Y : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 2 Y, weight d * f d) = ∑ d ∈ Icc 1 Y, weight d * f d := by
  apply sum_subset (Icc_subset_Icc (by decide) le_rfl)
  intro d hd hn
  simp only [mem_Icc] at hd hn
  rw [show d=1 by omega,weight_one,zero_mul]

theorem edge_estimate {X R Y : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ Real.log X)
    (hr : 1 ≤ R) (hy : 1 ≤ Y) (hu : Y ≤ Nat.sqrt X) :
    |discrepancy X (dual X Y) Y -
      (-∑ n ∈ Icc 1 (X-2), MovingRows.inner X R Y (dual X Y) n)| ≤
      ProgressionBridge.cost X Y (excess X R) := by
  have he := CompositeExcess.dual_pos hx hu
  have hf : (∑ d ∈ Icc 2 Y, weight d * edge X R Y d) =
      -∑ n ∈ Icc 1 (X-2), MovingRows.inner X R Y (dual X Y) n := by
    rw [restore,← sum_neg_distrib]
    unfold MovingRows.inner
    simp_rw [← sum_neg_distrib]
    rw [sum_comm (s:=Icc 1 (X-2))]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_neg_distrib,edge_cell he hd]
  rw [← hf,fubini_flip X _ _ hy]
  have hyx := hu.trans (Nat.sqrt_le_self X)
  apply (LevelHalf.compare Y (fun d => prog X d (cut X Y d)) (edge X R Y)).trans
  apply aggregate hyx hl
  intro d hd
  have hd1 := (mem_Icc.mp hd).1
  have hp : 2 ≤ d*dual X Y := by nlinarith
  exact compare_one hx hl hr hd1 ((mem_Icc.mp hd).2.trans hyx)
    (le_max_left _ _) (by unfold cut; omega)

theorem full_estimate {X R Y : ℕ} (hx : 9 ≤ X) (hl : 1 ≤ Real.log X)
    (hr : 1 ≤ R) (hy : Y ≤ X) :
    |S1 X Y - model X R Y| ≤ ProgressionBridge.cost X Y (excess X R) := by
  rw [model,← restore]
  apply (LevelHalf.compare Y (fun d => prog X d 1) (ConductorBias.low X (X-2) R)).trans
  apply aggregate hy hl
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  have h0 : ConductorBias.low X (1-1) R d = 0 := by
    simp [ConductorBias.low,atom_sum]
  have h := compare_one (L:=1) hx hl hr h1 (h2.trans hy) le_rfl (by omega)
  rwa [interval,h0,sub_zero] at h

theorem common {X R Y : ℕ} {η : ℝ} (hr : 1 ≤ R) (ht : threshold X R ≤ Y) (hy : Y ≤ X)
    (hm : Plain X η) (hp : 0 ≤ η) :
    |model X R Y - model X R X| ≤ X * MovingRows.charge X R η := by
  rw [full_model,full_model,neg_sub_neg,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (MovingRows.charge X R η) ?_).trans
  · rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    have hl := Real.log_natCast_nonneg X
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X 2)
      (by unfold MovingRows.charge; positivity)
  intro n hn
  exact cancel (Icc_subset_Icc_right (Nat.sub_le X 2) hn) hr ht hy le_rfl hm

end

#print axioms compare_one
#print axioms restore
#print axioms edge_estimate
#print axioms full_estimate
#print axioms common
end GoldbachZfcReduction.MovingCompare
