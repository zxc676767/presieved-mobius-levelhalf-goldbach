import MovingMoment

set_option autoImplicit false
namespace GoldbachZfcReduction.MovingRows
noncomputable section
open Finset Filter LevelHalf ProgressionBridge Paper7Cut ConductorBias SquareScales UniformTransfer LogMoment QuarterRange MovingBias MovingMoment

def pivot (X Y E n : ℕ) := min Y ((X-n-1)/E)
def charge (X R : ℕ) (η : ℝ) := 2*((R:ℝ)^2*Real.log X*η)*Real.log X
def cost (X R : ℕ) := (threshold X R:ℝ)*((R:ℝ)^2*(Real.log X)^2)
def inner (X R Y E n : ℕ) := ∑ d ∈ Icc 1 Y, if X ≤ n+d*E then
    terms X R n d * Real.log d else 0

theorem formula {X Y E n : ℕ} (R : ℕ) (he : 1 ≤ E) (hn : n < X) :
    inner X R Y E n = moment (terms X R n) Y -
      moment (terms X R n) (pivot X Y E n) := by
  have hf : (Icc 1 Y).filter (fun d => X ≤ n+d*E) =
      Icc 1 Y \ Icc 1 (pivot X Y E n) := by
    ext d
    simp only [mem_filter,mem_Icc,mem_sdiff,pivot,le_min_iff,Nat.le_div_iff_mul_le he]
    omega
  rw [inner,← sum_filter,hf,sum_sdiff_eq_sub (Icc_subset_Icc_right (show pivot X Y E n ≤ Y from min_le_left _ _))]
  rfl

theorem border {X R n t : ℕ} (hn : n ∈ Icc 1 X)
    (ht : t ≤ threshold X R) (hu : threshold X R ≤ X) :
    |moment (terms X R n) (threshold X R) - moment (terms X R n) t| ≤ cost X R := by
  unfold moment
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc_right ht)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ ((R:ℝ)^2*(Real.log X)^2) ?_).trans
  · rw [nsmul_eq_mul,cost]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := card_le_card (show Icc 1 (threshold X R) \ Icc 1 t ⊆ Icc 1 (threshold X R)
      from sdiff_subset)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact_mod_cast h
  exact fun d hd => rough hn (Icc_subset_Icc_right hu (mem_sdiff.mp hd).1)

theorem point {X R Y E n : ℕ} {η : ℝ}
    (hn : n ∈ Icc 1 (X-2)) (hr : 1 ≤ R) (he : 1 ≤ E)
    (ht : threshold X R ≤ Y) (hx : Y ≤ X) (hm : Plain X η) :
    |inner X R Y E n| ≤ charge X R η +
      (if X ≤ n+threshold X R*E then cost X R else 0) := by
  have hv := Icc_subset_Icc_right (Nat.sub_le X 2) hn
  have h1 := mem_Icc.mp hn
  rw [formula R he (by omega)]
  by_cases hb : threshold X R ≤ pivot X Y E n
  · apply le_add_of_le_of_nonneg (cancel hv hr hb (min_le_left _ _) hx hm)
    exact ite_nonneg (by unfold cost; positivity) le_rfl
  · have hd : X ≤ n+threshold X R*E := by
      rw [pivot,le_min_iff,Nat.le_div_iff_mul_le he] at hb
      omega
    rw [if_pos hd]
    exact (abs_sub_le _ (moment (terms X R n) (threshold X R)) _).trans
      (add_le_add (cancel hv hr le_rfl ht hx hm)
        (border hv (le_of_not_ge hb) (ht.trans hx)))

theorem length {X D : ℕ} :
    #((Icc 1 (X-2)).filter (fun n => X ≤ n+D)) ≤ D := by
  have h : (Icc 1 (X-2)).filter (fun n => X ≤ n+D) ⊆ Ico (X-D) X := by
    intro n hn
    simp only [mem_filter,mem_Icc] at hn
    rw [mem_Ico]
    omega
  apply (card_le_card h).trans
  rw [Nat.card_Ico]
  omega

theorem total {X R Y E : ℕ} {η : ℝ} (hr : 1 ≤ R) (he : 1 ≤ E)
    (ht : threshold X R ≤ Y) (hx : Y ≤ X) (hm : Plain X η) (hp : 0 ≤ η) :
    |∑ n ∈ Icc 1 (X-2), inner X R Y E n| ≤ X * charge X R η +
      (threshold X R:ℝ)*E*cost X R := by
  have hl := Real.log_natCast_nonneg X
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun n hn => point hn hr he ht hx hm)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X 2)
    (by unfold charge; positivity)) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast length (X:=X) (D:=threshold X R*E)) (by unfold cost; positivity))

end

#print axioms formula
#print axioms border
#print axioms point
#print axioms length
#print axioms total
end GoldbachZfcReduction.MovingRows
