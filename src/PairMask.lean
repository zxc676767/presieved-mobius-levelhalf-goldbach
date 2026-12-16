import LagShift

set_option autoImplicit false
namespace GoldbachZfcReduction.PairMask
noncomputable section
open Finset Real Filter LagShift
open scoped Classical

def keep (P : ℕ → ℕ → Prop) (Q : ℕ → Prop) (h i : ℕ) :=
  P h i ∧ Q i ∧ Q (i+h)

theorem diff {N : ℕ} (P : ℕ → ℕ → Prop) (Q : ℕ → Prop) (z w : ℕ → ℝ)
    (hw : ∀ i < N, 0 ≤ w i)
    (hz : ∀ i < N, ∀ j < N, ¬ Q i → |z i * z j| ≤ w i) (h : ℕ) :
    |LagShift.slice N z P h - LagShift.slice N z (keep P Q) h| ≤
      2 * ∑ i ∈ range N, w i := by
  have h1 : ∑ i ∈ range (N-h), w i ≤ ∑ i ∈ range N, w i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun i hi _ => hw i (mem_range.mp hi))
  have h2 : ∑ i ∈ range (N-h), w (i+h) ≤ ∑ i ∈ range N, w i := by
    have hinj : Function.Injective (fun i : ℕ => i+h) := fun _ _ he => Nat.add_right_cancel he
    rw [← sum_image (f:=w) (s:=range (N-h)) hinj.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => hw i (mem_range.mp hi))
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hi ⊢
    omega
  unfold LagShift.slice
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ i ∈ range (N-h), (w i+w (i+h)))
  · refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have hx : i < N := by omega
    have hy : i+h < N := by omega
    have hs := hw _ hx
    have ht := hw _ hy
    by_cases hp : P h i
    · by_cases hq : Q i
      · by_cases hr : Q (i+h)
        · simpa only [keep,hp,hq,hr,true_and,if_true,sub_self,abs_zero] using add_nonneg hs ht
        simp only [keep,hp,hq,hr,true_and,if_false,if_true,sub_zero]
        rw [mul_comm (z i)]
        exact (hz _ hy _ hx hr).trans (le_add_of_nonneg_left hs)
      simp [keep,hp,hq]
      exact (hz _ hx _ hy hq).trans (le_add_of_nonneg_right ht)
    simpa [keep,hp] using add_nonneg hs ht
  rw [sum_add_distrib,two_mul]
  exact add_le_add h1 h2

theorem bound {N : ℕ} (P : ℕ → ℕ → Prop) (Q : ℕ → Prop) (z w : ℕ → ℝ)
    (hw : ∀ i < N, 0 ≤ w i)
    (hz : ∀ i < N, ∀ j < N, ¬ Q i → |z i * z j| ≤ w i) (J : ℕ) :
    |kept N J z P - kept N J z (keep P Q)| ≤
      N * (2 * ∑ i ∈ range N, w i) := by
  rw [kept,kept,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun h _ => diff P Q z w hw hz h).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
    (mul_nonneg (by norm_num) (sum_nonneg fun i hi => hw i (mem_range.mp hi)))

end

#print axioms diff
#print axioms bound
end GoldbachZfcReduction.PairMask
