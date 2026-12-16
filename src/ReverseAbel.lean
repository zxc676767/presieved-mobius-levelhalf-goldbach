import ReversePrime

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseAbel
noncomputable section
open Finset Real Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

variable {N L : ℕ} {E B : ℝ} {f w : ℕ → ℝ}

theorem interval (hl : L ≤ N) (hf : ∀ t ≤ N, |∑ b ∈ Ioc 0 t, f b| ≤ E) :
    |∑ b ∈ Ioc L N, f b| ≤ 2*E := by
  have hh := sum_Ioc_consecutive f (Nat.zero_le L) hl
  rw [eq_sub_of_add_eq' hh]
  exact (abs_sub _ _).trans ((add_le_add (hf N le_rfl) (hf L hl)).trans (two_mul _).symm.le)

theorem estimate (he : 0 ≤ E) (hb : 0 ≤ B)
    (hf : ∀ t ≤ N, |∑ b ∈ Ioc 0 t, f b| ≤ E)
    (hw : ∀ i ∈ Ioc L N, 0 ≤ w i ∧ w i ≤ B)
    (ha : ∀ i ∈ Ioc L N, ∀ j ∈ Ioc L N, i ≤ j → w j ≤ w i) :
    |∑ b ∈ Ioc L N, w b*f b| ≤ B*(2*E) := by
  induction N generalizing B w with
  | zero => simp only [Ioc_eq_empty_of_le (Nat.zero_le L),sum_empty,abs_zero]; positivity
  | succ n ih =>
    by_cases hl : L ≤ n
    · have ht : n+1 ∈ Ioc L (n+1) := mem_Ioc.mpr ⟨Nat.lt_succ_of_le hl,le_rfl⟩
      have hu := hw _ ht
      have hs : Ioc L n ⊆ Ioc L (n+1) := Ioc_subset_Ioc le_rfl (Nat.le_succ n)
      have hr := ih (w:=fun b => w b - w (n+1)) (sub_nonneg.mpr hu.2)
        (fun t h => hf t (Nat.le_succ_of_le h))
        (fun i hi => ⟨sub_nonneg.mpr (ha i (hs hi) _ ht (mem_Ioc.mp (hs hi)).2),
          sub_le_sub_right (hw i (hs hi)).2 _⟩)
        (fun i hi j hj hij => sub_le_sub_right (ha i (hs hi) j (hs hj) hij) _)
      have hh := mul_le_mul_of_nonneg_left (interval (L:=L) (hl.trans (Nat.le_succ n)) hf) hu.1
      rw [← abs_of_nonneg hu.1,← abs_mul,abs_of_nonneg hu.1] at hh
      have hh' : (∑ b ∈ Ioc L (n+1), w b*f b) =
          (∑ b ∈ Ioc L n, (w b-w (n+1))*f b) + w (n+1)*(∑ b ∈ Ioc L (n+1), f b) := by
        simp only [sum_Ioc_succ_top hl,sub_mul,sum_sub_distrib,← mul_sum]
        ring
      rw [hh']
      exact (abs_add_le _ _).trans ((add_le_add hr hh).trans (le_of_eq (by ring)))
    rw [Ioc_eq_empty_of_le (by omega : n+1 ≤ L),sum_empty,abs_zero]
    positivity

end

#print axioms interval
#print axioms estimate
end GoldbachZfcReduction.ReverseAbel
