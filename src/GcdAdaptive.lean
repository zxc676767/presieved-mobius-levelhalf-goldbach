import GcdRows

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdAdaptive
noncomputable section
open Finset Real Filter GcdRows ReverseLift ReversePoint ReverseRange ReverseShort RoughTail CollarPower UniformTransfer RoughLevels SplitScale SplitGap
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def twinWith (X Y Z R D : ℕ) (U : ℕ → ℕ) :=
  ∑ p ∈ outer X Y Z, log p * ∑ m ∈ Ioc (lower Y Z R p) (upper X R p),
    slope p m * highPart (X-p*m) D * highPart m (U p)

theorem identity (X Y Z R D : ℕ) (U : ℕ → ℕ) :
    form X Y Z R D (fun m => vonMangoldt m) - twinWith X Y Z R D U =
      ∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 (U p), raw X Y R Z D p a := by
  rw [sub_eq_iff_eq_add,form,twinWith,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← ReverseShort.exchange,← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [RoughTail.split (show 0 < m by have := (mem_Ioc.mp hm).1;omega) (U p),mul_add]

theorem difference {X Y Z R D V : ℕ} {U : ℕ → ℕ}
    (hu : ∀ p ∈ outer X Y Z, U p ≤ V) :
    |form X Y Z R D (fun m => vonMangoldt m) - twinWith X Y Z R D U| ≤
      normSum X Y Z R D V := by
  rw [identity]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (hu p hp)) (fun _ _ _ => abs_nonneg _)

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ U : ℕ → ℕ, (∀ p ∈ outer X (cut X ε) (pivot X), U p ≤ K X) →
      |SplitPoint.longSum X ε - twinWith X (cut X ε) (pivot X) (edge X) (limit X 1) U| ≤
        C * scale X A := by
  obtain ⟨C,hc,hC⟩ := ReverseLift.comparison (A:=A)
  obtain ⟨B,hb,hB⟩ := GcdRows.absolute ha
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [hC,hB,ProductLevel.available (by norm_num : (0:ℝ)<1)] with X h g hd
  intro he ε h0 h1 U hu
  have ht := h he ε h0 h1
  rw [abs_sub_comm] at ht
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ht
    ((difference hu).trans (g he ε h0 h1 _ _ hd.1 le_rfl)))

end

#print axioms identity
#print axioms difference
#print axioms uniform
end GoldbachZfcReduction.GcdAdaptive
