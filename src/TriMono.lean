import TriGram

set_option autoImplicit false
namespace GoldbachZfcReduction.TriMono
noncomputable section
open Finset Real Filter TriGram TriCut TriRow LineFlip LineMoment ReverseRange SplitScale RoughLevels
open scoped Classical

theorem subset {X Z Y Y' : ℕ} (h : Y ≤ Y') :
    primes X Y' Z ⊆ primes X Y Z := by
  intro p hp
  obtain ⟨ha,ht⟩ := mem_filter.mp hp
  obtain ⟨hi,hg⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.trans_lt hl,hu⟩,hg⟩,h.trans_lt ht⟩

theorem fixed {X Z Y Y' p : ℕ} (h : Y ≤ Y') (hp : p ∈ primes X Y' Z) (R t : ℕ) :
    mates X Y' Z R p t = mates X Y Z R p t := by
  obtain ⟨_,hl,hu,_⟩ := ReverseRange.prime (mem_filter.mp hp).1
  have hh := hl.le.trans hu
  rw [mates,mates,lower,lower,max_eq_right hh,max_eq_right (h.trans hh)]

theorem restrict {X Z Y Y' : ℕ} (h : Y ≤ Y') (R D t : ℕ) (f : Colour) :
    energy X Y' Z R D t f ≤ energy X Y Z R D t f := by
  rw [energy,energy]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset h) ?_)
  · refine sum_congr rfl fun p hp => ?_
    rw [fixed h hp R t]
  intro p hp _
  refine sum_nonneg fun b _ => mul_nonneg ?_ (sq_nonneg _)
  unfold wt
  exact Nat.cast_nonneg _

theorem lower (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ Y R t : ℕ,
    ∀ f : Colour, proper f →
    -((X:ℝ)^2/(log X)^A) ≤ (balance X Y (pivot X) R (limit X 1) t f:ℝ) := by
  filter_upwards [TriDiagonal.saving A] with X h
  intro Y R t f hf
  have hu := h Y R (PairPrefix.truncated X Y (pivot X) R (limit X 1) t)
    (fun _ _ => PairSingle.bounded ..)
  have hh := TriGram.positive X Y (pivot X) R (limit X 1) t f
  rw [TriGram.square hf] at hh
  rw [mul_div_assoc] at hu
  linarith only [hu,hh]

theorem upper (A : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ Y Y' R t : ℕ, Y ≤ Y' →
    ∀ f : Colour, proper f →
    (balance X Y' (pivot X) R (limit X 1) t f:ℝ) ≤
      (balance X Y (pivot X) R (limit X 1) t f:ℝ) + (X:ℝ)^2/(log X)^A := by
  filter_upwards [TriDiagonal.saving A] with X h
  intro Y Y' R t hY f hf
  have hu := h Y R (PairPrefix.truncated X Y (pivot X) R (limit X 1) t)
    (fun _ _ => PairSingle.bounded ..)
  have hh := restrict (X:=X) (Z:=pivot X) hY R (limit X 1) t f
  rw [TriGram.square hf,TriGram.square hf] at hh
  rw [mul_div_assoc] at hu
  have hn := TriFull.positive X Y' (pivot X) R (limit X 1)
    (PairPrefix.truncated X Y' (pivot X) R (limit X 1) t)
  linarith only [hu,hh,hn]

end

#print axioms subset
#print axioms fixed
#print axioms restrict
#print axioms lower
#print axioms upper
end GoldbachZfcReduction.TriMono
