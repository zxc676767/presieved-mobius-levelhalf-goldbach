import ReverseRange

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseLift
noncomputable section
open Finset Real Filter ReverseRange SplitLambda SplitWeights RoughThin RoughTail
open CollarPower UniformTransfer SplitScale SplitPoint RoughLevels
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def coeff (X Z R p m : ℕ) := if good X p ∧ p ≤ Z then amplitude X Z R p m else 0

def form (X Y Z R D : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ outer X Y Z, log p * ∑ m ∈ Ioc (lower Y Z R p) (upper X R p),
    slope p m * highPart (X-p*m) D * f m

theorem original (X Y Z R D : ℕ) :
    primeForm X Y D (coeff X Z R) = SplitRows.mixed X Y Z R D := by
  rw [← exact_range];unfold primeForm bilinear
  refine sum_congr rfl fun p hp => sum_congr rfl fun m hm => ?_
  by_cases hg : good X p
  · by_cases hz : p ≤ Z
    · rw [coeff,if_pos ⟨hg,hz⟩]
    simp [coeff,amplitude,SplitLines.keep,hz]
  simp [coeff,SplitWeights.prime,hg]

theorem actual (X Y Z R D : ℕ) :
    full X Y D (coeff X Z R) = form X Y Z R D (fun m => vonMangoldt m) := by
  rw [full,bilinear,form]
  have hh : outer X Y Z ⊆ Ioc Y X := filter_subset _ _
  refine Eq.trans (sum_subset hh ?_).symm ?_
  · intro p hp hn
    have hg : ¬ (good X p ∧ p ≤ Z) := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
    simp [coeff,hg]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,hg,hz⟩ := mem_filter.mp hp
  have hs : Ioc (lower Y Z R p) (upper X R p) =
      (Ioc Y (PowerLengths.stop X p)).filter (SplitLines.keep X Z R p) := by
    ext m
    rw [membership hg.1.pos hz,mem_filter]
  rw [hs,sum_filter,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [coeff,if_pos ⟨hg,hz⟩,ArithmeticFunction.vonMangoldt_apply_prime hg.1,amplitude,ReverseRange.slope]
  split <;> ring

theorem comparison {A : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |form X (cut X ε) (pivot X) (edge X) (limit X 1) (fun m => vonMangoldt m) -
        longSum X ε| ≤ C * scale X A := by
  obtain ⟨C,hc,hC⟩ := SplitTransfer.uniform A
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,PowerWindow.window] with X h hw
  intro he ε h0 h1
  have hg := (hw ε h0 h1).1
  have hy : 1 ≤ log (cut X ε) := by linarith [hg.big,hg.wide]
  rw [← actual,longSum,SplitLines.identity he,← original]
  apply h ε h0 h1
  intro p hp m hm
  unfold coeff
  split
  · exact SplitLambda.bound hy hp hm
  norm_num

end

#print axioms original
#print axioms actual
#print axioms comparison
end GoldbachZfcReduction.ReverseLift
