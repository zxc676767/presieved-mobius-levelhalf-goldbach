import PairCoefficient
import PairLayer

set_option autoImplicit false
namespace GoldbachZfcReduction.PairPure
noncomputable section
open Finset Real Filter LineFlip LineSequence PairCoefficient ReverseRange SplitLambda SplitWeights ReverseLift RoughThin
open scoped Classical

open ArithmeticFunction (moebius)

def coeffAt (X Y Z R D : ℕ) (r : ℕ × ℕ) (i : ℕ) : ℝ :=
  if valid X Y Z R D r i then -(moebius (nextD X Y Z R D r i):ℝ) else 0

def first (X Y Z R D : ℕ) (a : LagIndex.Idx) := nextD X Y Z R D a.1 a.2
def second (X Y Z R D : ℕ) (a : LagIndex.Idx) := a.1.1 * nextM X Y Z R D a.1 a.2
def amount (X Y Z R D : ℕ) (a : LagIndex.Idx) := coeffAt X Y Z R D a.1 a.2

theorem bounded (X Y Z R D : ℕ) (r : ℕ × ℕ) (i : ℕ) :
    |coeffAt X Y Z R D r i| ≤ 1 := by
  unfold coeffAt
  split
  · rw [abs_neg];exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simp

theorem limits {X Y Z R D : ℕ} {a : LagIndex.Idx} (ha : a ∈ LagIndex.nodes X Y Z R D) :
    first X Y Z R D a ≤ X ∧ second X Y Z R D a ≤ X := by
  obtain ⟨hr,hi⟩ := mem_sigma.mp ha
  have he := (spec hr (mem_range.mp hi)).2.2
  have hb : 0 < a.1.2 := (mem_Icc.mp (data hr).2.1).1
  exact ⟨(Nat.le_mul_of_pos_left _ hb).trans (by omega : a.1.2*nextD X Y Z R D a.1 a.2 ≤ X),
    (LagIndex.info hr (mem_range.mp hi)).2.1.le⟩

theorem actual (X Y Z R D : ℕ) :
    primeForm X Y D (coeff X Z R) = form X Y Z R D (SplitWeights.prime X) := by
  rw [primeForm,bilinear,form]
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
  rw [coeff,if_pos ⟨hg,hz⟩,show SplitWeights.prime X p = log p by simp [SplitWeights.prime,hg],amplitude,ReverseRange.slope]
  split <;> ring

theorem entry {X Y Z D : ℕ} {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D) (R i : ℕ) :
    term X Y Z R D (SplitWeights.prime X) r i =
      coeffAt X Y Z R D r i * log (nextD X Y Z R D r i) * log (↑(r.1*nextM X Y Z R D r i):ℝ) := by
  by_cases hv : valid X Y Z R D r i
  · rw [coeffAt,if_pos hv]
    have h := PairCoefficient.prime_weight hr hv
    rw [term,amp,PairCoefficient.plain,ArithmeticFunction.vonMangoldt_apply_prime hv.1] at h
    rw [term,amp,SplitWeights.prime,if_pos (show good X (nextM X Y Z R D r i) from hv),h,Paper7Cut.weight]
    ring
  rw [term,amp,SplitWeights.prime,if_neg (show ¬good X (nextM X Y Z R D r i) from hv),coeffAt,if_neg hv]
  ring

theorem exact_sum {X : ℕ} (hx : Even X) (Y Z R D : ℕ) :
    SplitLines.sum X Y Z R D =
      ∑ a ∈ LagIndex.nodes X Y Z R D, amount X Y Z R D a *
        log (first X Y Z R D a) * log (second X Y Z R D a) := by
  rw [SplitLines.identity hx,← ReverseLift.original,actual,LineSequence.identity,
    LagIndex.nodes,sum_sigma]
  exact sum_congr rfl fun r hr => sum_congr rfl fun i _ => entry hr R i

end

#print axioms bounded
#print axioms limits
#print axioms actual
#print axioms entry
#print axioms exact_sum
end GoldbachZfcReduction.PairPure
