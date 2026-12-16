import PairSingle
import PairDomain

set_option autoImplicit false
namespace GoldbachZfcReduction.PairOne
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment PairCoefficient PairDomain SplitScale RoughLevels Paper7Point
open scoped Classical

def tally (X Y Z R D G t : ℕ) : ℤ :=
  ∑ s ∈ space X Y Z R D 0 G,
    if PairDomain.m X Y Z R D s ≤ t then PairDomain.sign X Y Z R D s else 0

theorem identity {X : ℕ} (hx : Even X) (Y Z R D G t : ℕ) :
    PairEnergy.cross X Y Z R D G (PairPrefix.truncated X Y Z R D t) =
      (tally X Y Z R D G t : ℝ) := by
  rw [PairEnergy.cross,tally,Int.cast_sum,space,sum_sigma]
  refine sum_congr rfl fun r hr => ?_
  rw [LagShift.kept,mul_sum,sum_sigma]
  refine sum_congr rfl fun h hh => ?_
  rw [LagShift.slice,mul_sum,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have he := PairDomain.select (G:=G) hx hr (mem_Ioc.mp hh).1 hi
  by_cases hl : live X Y Z R D G r h i
  · have hb := he.mpr hl
    rw [if_pos hb.1,if_pos hl]
    have hm : r.1*nextM X Y Z R D r (i+h) ≤ r.1*nextM X Y Z R D r i := by
      apply Nat.mul_le_mul_left
      have ht := (LineExact.determinant hr hi).2.1
      omega
    simp only [PairDomain.m,PairDomain.sign,d,e,PairPrefix.truncated,PairPure.coeffAt,
      if_pos hl.1,if_pos hl.2.1,wt]
    by_cases ht : r.1*nextM X Y Z R D r i ≤ t
    · simp only [if_pos ht,if_pos (hm.trans ht),Int.cast_mul,Int.cast_natCast]
      ring
    simp [ht]
  rw [if_neg hl]
  by_cases hv : valid X Y Z R D r i
  · by_cases hw : valid X Y Z R D r (i+h)
    · have ht : ¬ LagTrim.test X Y Z R D G r h i := fun h => hl (he.mp ⟨h,hv,hw⟩)
      simp [ht]
    simp [PairPrefix.truncated,PairPure.coeffAt,hw]
  simp [PairPrefix.truncated,PairPure.coeffAt,hv]

def count (X : ℕ) (ε : ℝ) (t : ℕ) : ℤ :=
  tally X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) (LagTail.limitG X) t

def test (ε : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, ∀ t ≤ X, (log X)^5 * (count X ε t:ℝ) ≤ c*(X:ℝ)^2

theorem transfer {ε : ℝ} (h : test ε) : PairSingle.test ε := by
  intro c hc
  have hh := h c hc
  rw [evens,Filter.eventually_inf_principal] at hh ⊢
  filter_upwards [hh] with X hX
  intro hx t ht
  simp only [PairSingle.F,identity hx]
  exact hX hx t ht

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → test ε) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply PairSingle.sufficient hd
  exact fun ε h0 h1 => transfer (h ε h0 h1)

end

#print axioms identity
#print axioms transfer
#print axioms sufficient
end GoldbachZfcReduction.PairOne
