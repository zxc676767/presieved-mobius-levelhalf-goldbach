import TriRandom
import TriTest

set_option autoImplicit false
namespace GoldbachZfcReduction.TriBest
noncomputable section
open Finset Real Filter TriCut TriRandom SplitScale RoughLevels
open scoped Classical

def W (X : ℕ) (δ : ℝ) (t : ℕ) :=
  allMass X (CollarPower.cut X δ) (pivot X) (edge X) (limit X 1) t

def C (X : ℕ) (δ : ℝ) (t : ℕ) (f : Colour) :=
  cut X (CollarPower.cut X δ) (pivot X) (edge X) (limit X 1) t f

def best (X : ℕ) (δ : ℝ) (t : ℕ) :=
  (palette X).sup fun s => C X δ t (paint s)

theorem benchmark (X : ℕ) (δ : ℝ) (t : ℕ) :
    W X δ t ≤ 2*best X δ t := by
  obtain ⟨s,hs,h⟩ := witness X (CollarPower.cut X δ) (pivot X) (edge X) (limit X 1) t
  have he : (W X δ t:ℤ) - 2*(C X δ t (paint s):ℤ) ≤ 0 := h
  refine le_trans (b:=2*C X δ t (paint s)) (by omega) ?_
  exact Nat.mul_le_mul_left _ (le_sup (f:=fun s => C X δ t (paint s)) hs)

theorem includes (X : ℕ) (δ : ℝ) (t : ℕ) :
    C X δ t chosen ≤ best X δ t := by
  let s := (range (X+1)).filter (fun a => TriParity.liou a = -1)
  have hs : s ∈ palette X := mem_powerset.mpr (filter_subset _ _)
  have he (a p : ℕ) (ha : a ≤ X) : paint s p a = chosen p a := by
    have hu := eq_or_eq_neg_of_abs_eq ((TriParity.unit a).trans abs_one.symm)
    rcases hu with h|h <;> simp [paint,chosen,s,h,show a < X+1 by omega]
  refine le_trans (le_of_eq ?_) (le_sup (f:=fun s => C X δ t (paint s)) hs)
  unfold C cut
  refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  simp only [he _ p (Nat.sub_le X _)]

theorem attained (X : ℕ) (δ : ℝ) (t : ℕ) :
    ∃ s ∈ palette X, best X δ t = C X δ t (paint s) :=
  Finset.exists_mem_eq_sup (palette X) (nonempty X) (fun s => C X δ t (paint s))

theorem identity (X : ℕ) (δ : ℝ) (t : ℕ) :
    TriTest.count X δ t = (W X δ t:ℤ) - 2*(C X δ t chosen:ℤ) := by
  rw [TriTest.count,← exact_sum]
  rfl

end

#print axioms benchmark
#print axioms includes
#print axioms attained
#print axioms identity
end GoldbachZfcReduction.TriBest
