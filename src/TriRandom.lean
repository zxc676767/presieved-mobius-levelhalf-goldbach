import TriCut

set_option autoImplicit false
namespace GoldbachZfcReduction.TriRandom
noncomputable section
open Finset Real Filter LineFlip TriRow TriCut
open scoped Classical

def paint (s : Finset ℕ) : Colour := fun _ a => if a ∈ s then -1 else 1

def palette (X : ℕ) := (range (X+1)).powerset

theorem valid (s : Finset ℕ) : proper (paint s) := by
  intro p a
  simp only [paint]
  split <;> norm_num

theorem average {X A B : ℕ} (ha : A ≤ X) (hab : A ≠ B) (p : ℕ) :
    ∑ s ∈ palette X, twist (paint s) p A * twist (paint s) p B = 0 := by
  have hs : A ∈ range (X+1) := mem_range.mpr (by omega)
  unfold palette
  rw [← insert_erase hs]
  rw [sum_powerset_insert (not_mem_erase A (range (X+1))),← sum_add_distrib]
  refine sum_eq_zero fun s ht => ?_
  have hn : A ∉ s := not_mem_mono (mem_powerset.mp ht) (not_mem_erase _ _)
  simp only [twist,paint,mem_insert,hn,Ne.symm hab,if_false,if_true,false_or,
    true_or,or_false]
  ring

theorem distinct {X Y Z R p m n t : ℕ} (hp : p ∈ primes X Y Z)
    (hm : m ∈ mates X Y Z R p t) (hn : n < m) :
    X-p*m ≠ X-p*n := by
  have ht := (range_info hp hm).2.2.2.2.2.1
  have hu := Nat.mul_lt_mul_of_pos_left hn (ReverseRange.prime (mem_filter.mp hp).1).1.pos
  omega

theorem zero (X Y Z R D t : ℕ) :
    ∑ s ∈ palette X, balance X Y Z R D t (paint s) = 0 := by
  simp_rw [fun s => TriCut.identity (valid s) X Y Z R D t]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  rw [sum_comm]
  refine sum_eq_zero fun m hm => ?_
  rw [sum_comm]
  refine sum_eq_zero fun n _ => ?_
  by_cases hh : n < m
  · simp only [if_pos hh,← mul_sum,average (Nat.sub_le X _) (distinct hp hm hh),mul_zero]
  simp [hh]

theorem nonempty (X : ℕ) : (palette X).Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩

theorem witness (X Y Z R D t : ℕ) :
    ∃ s ∈ palette X, balance X Y Z R D t (paint s) ≤ 0 := by
  by_contra! hn
  exact (sum_pos hn (nonempty X)).ne' (zero ..)

end

#print axioms valid
#print axioms average
#print axioms distinct
#print axioms zero
#print axioms nonempty
#print axioms witness
end GoldbachZfcReduction.TriRandom
