import TriCollapse
import TriOrder
import TriClose

set_option autoImplicit false
namespace GoldbachZfcReduction.TriSum
noncomputable section
open Finset Real Filter LineFlip LineMoment TriFactor TriRow TriOrder TriCollapse
open scoped Classical

def triples (X Y Z R D t : ℕ) : ℤ :=
  ∑ p ∈ primes X Y Z, ∑ m ∈ mates X Y Z R p t,
    ∑ n ∈ mates X Y Z R p t, if n < m then
      (p:ℤ) * signed D (X-p*m) (X-p*n) else 0

theorem separate (X Y Z D : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ r ∈ rows X Y Z D, f r =
      ∑ p ∈ primes X Y Z, ∑ b ∈ boxes X D p, f (p,b) := by
  rw [rows,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [boxes,sum_filter]

theorem exchange {X Y Z p : ℕ} (hp : p ∈ primes X Y Z) (R D t : ℕ) :
    (∑ b ∈ boxes X D p, wt (p,b) * lowerPairs (mates X Y Z R p t)
      (fun m => (atom X D p b m:ℝ))) =
    ∑ m ∈ mates X Y Z R p t, ∑ n ∈ mates X Y Z R p t,
      (↑(if n < m then (p:ℤ) * signed D (X-p*m) (X-p*n) else 0) : ℝ) := by
  simp only [lowerPairs,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hh : n < m
  · simp only [if_pos hh,← collect hp hm hh,Int.cast_mul,Int.cast_natCast,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [wt,Nat.cast_mul]
    ring
  simp [hh]

theorem identity (X Y Z R D t : ℕ) :
    TriClose.full X Y Z R D t = (triples X Y Z R D t:ℝ) := by
  rw [TriClose.full,TriFull.total,separate,triples]
  simp only [Int.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  refine Eq.trans ?_ (exchange hp R D t)
  refine sum_congr rfl fun b hb => ?_
  have hr : (p,b) ∈ rows X Y Z D :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_filter.mp hb).1⟩,(mem_filter.mp hb).2⟩
  rw [TriOrder.order hr]

end

#print axioms separate
#print axioms exchange
#print axioms identity
end GoldbachZfcReduction.TriSum
