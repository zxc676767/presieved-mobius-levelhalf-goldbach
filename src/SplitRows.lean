import ProductGrid
import ProductPoint

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitRows
noncomputable section
open Finset Real DualPairs ShiftFibres ShiftWave RoughTail
open scoped Classical

def central (X R : ℕ) (z : Pair) := R < index z ∧ R < X-index z
def core (X Y R : ℕ) := (rows X Y).filter (central X R)
def cross (X Y Z R : ℕ) := (core X Y R).filter (fun z => z.1 ≤ Z ∧ Z < z.2)
def swap (z : Pair) : Pair := ⟨z.2,z.1⟩
def mixed (X Y Z R D : ℕ) :=
  ∑ z ∈ cross X Y Z R, highPart (X-index z) D * log (index z)

variable {X Y Z R D : ℕ} {z : Pair}

theorem pairs (X Y D : ℕ) :
    ProductLow.tail X Y D = ∑ z ∈ rows X Y, atom D z X := by
  rw [rows,sum_sigma]
  simp only [ProductLow.tail,RoughPrimeSum.pure,RoughThin.primes,atom,index,mul_comm]

theorem symmetry (X Y R : ℕ) (z : Pair) : swap z ∈ core X Y R ↔ z ∈ core X Y R := by
  simp only [core,mem_filter,mem_rows,swap,central,index,mul_comm]
  tauto

theorem nested (hy : Y ≤ Z) (X R : ℕ) :
    core X Z R = (core X Y R).filter fun z => Z < z.1 ∧ Z < z.2 := by
  ext z
  simp only [core,mem_filter,mem_rows]
  exact ⟨fun h => ⟨⟨⟨hy.trans_lt h.1.1,hy.trans_lt h.1.2.1,h.1.2.2⟩,h.2⟩,h.1.1,h.1.2.1⟩,
    fun h => ⟨⟨h.2.1,h.2.2,h.1.1.2.2⟩,h.1.2⟩⟩

theorem exchange (X Y Z R D : ℕ) :
    ∑ z ∈ (core X Y R).filter (fun z => Z < z.1 ∧ z.2 ≤ Z), atom D z X =
      ∑ z ∈ cross X Y Z R, atom D (swap z) X := by
  refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h,h1,h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(symmetry X Y R z).mpr h,h2,h1⟩
  intro z hz
  obtain ⟨h,h1,h2⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(symmetry X Y R z).mpr h,h2,h1⟩

theorem symmetrize (hy : Y ≤ Z) (hr : Z^2 ≤ R) (X D : ℕ) :
    (∑ z ∈ core X Y R, atom D z X) - (∑ z ∈ core X Z R, atom D z X) =
      mixed X Y Z R D := by
  have hh : (∑ z ∈ core X Y R, atom D z X) - (∑ z ∈ core X Z R, atom D z X) =
      (∑ z ∈ cross X Y Z R, atom D z X) +
        ∑ z ∈ (core X Y R).filter (fun z => Z < z.1 ∧ z.2 ≤ Z), atom D z X := by
    rw [nested hy,cross,sum_filter,sum_filter,sum_filter,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    have he := (mem_filter.mp hz).2.1
    by_cases hp : Z < z.1
    · by_cases hm : Z < z.2
      · simp [hp,hm,not_le.mpr hp,not_le.mpr hm]
      simp [hp,hm,not_le.mpr hp,le_of_not_gt hm]
    have h1 := le_of_not_gt hp
    have h2 : Z < z.2 := by
      by_contra! h
      exact (not_le.mpr he) ((Nat.mul_le_mul h1 h).trans (by rwa [← sq]))
    simp [h1,h2,hp]
  rw [hh,exchange,← sum_add_distrib,mixed]
  refine sum_congr rfl fun z hz => ?_
  have h := (mem_rows z).mp (mem_filter.mp (mem_filter.mp hz).1).1
  have hp : (z.1:ℝ) ≠ 0 := by exact_mod_cast h.2.2.2.1.ne_zero
  have hm : (z.2:ℝ) ≠ 0 := by exact_mod_cast h.2.2.2.2.1.ne_zero
  simp only [atom,swap,index,Nat.cast_mul,log_mul hp hm,mul_comm z.2 z.1]
  ring

end

#print axioms pairs
#print axioms symmetry
#print axioms nested
#print axioms exchange
#print axioms symmetrize
end GoldbachZfcReduction.SplitRows
