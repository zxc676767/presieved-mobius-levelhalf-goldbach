import SplitRows
import ProductProgression

set_option autoImplicit false
namespace GoldbachZfcReduction.SplitLines
noncomputable section
open Finset Real DualPairs ShiftFibres RoughTail WeightedPan Paper7Cut
open ProductFlip ProductLine ProductOrigin Paper7PrimeRows
open SplitRows (cross core mixed central)
open scoped Classical

def keep (X Z R p m : ℕ) := central X R ⟨p,m⟩ ∧ p ≤ Z ∧ Z < m
def test (X Z R p m : ℕ) := if keep X Z R p m then log (p*m:ℕ) else 0

def slots (X Y Z R D e p : ℕ) :=
  (indices X Y D e p).filter fun j => keep X Z R p (atIndex X Y e p j)

def charge (X Y e p j : ℕ) :=
  weight (d X p e (first X Y e p)-2*p*j) * log (p*atIndex X Y e p j:ℕ)

def sum (X Y Z R D : ℕ) :=
  ∑ e ∈ Icc 1 (dual X D), ∑ p ∈ (active X Y).filter (fun p => p ≤ Z),
    ∑ j ∈ slots X Y Z R D e p, charge X Y e p j

variable {X Y Z R D e p m : ℕ}

theorem toRows (X Y Z R D : ℕ) :
    mixed X Y Z R D = ∑ p ∈ active X Y, ∑ m ∈ ProductRows.slice X Y p,
      highPart (X-p*m) D * test X Z R p m := by
  rw [mixed,cross,core,filter_filter,sum_filter,rows,sum_sigma]
  refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
  simp only [test,keep,index,mul_ite,mul_zero]

theorem cell_test (he : 0 < e) (hp : p ∈ active X Y) (hm : m ∈ ProductRows.slice X Y p)
    (Z R D : ℕ) :
    (if e ∣ X-p*m ∧ p*m+e*(D+1) ≤ X ∧ Squarefree ((X-p*m)/e)
      then weight ((X-p*m)/e) * test X Z R p m else 0) = cell (X-p*m) e D * test X Z R p m := by
  have hx := (PowerLift.extent hp (mem_filter.mp hm).1).1.trans (Nat.sub_le X 2)
  have hh : D < (X-p*m)/e ↔ p*m+e*(D+1) ≤ X := by
    rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le he,mul_comm (D+1)]
    omega
  by_cases hs : Squarefree ((X-p*m)/e)
  · by_cases hd : e ∣ X-p*m
    · simp only [hd,hs,cell,hh,if_true,and_true,true_and,ite_mul,zero_mul]
    simp [hd,cell]
  simp [hs,cell,weight,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem dualize (X Y Z R D : ℕ) :
    mixed X Y Z R D = ∑ e ∈ Icc 1 (dual X D), ∑ p ∈ active X Y,
      ∑ m ∈ support X Y e p D, weight ((X-p*m)/e) * test X Z R p m := by
  rw [toRows]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp only [ProductFlip.support,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_congr rfl (fun e he => cell_test (mem_Icc.mp he).1 hp hm Z R D),← sum_mul]
  have hv := PowerLift.extent hp (mem_filter.mp hm).1
  have hx : 0 < X-p*m := by omega
  rw [Paper7Cut.swap _ _ _ hx,WeightedPan.row_cut hx (by omega),
    RoughTail.split hx D,add_sub_cancel_left]

theorem one (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y) (Z R D : ℕ) :
    (∑ m ∈ support X Y e p D, weight ((X-p*m)/e) * test X Z R p m) =
    ∑ j ∈ slots X Y Z R D e p, charge X Y e p j := by
  rw [← ProductOrigin.enumerate hx he hp D,sum_image (inject X Y p he).injOn,slots,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hr := ProductOrigin.reverse he (mem_filter.mp hj).2
  rw [test,mul_ite,mul_zero,charge,← hr]
  rfl

theorem identity (hx : Even X) (Y Z R D : ℕ) :
    sum X Y Z R D = mixed X Y Z R D := by
  rw [sum,dualize]
  refine sum_congr rfl fun e he => ?_
  rw [sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p ≤ Z
  · rw [if_pos h,one hx (mem_Icc.mp he).1 hp]
  simp [h,test,keep]

end

#print axioms toRows
#print axioms cell_test
#print axioms dualize
#print axioms one
#print axioms identity
end GoldbachZfcReduction.SplitLines
