import LineOrigin
import LineFlip

set_option autoImplicit false
namespace GoldbachZfcReduction.LineSequence
noncomputable section
open Finset Real Filter LineFlip LineWindow LineOrigin ReverseRange ReverseLift
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def left (X _Y _Z R D : ℕ) (r : ℕ × ℕ) := lo X r.1 r.2 (upper X R r.1) D
def right (X Y Z R : ℕ) (r : ℕ × ℕ) := hi X r.1 r.2 (lower Y Z R r.1)
def size (X Y Z R D : ℕ) (r : ℕ × ℕ) := len X r.1 r.2 (left X Y Z R D r) (right X Y Z R r)
def nextD (X Y Z R D : ℕ) (r : ℕ × ℕ) := point X r.1 r.2 (left X Y Z R D r)
def nextM (X Y Z R D : ℕ) (r : ℕ × ℕ) (j : ℕ) := mate X r.1 r.2 (nextD X Y Z R D r j)
def term (X Y Z R D : ℕ) (f : ℕ → ℝ) (r : ℕ × ℕ) (j : ℕ) :=
  amp r.1 f (nextM X Y Z R D r j) (nextD X Y Z R D r j)

variable {X Y Z R D j i : ℕ} {r : ℕ × ℕ}

theorem enumerate (hr : r ∈ rows X Y Z D) (R : ℕ) :
    base X Y Z R D r.1 r.2 =
      (range (size X Y Z R D r)).image (nextD X Y Z R D r) :=
  shape (prime (data hr).1).1.pos (data hr).2.2

theorem identity (X Y Z R D : ℕ) (f : ℕ → ℝ) :
    form X Y Z R D f =
      ∑ r ∈ rows X Y Z D, ∑ j ∈ range (size X Y Z R D r), term X Y Z R D f r j := by
  rw [LineFlip.identity]
  refine sum_congr rfl fun r hr => ?_
  rw [enumerate hr R,nextD,sum_image (inject (prime (data hr).1).1.pos X r.2
    (left X Y Z R D r)).injOn]
  rfl

theorem spec (hr : r ∈ rows X Y Z D) (hj : j < size X Y Z R D r) :
    D < nextD X Y Z R D r j ∧
    nextM X Y Z R D r j ∈ Ioc (lower Y Z R r.1) (upper X R r.1) ∧
    r.1*nextM X Y Z R D r j + r.2*nextD X Y Z R D r j = X := by
  have hd : nextD X Y Z R D r j ∈ base X Y Z R D r.1 r.2 := by
    rw [enumerate hr R]
    exact mem_image_of_mem _ (mem_range.mpr hj)
  exact onLine (prime (data hr).1).1.pos (mem_Icc.mp (data hr).2.1).1 hd

theorem step (hr : r ∈ rows X Y Z D) (hi : i ≤ j) (hj : j < size X Y Z R D r) :
    nextD X Y Z R D r j = nextD X Y Z R D r i + r.1*(j-i) ∧
    nextM X Y Z R D r i = nextM X Y Z R D r j + r.2*(j-i) := by
  have h : nextD X Y Z R D r j = nextD X Y Z R D r i + r.1*(j-i) := by
    unfold nextD point
    rw [add_assoc,← mul_add,Nat.add_sub_of_le hi]
  refine ⟨h,Nat.eq_of_mul_eq_mul_left (prime (data hr).1).1.pos ?_⟩
  have h1 := (spec hr (hi.trans_lt hj)).2.2
  have h2 := (spec hr hj).2.2
  rw [h,mul_add r.2,mul_left_comm r.2 r.1] at h2
  rw [mul_add]
  omega

theorem span (hr : r ∈ rows X Y Z D) (R : ℕ) :
    r.1*r.2*size X Y Z R D r ≤ X + r.1*r.2 := by
  cases hn : size X Y Z R D r with
  | zero => simp
  | succ k =>
    have ht := (spec hr (show k < size X Y Z R D r by omega)).2.2
    rw [nextD,point,mul_add r.2,mul_left_comm r.2 r.1,← mul_assoc r.1 r.2] at ht
    rw [Nat.mul_succ]
    omega

end

#print axioms enumerate
#print axioms identity
#print axioms spec
#print axioms step
#print axioms span
end GoldbachZfcReduction.LineSequence
