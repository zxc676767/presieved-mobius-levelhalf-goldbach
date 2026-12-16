import TriParity
import TriSum

set_option autoImplicit false
namespace GoldbachZfcReduction.TriCut
noncomputable section
open Finset Real Filter TriParity TriSum TriFactor TriRow LineFlip
open scoped Classical

abbrev Colour := ℕ → ℕ → ℤ

def chosen : Colour := fun _ a => liou a

def proper (f : Colour) : Prop := ∀ p a, |f p a| = 1

def allMass (X Y Z R D t : ℕ) : ℕ :=
  ∑ p ∈ primes X Y Z, ∑ m ∈ mates X Y Z R p t, ∑ n ∈ mates X Y Z R p t,
    if n < m then p * amplitude D (X-p*m) (X-p*n) else 0

def cut (X Y Z R D t : ℕ) (f : Colour) : ℕ :=
  ∑ p ∈ primes X Y Z, ∑ m ∈ mates X Y Z R p t, ∑ n ∈ mates X Y Z R p t,
    if n < m ∧ f p (X-p*m) ≠ f p (X-p*n) then p * amplitude D (X-p*m) (X-p*n) else 0

def balance (X Y Z R D t : ℕ) (f : Colour) : ℤ :=
  (allMass X Y Z R D t:ℤ) - 2*(cut X Y Z R D t f:ℤ)

def twist (f : Colour) (p a : ℕ) : ℤ := liou a * f p a

theorem standard : proper chosen := fun _ _ => unit _

theorem size_twist {f : Colour} (hf : proper f) (p a : ℕ) : |twist f p a| = 1 := by
  rw [twist,abs_mul,unit,hf,one_mul]

theorem label {a b : ℤ} (ha : |a| = 1) (hb : |b| = 1) (w : ℕ) :
    (w:ℤ)-2*(↑(if a ≠ b then w else 0):ℤ) = a*b*(w:ℤ) := by
  have h1 : a = 1 ∨ a = -1 := eq_or_eq_neg_of_abs_eq (ha.trans abs_one.symm)
  have h2 : b = 1 ∨ b = -1 := eq_or_eq_neg_of_abs_eq (hb.trans abs_one.symm)
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> norm_num <;> ring

theorem entry {f : Colour} (hf : proper f) {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (D p : ℕ) :
    (↑(p*amplitude D A B):ℤ)-2*(↑(if f p A ≠ f p B then p*amplitude D A B else 0):ℤ) =
      p*signed D A B*(twist f p A * twist f p B) := by
  have hu (n) : liou n * liou n = 1 := by rw [← sq,← sq_abs,unit,one_pow]
  rw [label (hf p A) (hf p B),endpoint ha hb,Nat.cast_mul,twist,twist]
  calc
    _ = (p:ℤ) * (liou A * liou A) * (liou B * liou B) *
        (amplitude D A B:ℤ) * (f p A*f p B) := by rw [hu,hu];ring
    _ = _ := by ring

theorem identity {f : Colour} (hf : proper f) (X Y Z R D t : ℕ) :
    balance X Y Z R D t f =
      ∑ p ∈ primes X Y Z, ∑ m ∈ mates X Y Z R p t, ∑ n ∈ mates X Y Z R p t,
        if n < m then (p:ℤ) * signed D (X-p*m) (X-p*n) *
          (twist f p (X-p*m) * twist f p (X-p*n)) else 0 := by
  simp only [balance,allMass,cut,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  by_cases h : n < m
  · simp only [h,true_and,if_true]
    exact entry hf (Nat.zero_lt_of_lt (range_info hp hm).2.2.2.2.2.1)
      (Nat.zero_lt_of_lt (range_info hp hn).2.2.2.2.2.1) D p
  simp [h]

theorem untwist (p a : ℕ) : twist chosen p a = 1 := by
  rw [twist,chosen,← sq,← sq_abs,unit,one_pow]

theorem exact_sum (X Y Z R D t : ℕ) :
    balance X Y Z R D t chosen = triples X Y Z R D t := by
  simp only [identity standard,untwist,mul_one,triples]

end

#print axioms standard
#print axioms size_twist
#print axioms label
#print axioms entry
#print axioms identity
#print axioms untwist
#print axioms exact_sum
end GoldbachZfcReduction.TriCut
