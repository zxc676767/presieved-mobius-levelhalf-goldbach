import PairGrid

set_option autoImplicit false
namespace GoldbachZfcReduction.TriRow
noncomputable section
open Finset Real Filter LineFlip LineSequence ReverseRange RoughThin
open scoped Classical

open ArithmeticFunction (moebius)

def mates (X Y Z R p t : ℕ) : Finset ℕ :=
  (Ioc (lower Y Z R p) (upper X R p)).filter fun m => good X m ∧ p*m ≤ t

def atom (X D p b m : ℕ) : ℤ :=
  if LineWindow.valid X p b m D then -moebius ((X-p*m)/b) else 0

variable {X Y Z R D p b m t : ℕ}

theorem range_info (hp : p ∈ LineFlip.primes X Y Z) (hm : m ∈ mates X Y Z R p t) :
    good X m ∧ p < m ∧ R < p*m ∧ 2 ≤ p*m ∧ p*m ≤ X-2 ∧ R < X-p*m ∧ p*m ≤ t := by
  obtain ⟨hi,hg,ht⟩ := mem_filter.mp hm
  obtain ⟨h1,_,hz,_⟩ := prime (mem_filter.mp hp).1
  obtain ⟨hu,hl,_,hz'⟩ := (membership h1.pos hz).mp hi
  have ha := (mem_Ioc.mp hu).2
  have hh : 2 ≤ p*m := h1.two_le.trans (Nat.le_mul_of_pos_right _ hg.1.pos)
  have he : p*m ≤ X-2 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le h1.pos).mp ha
  exact ⟨hg,hz.trans_lt hz',hl.1,hh,he,hl.2,ht⟩

theorem project (hr : (p,b) ∈ rows X Y Z D) (R t : ℕ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ i ∈ range (size X Y Z R D (p,b)), g (PairPrefix.truncated X Y Z R D t (p,b) i)) =
      ∑ m ∈ mates X Y Z R p t, g (atom X D p b m:ℝ) := by
  have hp := (prime (data hr).1).1.pos
  have hb : 0 < b := (mem_Icc.mp (data hr).2.1).1
  let f (m d : ℕ) := g (if p*m ≤ t then
    (if good X m then -(moebius d:ℝ) else 0) else 0)
  calc
    _ = ∑ d ∈ base X Y Z R D p b, f (LineWindow.mate X p b d) d := by
      rw [enumerate hr R,nextD,sum_image (LineOrigin.inject hp X b
        (LineSequence.left X Y Z R D (p,b))).injOn]
      rfl
    _ = _ := by
      rw [base,LineWindow.sum_eq hp hb f,mates,sum_filter,sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases hv : LineWindow.valid X p b n D <;> by_cases hc : good X n <;>
        by_cases ht : p*n ≤ t <;> simp [atom,hv,hc,ht,hg,f]

end

#print axioms range_info
#print axioms project
end GoldbachZfcReduction.TriRow
