import LineWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.LineFlip
noncomputable section
open Finset Real Filter LineWindow ReverseRange ReverseLift RoughTail Paper7Cut WeightedPan PowerLengths Paper7PrimeRows
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def primes (X Y Z : ℕ) := (outer X Y Z).filter fun p => Y < stop X p
def rows (X Y Z D : ℕ) := ((primes X Y Z) ×ˢ Icc 1 (dual X D)).filter
  fun r : ℕ × ℕ => r.2.Coprime r.1

def base (X Y Z R D p b : ℕ) := cells X p b (lower Y Z R p) (upper X R p) D
def amp (p : ℕ) (f : ℕ → ℝ) (m d : ℕ) := log p * (slope p m * weight d * f m)

variable {X Y Z R D p b m : ℕ}

theorem subset (X Y Z : ℕ) : primes X Y Z ⊆ active X Y := by
  intro p h
  obtain ⟨hp,hm⟩ := mem_filter.mp h
  obtain ⟨h1,h2,_⟩ := prime hp
  have hd : p ≤ (X-2)/(Y+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le h1.pos).mp hm)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2,hd⟩,(mem_filter.mp hp).2.1⟩

theorem data {r : ℕ × ℕ} (hr : r ∈ rows X Y Z D) :
    r.1 ∈ outer X Y Z ∧ r.2 ∈ Icc 1 (dual X D) ∧ r.2.Coprime r.1 := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hr
  obtain ⟨hp,hb⟩ := mem_product.mp hh
  exact ⟨(mem_filter.mp hp).1,hb,hc⟩

theorem co (hp : p ∈ outer X Y Z) {d : ℕ} (he : p*m+b*d = X) : b.Coprime p := by
  have hg := (mem_filter.mp hp).2.1
  refine (hg.1.coprime_iff_not_dvd.mpr (fun h => hg.2 ?_)).symm
  rw [← he]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)

theorem complement (hp : p ∈ outer X Y Z) (hm : m ∈ Ioc (lower Y Z R p) (upper X R p))
    (D : ℕ) : highPart (X-p*m) D = ∑ b ∈ Icc 1 (dual X D), cell (X-p*m) b D := by
  obtain ⟨h1,_,_,_⟩ := prime hp
  have ht := (mem_Ioc.mp hm).2
  have hl := (mem_Ioc.mp hm).1
  have hd : p*m ≤ X-2 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le h1.pos).mp (ht.trans (min_le_left _ _))
  have hn : 2 ≤ p*m := h1.two_le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h0 : 0 < X-p*m := by omega
  rw [swap _ _ _ h0,row_cut h0 (by omega),RoughTail.split h0 D,add_sub_cancel_left]

theorem column (hp : p ∈ outer X Y Z) (hb : 0 < b) (R D : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ base X Y Z R D p b, amp p f (mate X p b d) d) =
      ∑ m ∈ Ioc (lower Y Z R p) (upper X R p),
        log p * (slope p m * cell (X-p*m) b D * f m) := by
  rw [base,sum_eq (prime hp).1.pos hb (amp p f),sum_filter]
  refine sum_congr rfl fun m _ => ?_
  unfold valid amp cell
  by_cases h : b ∣ X-p*m <;> by_cases g : D < (X-p*m)/b <;> simp [h,g]

theorem identity (X Y Z R D : ℕ) (f : ℕ → ℝ) :
    form X Y Z R D f =
    ∑ r ∈ rows X Y Z D, ∑ d ∈ base X Y Z R D r.1 r.2, amp r.1 f (mate X r.1 r.2 d) d := by
  rw [rows, sum_filter,sum_product,form]
  rw [← sum_subset (f:=fun p : ℕ => log p * ∑ m ∈ Ioc (lower Y Z R p) (upper X R p),
    slope p m * highPart (X-p*m) D * f m) (filter_subset (fun p => Y < stop X p) (outer X Y Z)) (by
      intro p hp hn
      have ht : stop X p ≤ Y := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      have he : upper X R p ≤ lower Y Z R p :=
        (min_le_left _ _).trans (ht.trans ((le_max_left _ _).trans (le_max_left _ _)))
      dsimp only
      rw [Ioc_eq_empty_of_le he,sum_empty,mul_zero])]
  refine sum_congr rfl fun p hh => ?_
  have hp := (mem_filter.mp hh).1
  simp only [mul_sum]
  calc
    _ = ∑ m ∈ Ioc (lower Y Z R p) (upper X R p), ∑ b ∈ Icc 1 (dual X D),
        log p * (slope p m * cell (X-p*m) b D * f m) := by
      refine sum_congr rfl fun m hm => ?_
      rw [complement hp hm D,mul_sum,sum_mul,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b hb => ?_
      rw [← column hp (mem_Icc.mp hb).1 R D f]
      by_cases hc : b.Coprime p
      · exact (if_pos hc).symm
      rw [if_neg hc]
      exact sum_eq_zero fun d hd => False.elim (hc (co hp
        (onLine (prime hp).1.pos (mem_Icc.mp hb).1 hd).2.2))

end

#print axioms subset
#print axioms data
#print axioms co
#print axioms complement
#print axioms column
#print axioms identity
end GoldbachZfcReduction.LineFlip
