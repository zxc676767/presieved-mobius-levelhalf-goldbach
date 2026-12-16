import RootProducts

set_option autoImplicit false
namespace GoldbachZfcReduction.RootPrefix
noncomputable section
open Finset Real Filter TriRow LineFlip RootProducts TriCollapse WeightedPan
open scoped Classical

open ArithmeticFunction (moebius)

def term (X D b n : ℕ) : ℝ := if b ∣ X-n ∧ D < (X-n)/b then
  -(moebius ((X-n)/b):ℝ) else 0

variable {X Y Z R p m : ℕ}

theorem full (hp : p ∈ primes X Y Z) (hm : m ∈ mates X Y Z R p X) (D u : ℕ) :
    (∑ b ∈ boxes X D p, if u < b then (atom X D p b m:ℝ) else 0) =
      ∑ b ∈ Ioc u (dual X D), term X D b (p*m) := by
  rw [← sum_filter]
  have hs : ((boxes X D p).filter fun b => u < b) ⊆ Ioc u (dual X D) := by
    intro b hb
    exact mem_Ioc.mpr ⟨(mem_filter.mp hb).2,
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).2⟩
  refine Eq.trans ?_ (sum_subset (f:=fun b => term X D b (p*m)) hs ?_)
  · refine sum_congr rfl fun b _ => ?_
    by_cases hv : b ∣ X-p*m ∧ D < (X-p*m)/b <;> simp [atom,LineWindow.valid,term,hv]
  · intro b hb h
    unfold term
    exact if_neg fun hv => h (mem_filter.mpr ⟨inside hp hm hv.1 hv.2,(mem_Ioc.mp hb).1⟩)

theorem cut (X Y Z p R t : ℕ) (ht : t ≤ X) :
    mates X Y Z R p t = (mates X Y Z R p X).filter (fun m => p*m ≤ t) := by
  ext m
  simp only [mates,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans ht⟩,h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩

theorem identity (X Y Z R D u t : ℕ) (ht : t ≤ X) :
    PairPrefix.sum X Y Z R D u t =
      ∑ b ∈ Ioc u (dual X D), ∑ n ∈ products X Y Z R,
        if n ≤ t then term X D b n else 0 := by
  rw [PairPrefix.row_sum,TriSum.separate]
  conv_rhs => rw [sum_comm,RootProducts.collect]
  refine sum_congr rfl fun p hp => ?_
  have h (b : ℕ) (hb : b ∈ boxes X D p) :
      (if u < b then ∑ i ∈ range (LineSequence.size X Y Z R D (p,b)),
        PairPrefix.truncated X Y Z R D t (p,b) i else 0) =
      ∑ m ∈ mates X Y Z R p t, if u < b then (atom X D p b m:ℝ) else 0 := by
    have hr : (p,b) ∈ rows X Y Z D :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hp,(mem_filter.mp hb).1⟩,(mem_filter.mp hb).2⟩
    by_cases hu : u < b
    · simp only [if_pos hu]
      exact project hr R t (fun z => z) rfl
    simp [hu]
  refine Eq.trans (sum_congr rfl h) ?_
  rw [sum_comm,cut X Y Z p R t ht,sum_filter]
  refine sum_congr rfl fun m hm => ?_
  by_cases hv : p*m ≤ t
  · simp only [if_pos hv]
    exact full hp hm D u
  simp [hv]

end

#print axioms full
#print axioms cut
#print axioms identity
end GoldbachZfcReduction.RootPrefix
