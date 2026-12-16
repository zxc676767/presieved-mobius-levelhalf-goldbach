import PairCut

set_option autoImplicit false
namespace GoldbachZfcReduction.PairDomain
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment PairCoefficient
open scoped Classical

open ArithmeticFunction (moebius)

abbrev Node := Σ _r : ℕ × ℕ, Σ _h : ℕ, ℕ

def live (X Y Z R D G : ℕ) (r : ℕ × ℕ) (h i : ℕ) : Prop :=
  valid X Y Z R D r i ∧ valid X Y Z R D r (i+h) ∧
  r.2.Coprime X ∧ Odd r.2 ∧ Even h ∧ size X Y Z R D r < h*G ∧
  (nextD X Y Z R D r i).gcd h ≤ G

def space (X Y Z R D J G : ℕ) : Finset Node :=
  (rows X Y Z D).sigma fun r =>
    (Ioc J (size X Y Z R D r)).sigma fun h =>
      (range (size X Y Z R D r-h)).filter (live X Y Z R D G r h)

def d (X Y Z R D : ℕ) (s : Node) := nextD X Y Z R D s.1 s.2.2
def e (X Y Z R D : ℕ) (s : Node) := nextD X Y Z R D s.1 (s.2.2+s.2.1)
def m (X Y Z R D : ℕ) (s : Node) := s.1.1 * nextM X Y Z R D s.1 s.2.2
def n (X Y Z R D : ℕ) (s : Node) := s.1.1 * nextM X Y Z R D s.1 (s.2.2+s.2.1)
def sign (X Y Z R D : ℕ) (s : Node) : ℤ :=
  (↑(s.1.1*s.1.2):ℤ) * moebius (d X Y Z R D s) * moebius (e X Y Z R D s)

variable {X Y Z R D J G i h : ℕ} {r : ℕ × ℕ}

theorem select (hx : Even X) (hr : r ∈ rows X Y Z D) (hh : 0 < h)
    (hi : i ∈ range (size X Y Z R D r-h)) :
    PairCut.restrict X Y Z R D G r h i ↔ live X Y Z R D G r h i := by
  constructor
  · rintro ⟨⟨ha,hb,_⟩,hv,hw⟩
    obtain ⟨hc,ho,_,_,he,_⟩ := PairCoefficient.support hx hr hh hi hv hw
    exact ⟨hv,hw,hc,ho,he,ha,hb⟩
  · rintro ⟨hv,hw,_,_,_,ha,hb⟩
    obtain ⟨_,_,_,_,_,_,hc⟩ := PairCoefficient.support hx hr hh hi hv hw
    have ht := (LagBlock.admissible hr (mem_range.mp hi)).1
    have hg := Nat.gcd_pos_of_pos_left h ht
    exact ⟨⟨ha,hb,hc.gcd_eq_one.trans_le (le_trans hg hb)⟩,hv,hw⟩

theorem limits {s : Node} (hs : s ∈ space X Y Z R D J G) :
    d X Y Z R D s ≤ X ∧ e X Y Z R D s ≤ X ∧
    m X Y Z R D s ≤ X ∧ n X Y Z R D s ≤ X := by
  obtain ⟨hr,hh⟩ := mem_sigma.mp hs
  have hi := mem_range.mp (mem_filter.mp (mem_sigma.mp hh).2).1
  have hb : 0 < s.1.2 := (mem_Icc.mp (data hr).2.1).1
  have ht (i : ℕ) (hi : i < size X Y Z R D s.1) :
      nextD X Y Z R D s.1 i ≤ X ∧ s.1.1 * nextM X Y Z R D s.1 i ≤ X := by
    have he := (spec hr hi).2.2
    exact ⟨(Nat.le_mul_of_pos_left _ hb).trans (by omega : s.1.2 * nextD X Y Z R D s.1 i ≤ X),
      by omega⟩
  have h1 := ht s.2.2 (by omega)
  have h2 := ht (s.2.2+s.2.1) (by omega)
  exact ⟨h1.1,h2.1,h1.2,h2.2⟩

def weighted (X Y Z R D : ℕ) (s : Node) : ℝ :=
  (sign X Y Z R D s:ℝ) * log (d X Y Z R D s) * log (e X Y Z R D s) *
    log (m X Y Z R D s) * log (n X Y Z R D s)

theorem entry (hr : r ∈ rows X Y Z D) (hv : live X Y Z R D G r h i) :
    weighted X Y Z R D ⟨r,h,i⟩ =
      wt r * (term X Y Z R D (err 1) r i * term X Y Z R D (err 1) r (i+h)) := by
  rw [prime_weight hr hv.1,prime_weight hr hv.2.1]
  simp only [weighted,sign,d,e,m,n,wt,Paper7Cut.weight,Int.cast_mul,Int.cast_natCast]
  ring

theorem identity (hx : Even X) (Y Z R D J G : ℕ) :
    PairCut.corr X Y Z R D J G =
      ∑ s ∈ space X Y Z R D J G, weighted X Y Z R D s := by
  rw [PairCut.corr,space,sum_sigma]
  refine sum_congr rfl fun r hr => ?_
  rw [LagShift.kept,mul_sum,sum_sigma]
  refine sum_congr rfl fun h hh => ?_
  rw [LagShift.slice,mul_sum,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [select hx hr (Nat.zero_lt_of_lt (mem_Ioc.mp hh).1) hi]
  by_cases hv : live X Y Z R D G r h i
  · rw [if_pos hv,if_pos hv]
    exact (entry hr hv).symm
  rw [if_neg hv,if_neg hv,mul_zero]

end

#print axioms select
#print axioms limits
#print axioms entry
#print axioms identity
end GoldbachZfcReduction.PairDomain
