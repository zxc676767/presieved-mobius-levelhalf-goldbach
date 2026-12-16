import PointGraph

set_option autoImplicit false
namespace GoldbachZfcReduction.PointCommon
noncomputable section
open Finset Real DualPairs ShiftFibres
open scoped Classical

abbrev Edge := Pair × Pair

def support (T : ℕ) := (domain T).filter fun z => index z < T
def touch (T d : ℕ) := (support T).filter fun z => d ∣ index z ∨ d ∣ T-index z
def common (T W : ℕ) := (Ioc W T).biUnion fun d => (touch T d) ×ˢ (touch T d)
def contaminated (T W : ℕ) :=
  (common T W ∪ (ShiftBad.bad T T ×ˢ domain T)) ∪ (domain T ×ˢ ShiftBad.bad T T)

variable {T d W : ℕ}

theorem occurs (hd : 0 < d) : ((touch T d).card:ℝ) ≤ 4*T/d := by
  let m := ShiftBad.mult T d
  have hm : (m.card:ℝ) ≤ (T:ℝ)/d := by
    have he := DivisorTail.multiples 0 T hd (fun _ => (1:ℝ))
    simp only [Nat.zero_div,zero_add,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
      Nat.add_sub_cancel] at he
    rw [show (m.card:ℝ) = ((T/d:ℕ):ℝ) from he]
    exact Nat.cast_div_le
  have hs : touch T d ⊆ domain T := (filter_subset _ _).trans (filter_subset _ _)
  have h (z : Pair) (hz : z ∈ touch T d) : index z ∈ m ∪ m.image (fun n => T-n) := by
    obtain ⟨hh,h⟩ := mem_filter.mp hz
    obtain ⟨hg,hu⟩ := mem_filter.mp hh
    rw [mem_union]
    rcases h with h|h
    · exact Or.inl (mem_filter.mpr ⟨(extent hg).1,h⟩)
    exact Or.inr (mem_image.mpr ⟨T-index z,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,Nat.sub_le T _⟩,h⟩,by omega⟩)
  have hu := (ShiftFibres.count hs h).trans (Nat.mul_le_mul_right _
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)))
  apply (Nat.cast_le.mpr hu).trans
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat, mul_div_assoc]
  linarith only [hm]

theorem total (T W : ℕ) :
    ((common T W).card:ℝ) ≤ 32*(T:ℝ)^2/((W:ℝ)+1) := by
  by_cases hw : W ≤ T
  · have hh : (∑ d ∈ Ioc W T, 1/(d:ℝ)^2) ≤ 2/((W:ℝ)+1) := by
      rw [show Ioc W T = Ico (W+1) (T+1) by ext; simp; omega]
      simpa using DivisorTail.telescoping (m:=W+1) (n:=T+1) (by omega) (by omega)
    unfold common
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply le_trans _ ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16*(T:ℝ)^2)).trans
      (le_of_eq (by ring)))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [card_product,Nat.cast_mul,← sq]
    have hp : 0 < d := by have := (mem_Ioc.mp hd).1; omega
    exact (pow_le_pow_left₀ (by positivity) (occurs hp) 2).trans (le_of_eq (by ring))
  rw [common,Ioc_eq_empty_of_le (le_of_not_ge hw)]
  simp
  positivity

theorem all {L : ℝ} (hl : 0 < L) (hw : L ≤ (W:ℝ)+1) (ht : 0 < T)
    (hs : L ≤ SquareScales.root T (1/4)) (hlog : 0 < log T) :
    ((contaminated T W).card:ℝ) ≤ 64*(T:ℝ)^2/L := by
  have hb : ((ShiftBad.bad T T).card:ℝ) ≤ 8*T/L := by
    rw [le_div_iff₀ hl]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans (ShiftBad.number ht le_rfl hlog)
  have hc := (total T W).trans (div_le_div_of_nonneg_left (by positivity) hl hw)
  have hu : ((domain T).card:ℝ) ≤ T*2 := by exact_mod_cast ShiftFibres.size T
  have hh := mul_le_mul hb hu (by positivity) (by positivity)
  unfold contaminated
  apply (Nat.cast_le.mpr ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans
  simp only [card_product,Nat.cast_add,Nat.cast_mul]
  simp only [div_eq_mul_inv] at hc hh ⊢
  linarith only [hc,hh]

end

#print axioms occurs
#print axioms total
#print axioms all
end GoldbachZfcReduction.PointCommon
