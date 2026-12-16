import ShiftFibres

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftBad
noncomputable section
open Finset Real DualPairs ShiftFibres SquareScales
open scoped Classical

def large (T X : ℕ) := X.primeFactors.filter fun (p : ℕ) => root T (1/4) ≤ p
def bad (T X : ℕ) := (domain T).filter fun z => z.1 ∣ X ∨ z.2 ∣ X
def mult (T p : ℕ) := (Icc 1 T).filter fun a => p ∣ a

variable {T X : ℕ}

theorem few (hx : 0 < X) (ht : X ≤ T) (hl : 0 < log T) :
    ((large T X).card:ℝ) ≤ 4 := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast hx.trans_le ht
  have hu : ∑ p ∈ X.primeFactors, log p ≤ log X := by
    rw [← log_prod X.primeFactors (fun p : ℕ => (p:ℝ))
      (fun p hh => by change (p:ℝ) ≠ 0; exact_mod_cast (Nat.prime_of_mem_primeFactors hh).ne_zero),
      ← Nat.cast_prod]
    have hq := CollarMass.pos (s:=X.primeFactors) fun _ h => Nat.prime_of_mem_primeFactors h
    exact log_le_log (by exact_mod_cast hq)
      (by exact_mod_cast Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X))
  have h : ∑ _p ∈ large T X, (1/4:ℝ)*log T ≤ log T := by
    apply le_trans _ (hu.trans (log_le_log (by exact_mod_cast hx) (by exact_mod_cast ht)))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show large T X ⊆ X.primeFactors from
      filter_subset _ _) fun p _ _ => log_natCast_nonneg p)
    refine sum_le_sum fun p hh => ?_
    have hv := log_le_log (rpow_pos_of_pos hp (1/4)) (mem_filter.mp hh).2
    rwa [log_rpow hp] at hv
  rw [sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ hl
  linarith only [h]

theorem cover (hx : 0 < X) (z : Pair) (hz : z ∈ bad T X) :
    index z ∈ (large T X).biUnion (mult T) := by
  obtain ⟨hd,h⟩ := mem_filter.mp hz
  have hh := (extent hd).1
  obtain ⟨_,hp,hm,_,_,hp',hm'⟩ := mem_filter.mp hd
  rcases h with h|h
  · exact mem_biUnion.mpr ⟨z.1,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h,hx.ne'⟩,hp'⟩,
      mem_filter.mpr ⟨hh,dvd_mul_right _ _⟩⟩
  exact mem_biUnion.mpr ⟨z.2,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hm,h,hx.ne'⟩,hm'⟩,
    mem_filter.mpr ⟨hh,dvd_mul_left _ _⟩⟩

theorem number (hx : 0 < X) (ht : X ≤ T) (hl : 0 < log T) :
    ((bad T X).card:ℝ)*root T (1/4) ≤ 8*T := by
  have h0 : 0 ≤ root T (1/4) := by unfold root; positivity
  have hh : ∑ p ∈ large T X, ((mult T p).card:ℝ)*root T (1/4) ≤ 4*T := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (few hx ht hl) (Nat.cast_nonneg T))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    have hq := (Nat.prime_of_mem_primeFactors h).pos
    have he := DivisorTail.multiples 0 T hq (fun _ => (1:ℝ))
    simp only [Nat.zero_div,zero_add,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
      Nat.add_sub_cancel] at he
    rw [mult,he]
    apply (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg _)).trans
    exact_mod_cast Nat.div_mul_le_self T p
  rw [← sum_mul,← Nat.cast_sum] at hh
  have hu := (ShiftFibres.count (show bad T X ⊆ domain T from filter_subset _ _) (cover hx)).trans
    (Nat.mul_le_mul_right _ card_biUnion_le)
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hu) h0
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  linarith only [hv,hh]

end

#print axioms few
#print axioms cover
#print axioms number
end GoldbachZfcReduction.ShiftBad
