import PairAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.PairBand
noncomputable section
open Finset Real Filter PairPrefix LineSequence LineFlip
open scoped Classical

variable {X Y Z R D u t v : ℕ} {r : ℕ × ℕ}

def band (X Y Z R D v t : ℕ) (r : ℕ × ℕ) :=
  (range (size X Y Z R D r)).filter (fun i => r.1*nextM X Y Z R D r i ∈ Ioc v t)

theorem width (hr : r ∈ rows X Y Z D) (R v t : ℕ) :
    r.1*r.2 * (band X Y Z R D v t r).card ≤ t-v+r.1*r.2 := by
  let s := band X Y Z R D v t r
  by_cases he : s.Nonempty
  · let i := s.min' he
    let j := s.max' he
    have hi : i ∈ s := min'_mem _ _
    have hj : j ∈ s := max'_mem _ _
    have hc : s ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have hb := card_le_card hc
    have hij := (mem_Icc.mp (hc hj)).1
    rw [Nat.card_Icc,show j+1-i = (j-i)+1 by omega] at hb
    obtain ⟨_,ht⟩ := mem_Ioc.mp (mem_filter.mp hi).2
    obtain ⟨hv,_⟩ := mem_Ioc.mp (mem_filter.mp hj).2
    rw [(step hr hij (mem_range.mp (mem_filter.mp hj).1)).2,mul_add,← mul_assoc] at ht
    apply (Nat.mul_le_mul_left (r.1*r.2) hb).trans
    rw [Nat.mul_succ]
    omega
  change r.1*r.2*s.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
  exact Nat.zero_le _

theorem row (R D X Y Z u v t : ℕ) (hv : v ≤ t) (r : ℕ × ℕ) :
    |(if u < r.2 then ∑ i ∈ range (size X Y Z R D r), truncated X Y Z R D t r i else 0) -
      (if u < r.2 then ∑ i ∈ range (size X Y Z R D r), truncated X Y Z R D v r i else 0)| ≤
        (band X Y Z R D v t r).card := by
  by_cases hu : u < r.2
  · rw [if_pos hu,if_pos hu,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [band,← sum_boole]
    refine sum_le_sum fun i _ => ?_
    simp only [truncated,mem_Ioc]
    split_ifs <;> first | (exfalso;omega) | (simp; done) | (rw [sub_zero];exact PairPure.bounded ..)
  simp [hu]

theorem bound (hl : 1 ≤ log X) (hb : PowerReciprocal.sumInv X Y ≤ 56)
    (hw : ∀ r ∈ rows X Y Z D, (↑(r.1*r.2):ℝ) ≤ X/(log X)^4)
    (hv : v ≤ t) (ht : (↑(t-v):ℝ) ≤ X/(log X)^4) (R u : ℕ) :
    |PairPrefix.sum X Y Z R D u t - PairPrefix.sum X Y Z R D u v| ≤
      224*X/(log X)^3 := by
  have hp : 0 < log X := by linarith
  rw [PairPrefix.row_sum,PairPrefix.row_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=2*X/(log X)^4 * ∑ r ∈ rows X Y Z D, (↑(r.1*r.2):ℝ)⁻¹)
  · rw [mul_sum]
    refine sum_le_sum fun r hr => (row R D X Y Z u v t hv r).trans ?_
    have h : (↑(r.1*r.2):ℝ) * (band X Y Z R D v t r).card ≤
        (↑(t-v):ℝ) + (↑(r.1*r.2):ℝ) := by exact_mod_cast width hr R v t
    rw [← div_eq_mul_inv,le_div_iff₀ (show (0:ℝ) < ↑(r.1*r.2) from LineMoment.wt_pos hr)]
    rw [mul_comm, mul_div_assoc (2:ℝ),two_mul]
    exact h.trans (add_le_add ht (hw r hr))
  apply (mul_le_mul_of_nonneg_left (LineBudget.reciprocal hl hb Z D) (by positivity : 0 ≤ 2*X/(log X)^4)).trans
  exact le_of_eq (by field_simp;ring)

end

#print axioms width
#print axioms row
#print axioms bound
end GoldbachZfcReduction.PairBand
