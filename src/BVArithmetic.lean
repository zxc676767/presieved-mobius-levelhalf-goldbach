import Paper7SingleInput

set_option autoImplicit false
namespace GoldbachZfcReduction.BVArithmetic
noncomputable section
open Finset

/- Control the price of all multiples of a single conductor. -/
theorem products (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card+1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step p s h ih =>
    have hn : p ∉ s := fun hp => (lt_irrefl p (h p hp))
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ n ∈ s, 2 ≤ n := fun n h => hs n (mem_insert_of_mem h)
    have hc : s.card ≤ p-2 := by
      rw [← Nat.card_Ico]
      exact card_le_card (fun n hn => mem_Ico.mpr ⟨hs' n hn,h n hn⟩)
    rw [prod_insert hn,prod_insert hn,card_insert_of_not_mem hn]
    refine (Nat.mul_le_mul_left p (ih hs')).trans ?_
    rw [← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    have hu := Nat.sub_add_cancel (show 1 ≤ p by omega)
    have hh : s.card + 1 ≤ p - 1 := by omega
    nlinarith [congrArg (fun t => t * (s.card+1)) hu]

theorem ratio (q : ℕ) :
    q ≤ (q.primeFactors.card+1)*q.totient := by
  have h2 := fun p (h : p ∈ q.primeFactors) => (Nat.prime_of_mem_primeFactors h).two_le
  have hpos : 0 < ∏ p ∈ q.primeFactors, (p-1) :=
    prod_pos (fun p hp => Nat.sub_pos_of_lt (h2 p hp))
  apply le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
  calc
    _ ≤ q.totient * ((q.primeFactors.card+1)* ∏ p ∈ q.primeFactors, (p-1)) :=
      Nat.mul_le_mul_left _ (products _ h2)
    _ = _ := by ring

theorem count {X q : ℕ} (hl : 1 ≤ Real.log X) (hq : 0 < q) (hu : q ≤ X) :
    (q.primeFactors.card:ℝ)+1 ≤ 3*Real.log X := by
  have h : 2^q.primeFactors.card ≤ X := by
    rw [← Finset.prod_const]
    exact (Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      ((Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)).trans hu)
  have hr : (2:ℝ)^q.primeFactors.card ≤ X := by exact_mod_cast h
  have he := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at he
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) q.primeFactors.card]

theorem reciprocal {X q : ℕ} (hl : 1 ≤ Real.log X) (hq : 0 < q) (hu : q ≤ X) :
    (q.totient:ℝ)⁻¹ ≤ 3*Real.log X * (q:ℝ)⁻¹ := by
  have ht := Nat.totient_pos.mpr hq
  have hr : (q:ℝ) ≤ ((q.primeFactors.card:ℝ)+1)*q.totient := by exact_mod_cast ratio q
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hr.trans (mul_le_mul_of_nonneg_right (count hl hq hu) (by positivity))

theorem totient_sum {X Q : ℕ} (hl : 1 ≤ Real.log X) (hu : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹) ≤ 6*(Real.log X)^2 := by
  by_cases hq : Q = 0
  · subst Q; simp; positivity
  have ht := Real.log_le_log (show 0 < (Q:ℝ) by positivity) (by exact_mod_cast hu : (Q:ℝ) ≤ X)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, 3*Real.log X * (q:ℝ)⁻¹ :=
      sum_le_sum fun _ h => reciprocal hl (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hu)
    _ = 3*Real.log X * ∑ q ∈ Icc 1 Q, (q:ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ 3*Real.log X * (1+Real.log Q) :=
      mul_le_mul_of_nonneg_left (DivisorTail.harmonic _) (by linarith)
    _ ≤ _ := by nlinarith

end

#print axioms products
#print axioms ratio
#print axioms count
#print axioms reciprocal
#print axioms totient_sum
end GoldbachZfcReduction.BVArithmetic
