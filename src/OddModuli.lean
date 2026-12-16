import Paper7SingleInput
import Mathlib.NumberTheory.SumPrimeReciprocals

/- There are odd fixed moduli with arbitrarily large w/φ(w).
   The modulus is selected before the prefix length. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.OddModuli
noncomputable section
open Finset

theorem large (B : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2 < p) ∧ B < ∑ p ∈ s, 1/(p:ℝ) := by
  by_contra! h
  let f := Set.indicator {p : ℕ | p.Prime} (fun p => 1/(p:ℝ))
  have hf : ∀ p, 0 ≤ f p := by
    intro p
    simp only [f,Set.indicator_apply]
    split <;> positivity
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (f:=f) hf (c:=B+1)
  intro s
  let t := (insert 2 s).filter Nat.Prime
  have h2 : 2 ∈ t := mem_filter.mpr ⟨mem_insert_self _ _,Nat.prime_two⟩
  have hu : ∀ p ∈ t.erase 2, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨hn,ht⟩ := mem_erase.mp hp
    have hq := (mem_filter.mp ht).2
    exact ⟨hq,by have := hq.two_le; omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_insert 2 s) (fun p _ _ => hf p))
  have he : ∑ p ∈ insert 2 s, f p = ∑ p ∈ t, 1/(p:ℝ) := by
    simp only [t,f,Set.indicator_apply,Set.mem_setOf_eq,sum_filter]
  rw [he,← add_sum_erase _ _ h2]
  push_cast
  linarith [h (t.erase 2) hu]

theorem ratio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    let w := ∏ p ∈ s, p
    0 < w ∧ Odd w ∧ (1 + ∑ p ∈ s, 1/(p:ℝ))*(w.totient:ℝ) ≤ w := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    obtain ⟨hp,hp2⟩ := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime ∧ 2 < q := fun q h => hs q (mem_insert_of_mem h)
    let w := ∏ q ∈ s, q
    obtain ⟨hw,ho,hu⟩ := ih ht
    have hc : Nat.Coprime p w := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hp (ht q h).1).mpr (fun he => hn (he.symm ▸ h))
    rw [prod_insert hn,sum_insert hn]
    refine ⟨Nat.mul_pos hp.pos hw,(hp.odd_of_ne_two (by omega)).mul ho,?_⟩
    rw [Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.pos,
      Nat.cast_one]
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hv : 1/(p:ℝ)*((p:ℝ)-1) ≤ 1 := by rw [one_div,inv_mul_le_iff₀ hp0]; linarith
    have hz : 0 ≤ ∑ q ∈ s, 1/(q:ℝ) := sum_nonneg fun _ _ => by positivity
    have ha := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) w.totient)
    have hb := mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) w.totient)
    change (1+∑ q ∈ s, 1/(q:ℝ))*(w.totient:ℝ) ≤ w at hu
    change (1+(1/(p:ℝ)+∑ q ∈ s, 1/(q:ℝ)))*(((p:ℝ)-1)*w.totient) ≤ (p:ℝ)*w
    linarith only [ha,hb,mul_le_mul_of_nonneg_left hu hp0.le]

theorem unbounded (B : ℝ) :
    ∃ w : ℕ, 2 ≤ w ∧ Odd w ∧ B*(w.totient:ℝ) < w := by
  obtain ⟨s,hs,hb⟩ := large (max B 1)
  let w := ∏ p ∈ s, p
  obtain ⟨hw,ho,hu⟩ := ratio s hs
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have h : max B 1*(w.totient:ℝ) < w :=
    (mul_lt_mul_of_pos_right (by linarith : max B 1 < 1 + ∑ p ∈ s, 1/(p:ℝ)) ht).trans_le hu
  refine ⟨w,?_,ho,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le) h⟩
  have ha : 1*(w.totient:ℝ) < w :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le).trans_lt h
  rw [one_mul] at ha
  have : w.totient < w := by exact_mod_cast ha
  have hv : 0 < w.totient := by exact_mod_cast ht
  omega

end

#print axioms large
#print axioms ratio
#print axioms unbounded
end GoldbachZfcReduction.OddModuli
