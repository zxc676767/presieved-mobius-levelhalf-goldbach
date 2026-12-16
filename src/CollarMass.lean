import CollarReciprocal

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarMass
noncomputable section
open Finset Real CollarReciprocal

def modulus (s : Finset ℕ) := ∏ p ∈ s, p
def parts (s : Finset ℕ) (R : ℕ) := s.powerset.filter fun t => modulus t ≤ R
def mass (s : Finset ℕ) (R : ℕ) (h : ℕ → ℝ) := ∑ t ∈ parts s R, ∏ p ∈ t, h p

variable {s t : Finset ℕ} {z R : ℕ}

theorem pos (hs : ∀ p ∈ s, Nat.Prime p) : 0 < modulus s :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

theorem unique (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (he : modulus s = modulus t) : s = t := by
  rw [← Nat.primeFactors_prod hs,← Nat.primeFactors_prod ht]
  exact congrArg Nat.primeFactors he

theorem mapped (hs : ∀ p ∈ s, Nat.Prime p) (R : ℕ) :
    (parts s R).image modulus ⊆ Icc 1 R ∧ Set.InjOn modulus (parts s R) := by
  have hp (t : Finset ℕ) (ht : t ∈ parts s R) : ∀ p ∈ t, Nat.Prime p :=
    fun p h => hs p (mem_powerset.mp (mem_filter.mp ht).1 h)
  refine ⟨?_,fun a ha b hb he => unique (hp a ha) (hp b hb) he⟩
  intro n hn
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
  exact mem_Icc.mpr ⟨pos (hp t ht),(mem_filter.mp ht).2⟩

theorem cardinal (hs : ∀ p ∈ s, Nat.Prime p) (R : ℕ) : (parts s R).card ≤ R := by
  have hh := card_le_card (mapped hs R).1
  rwa [card_image_of_injOn (mapped hs R).2,Nat.card_Icc,Nat.add_sub_cancel] at hh

theorem moment (s : Finset ℕ) (h : ℕ → ℝ) (hp : ∀ p ∈ s, Nat.Prime p)
    (hn : ∀ p ∈ s, 0 ≤ h p) :
    ∑ t ∈ s.powerset, (∏ p ∈ t, h p)*log (modulus t) ≤
      (∏ p ∈ s, (1+h p))*(∑ p ∈ s, h p*log p) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert a s ha ih =>
    have hh := hn a (mem_insert_self _ _)
    have hs : ∀ p ∈ s, 0 ≤ h p := fun p h => hn p (mem_insert_of_mem h)
    have hq : ∀ p ∈ s, Nat.Prime p := fun p h => hp p (mem_insert_of_mem h)
    have he : ∀ t ∈ s.powerset, (∏ p ∈ insert a t, h p)*log (modulus (insert a t)) =
        h a*log a*(∏ p ∈ t, h p)+h a*((∏ p ∈ t, h p)*log (modulus t)) := by
      intro t ht
      have hu := mem_powerset.mp ht
      have hv : a ∉ t := fun h => ha (hu h)
      have hm := pos (s:=t) fun p h => hq p (hu h)
      have ha' := (hp a (mem_insert_self _ _)).pos
      rw [prod_insert hv,show modulus (insert a t) = a*modulus t from prod_insert hv,
        Nat.cast_mul,log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert ha,sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,
      ← prod_one_add,prod_insert ha,sum_insert ha]
    have hn' : 0 ≤ ∏ p ∈ s, (1+h p) := prod_nonneg fun p h => add_nonneg zero_le_one (hs p h)
    have hex := mul_nonneg hh (mul_nonneg (mul_nonneg hh (log_natCast_nonneg a)) hn')
    linarith only [ih hq hs,mul_le_mul_of_nonneg_left (ih hq hs) hh,hex]

theorem retain {h : ℕ → ℝ} (hz : 1 ≤ log z) (hs : s ⊆ Ioc 1 z)
    (hp : ∀ p ∈ s, Nat.Prime p) (hn : ∀ p ∈ s, 0 ≤ h p)
    (hu : ∀ p ∈ s, h p ≤ 6/(p:ℝ)) :
    ∏ p ∈ s, (1+h p) ≤ 2*mass s (z^128) h := by
  have hz' : 1 ≤ z := by
    by_contra! f
    norm_num [show z=0 by omega] at hz
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz'
  have hb : ∑ p ∈ s, h p*log p ≤ 48*log z := by
    have ht := estimate (by decide : 1 ≤ (1:ℕ)) hz' hs hp
    simp only [Nat.cast_one,log_one,sub_zero] at ht
    apply le_trans _ (show 6*(∑ p ∈ s, log p / (p:ℝ)) ≤ _ by linarith)
    rw [mul_sum]
    apply sum_le_sum
    intro p hh
    apply (mul_le_mul_of_nonneg_right (hu p hh) (log_natCast_nonneg p)).trans
    exact le_of_eq (by ring)
  have hh : 0 ≤ ∏ p ∈ s, (1+h p) := prod_nonneg fun p h => add_nonneg zero_le_one (hn p h)
  have hem := (moment s h hp hn).trans (mul_le_mul_of_nonneg_left hb hh)
  have hi : (∏ p ∈ s, (1+h p))*(128*log z) ≤
      (∑ t ∈ s.powerset, (∏ p ∈ t, h p)*log (modulus t)) + mass s (z^128) h*(128*log z) := by
    rw [prod_one_add,mass,parts,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have hf : 0 ≤ ∏ p ∈ t, h p := prod_nonneg fun p h => hn p (mem_powerset.mp ht h)
    split
    · exact le_add_of_nonneg_left (mul_nonneg hf (log_natCast_nonneg _))
    · rename_i hq
      rw [zero_mul,add_zero]
      have hx := log_le_log (by positivity) (show ((z^128:ℕ):ℝ) ≤ modulus t by exact_mod_cast (lt_of_not_ge hq).le)
      rw [Nat.cast_pow,log_pow] at hx
      norm_num at hx
      exact mul_le_mul_of_nonneg_left hx hf
  apply le_of_mul_le_mul_right _ (show 0 < log z by linarith)
  linarith only [hi,hem,mul_nonneg hh (show 0 ≤ log z by linarith)]

end

#print axioms pos
#print axioms unique
#print axioms mapped
#print axioms cardinal
#print axioms moment
#print axioms retain
end GoldbachZfcReduction.CollarMass
