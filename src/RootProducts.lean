import TriSum

set_option autoImplicit false
namespace GoldbachZfcReduction.RootProducts
noncomputable section
open Finset Real Filter LineFlip TriRow ReverseRange
open scoped Classical

abbrev Slot := Σ _ : ℕ, ℕ

def slots (X Y Z R : ℕ) : Finset Slot :=
  (primes X Y Z).sigma fun p => mates X Y Z R p X

def val (a : Slot) : ℕ := a.1*a.2

def products (X Y Z R : ℕ) := (slots X Y Z R).image val

variable {X Y Z R p m r k n : ℕ}

theorem distinct (hp : p ∈ primes X Y Z) (hr : r ∈ primes X Y Z) (hk : k ∈ mates X Y Z R r X)
    (he : p*m = r*k) : p = r ∧ m = k := by
  have h1 := (prime (mem_filter.mp hp).1).1
  have h2 := (prime (mem_filter.mp hr).1).1
  have h4 := range_info hr hk
  have hd : p ∣ r*k := he ▸ dvd_mul_right p m
  have hpr : p = r := by
    rcases h1.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq h1 h2).mp h
    have he' := (Nat.prime_dvd_prime_iff_eq h1 h4.1.1).mp h
    have hu := (prime (mem_filter.mp hp).1).2.2.1
    have hl := (le_max_right Y Z).trans (le_max_left (max Y Z) (R/r))
    have ht : max (max Y Z) (R/r) < k := (mem_Ioc.mp (mem_filter.mp hk).1).1
    exact False.elim ((hu.trans_lt (hl.trans_lt ht)).ne he')
  subst r
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left h1.pos he⟩

theorem inject : Set.InjOn val (slots X Y Z R : Set Slot) := by
  rintro ⟨p,m⟩ h ⟨r,k⟩ h' he
  obtain ⟨hp,_⟩ := mem_sigma.mp h
  obtain ⟨hr,hk⟩ := mem_sigma.mp h'
  obtain ⟨rfl,rfl⟩ := distinct hp hr hk (show p*m = r*k from he)
  rfl

theorem bounds (hn : n ∈ products X Y Z R) :
    2 ≤ n ∧ n < X ∧ R < n ∧ R < X-n ∧ n.Coprime X := by
  obtain ⟨⟨p,m⟩,h,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hm⟩ := mem_sigma.mp h
  have hg := (mem_filter.mp (mem_filter.mp hp).1).2.1
  obtain ⟨hh,_,hl,hu,_,ha,_⟩ := range_info hp hm
  exact ⟨hu,by change R < X-p*m at ha;change p*m < X;omega,hl,ha,Nat.coprime_mul_iff_left.mpr
    ⟨hg.1.coprime_iff_not_dvd.mpr hg.2,hh.1.coprime_iff_not_dvd.mpr hh.2⟩⟩

theorem collect (X Y Z R : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ products X Y Z R, f n =
      ∑ p ∈ primes X Y Z, ∑ m ∈ mates X Y Z R p X, f (p*m) := by
  rw [products,sum_image inject,slots,sum_sigma]
  rfl

end

#print axioms distinct
#print axioms inject
#print axioms bounds
#print axioms collect
end GoldbachZfcReduction.RootProducts
