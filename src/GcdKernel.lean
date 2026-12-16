import ReverseVolume

set_option autoImplicit false
namespace GoldbachZfcReduction.GcdKernel
noncomputable section
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def F (X a : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.gcd a ∣ X then (moebius n:ℝ) * n.gcd a else 0
  map_zero' := by simp

def loc (X a p : ℕ) : ℝ := if p ∣ a then (if p ∣ X then 1-p else 1) else 0
def G (X a : ℕ) : ArithmeticFunction ℝ := prodPrimeFactors (loc X a)
def item (X a n : ℕ) := F X a n / (n:ℝ)
def val (X a n : ℕ) := G X a n / (n:ℝ)

theorem entry (X a n : ℕ) :
    F X a n = if n.gcd a ∣ X then (moebius n:ℝ) * n.gcd a else 0 := rfl

theorem gcdProd {n m : ℕ} (hc : Nat.Coprime n m) (a : ℕ) :
    (n*m).gcd a = n.gcd a * m.gcd a := by
  apply Nat.dvd_antisymm
  · obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (n*m) a)
    have ha := Nat.gcd_dvd_right (n*m) a
    rw [← he] at ha ⊢
    exact Nat.mul_dvd_mul (Nat.dvd_gcd hu (dvd_trans (dvd_mul_right _ _) ha))
      (Nat.dvd_gcd hv (dvd_trans (dvd_mul_left _ _) ha))
  have hd := (hc.of_dvd_left (Nat.gcd_dvd_left n a)).of_dvd_right (Nat.gcd_dvd_left m a)
  exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left n a) (Nat.gcd_dvd_left m a))
    (hd.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right n a) (Nat.gcd_dvd_right m a))

theorem mult (X a : ℕ) : IsMultiplicative (F X a) := by
  constructor
  · simp [entry]
  intro n m hc
  have hd := (hc.of_dvd_left (Nat.gcd_dvd_left n a)).of_dvd_right (Nat.gcd_dvd_left m a)
  have hh : n.gcd a * m.gcd a ∣ X ↔ n.gcd a ∣ X ∧ m.gcd a ∣ X :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hd.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [entry,gcdProd hc,hh,isMultiplicative_moebius.map_mul_of_coprime hc,
    Nat.cast_mul,Int.cast_mul]
  by_cases hn : n.gcd a ∣ X <;> by_cases hm : m.gcd a ∣ X <;> simp [hn,hm]
  ring

theorem atPrime (X a : ℕ) {p : ℕ} (hp : p.Prime) : 1 + F X a p = loc X a p := by
  rw [entry,loc,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
  by_cases hd : p ∣ a
  · rw [Nat.gcd_eq_left hd,if_pos hd]
    split <;> ring
  rw [if_neg hd,(hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one,if_pos (one_dvd _),Nat.cast_one]
  ring

theorem euler (X a : ℕ) : G X a = F X a * (zeta : ArithmeticFunction ℝ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (IsMultiplicative.prodPrimeFactors (loc X a)) _ ((mult X a).mul isMultiplicative_zeta.natCast)).mpr
  intro p i hp
  by_cases hi : i=0
  · simp [hi,G,entry]
  have hn := pow_ne_zero i hp.ne_zero
  rw [prodPrimeFactors_apply hn,Nat.primeFactors_prime_pow hi hp,prod_singleton,coe_mul_zeta_apply]
  have he : ({1,p} : Finset ℕ) ⊆ (p^i).divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ⟨one_dvd _,hn⟩
    · exact ⟨dvd_pow_self _ hi,hn⟩
  have hs : (∑ d ∈ ({1,p}:Finset ℕ), F X a d) = ∑ d ∈ (p^i).divisors, F X a d := by
    apply sum_subset he
    intro d hd h
    have hns : ¬ Squarefree d := by
      intro hsf
      have ht := (hsf.dvd_pow_iff_dvd hi).mp (Nat.mem_divisors.mp hd).1
      exact h (by simpa only [mem_insert,mem_singleton] using hp.eq_one_or_self_of_dvd d ht)
    simp [entry,moebius_eq_zero_of_not_squarefree hns]
  rw [← hs,sum_pair (Ne.symm hp.ne_one),(mult X a).map_one,atPrime X a hp]

theorem invert (X a : ℕ) :
    G X a * (moebius : ArithmeticFunction ℝ) = F X a := by
  rw [euler,mul_assoc,coe_zeta_mul_coe_moebius,mul_one]

end

#print axioms entry
#print axioms gcdProd
#print axioms mult
#print axioms atPrime
#print axioms euler
#print axioms invert
end GoldbachZfcReduction.GcdKernel
