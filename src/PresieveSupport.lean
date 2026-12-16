import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.SignedRoughSieve
import Mathlib.Data.Nat.Prime.Infinite

/- Paper 7, thm:presieved (vii). P(t)=1-t, on the coprime support. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PresieveSupport
noncomputable section
open Finset ArithmeticFunction

def rho (T u : ℕ) : ℝ := (moebius u : ℝ) * (1 - Real.log u / Real.log T)

/-- The coprimality restriction can be removed only on the coprime support. -/
theorem remove_coprime {m X T : ℕ} (hc : m.Coprime X) :
    (∑ u ∈ m.divisors.filter (fun u => u ≤ T ∧ Nat.Coprime u X), rho T u)^2 =
      boundedSqPresieve T (rho T) m := by
  have he : m.divisors.filter (fun u => u ≤ T ∧ Nat.Coprime u X) =
      m.divisors.filter (fun u => u ≤ T) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,
      fun h => ⟨h.1,h.2,hc.of_dvd_left (Nat.mem_divisors.mp h.1).1⟩⟩
  rw [he]
  rfl

theorem corrected {a b p T : ℕ} (ha : a.Prime) (hb : b.Prime) (hp : p.Prime)
    (hab : a < b) (hs : a*b ≤ T) (hl : T < p) :
    boundedSqPresieve T (rho T) (a*b*p) = 0 := by
  apply affine_presieve_sub_U0_triprime_zero (L := fun u => Real.log u / Real.log T)
    ha hb hp hab hs hl
  · simp
  · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne_zero)
      (by exact_mod_cast hb.ne_zero),add_div]

theorem small_sum (T : ℕ) : ∑ u ∈ (15:ℕ).divisors, rho T u = 0 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hmu : moebius 15 = 1 := by
    rw [show (15:ℕ) = 3*5 by rfl,
        isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 5),
        moebius_apply_prime h3,moebius_apply_prime h5]
    norm_num
  have hd : (15:ℕ).divisors = {1,3,5,15} := divisors_of_prime_mul_prime h3 h5 (by decide)
  rw [hd]
  norm_num [rho, moebius_apply_prime h3, moebius_apply_prime h5, hmu]
  rw [show Real.log 15 = Real.log 3 + Real.log 5 by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)]
    norm_num]
  ring

theorem active_third {p T : ℕ} (hp : p.Prime) (h0 : 15 < p)
    (h1 : p < T) (h2 : T < 2*p) :
    boundedSqPresieve T (rho T) (15*p) = (1 - Real.log p / Real.log T)^2 ∧
    0 < boundedSqPresieve T (rho T) (15*p) := by
  have hz : 15*p ≠ 0 := by omega
  have he : (15*p).divisors.filter (fun u => u ≤ T) =
      insert p (15:ℕ).divisors := by
    ext u
    simp only [mem_filter,mem_insert,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hu⟩
      by_cases h : p ∣ u
      · have hu0 := Nat.pos_of_dvd_of_pos hd (by omega : 0 < 15*p)
        have hv := Nat.dvd_sub' h (dvd_refl p)
        have hle := Nat.le_of_dvd hu0 h
        left
        by_contra hn
        have := Nat.le_of_dvd (by omega : 0 < u-p) hv
        omega
      · have hc := (hp.coprime_iff_not_dvd.mpr h).symm
        exact Or.inr ⟨hc.dvd_of_dvd_mul_right hd,by decide⟩
    · rintro (rfl | ⟨hd,_⟩)
      · exact ⟨⟨dvd_mul_left _ _,hz⟩,by omega⟩
      · have := Nat.le_of_dvd (by decide : 0 < 15) hd
        exact ⟨⟨dvd_mul_of_dvd_left hd p,hz⟩,by omega⟩
  have hn : p ∉ (15:ℕ).divisors := fun h => (not_le.mpr h0)
    (Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp h).1)
  unfold boundedSqPresieve
  rw [he,sum_insert hn,small_sum,add_zero,rho,moebius_apply_prime hp]
  have hl : Real.log p < Real.log T := Real.log_lt_log (by exact_mod_cast hp.pos)
    (by exact_mod_cast h1)
  have ht : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hf : 0 < 1 - Real.log p / Real.log T := sub_pos.mpr ((div_lt_one ht).mpr hl)
  push_cast
  rw [neg_one_mul,neg_sq]
  exact ⟨rfl,pow_pos hf _⟩

/-- X=T^12 is even, delta=1/6, hence U0=T. The examples are unbounded. -/
theorem unbounded (M : ℕ) :
    ∃ X T p : ℕ, M ≤ X ∧ Even X ∧ X = T^12 ∧
    (X:ℝ)^(((1:ℝ)/6)/2) = T ∧ p.Prime ∧ 15 < p ∧ p < T ∧ 15*p < X ∧
    Nat.Coprime (15*p) X ∧
    0 < (∑ u ∈ (15*p).divisors.filter (fun u => u ≤ T ∧ Nat.Coprime u X), rho T u)^2 := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (M+40)
  let T := 30*(p/30)+32
  have h1 : p < T := by unfold T; omega
  have h2 : T < 2*p := by unfold T; omega
  have hc : Nat.Coprime 15 T := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec, show T%15 = 2 by unfold T; omega]
    decide
  have hcp : Nat.Coprime p T := by
    rw [hprime.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < T-p) (Nat.dvd_sub' h (dvd_refl p))
    omega
  have hcx : Nat.Coprime (15*p) (T^12) :=
    (Nat.coprime_mul_iff_left.mpr ⟨hc,hcp⟩).pow_right 12
  have hbig : 15*p < T^12 := by
    calc
      15*p < T^2 := by nlinarith
      _ ≤ T^12 := Nat.pow_le_pow_right (by omega) (by decide)
  have he : Even T := ⟨15*(p/30)+16,by unfold T; omega⟩
  refine ⟨T^12,T,p,by omega,he.pow_of_ne_zero (by decide),rfl,?_,hprime,
    by omega,h1,hbig,hcx,?_⟩
  · rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  · rw [remove_coprime hcx]
    exact (active_third hprime (by omega) h1 h2).2

end

#print axioms remove_coprime
#print axioms corrected
#print axioms small_sum
#print axioms active_third
#print axioms unbounded
end GoldbachZfcReduction.PresieveSupport
