import InteriorCounterexample
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert

/- Exact finite differences for the Möbius-weighted logarithmic polynomial. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DivisorDifference
noncomputable section
open Finset ArithmeticFunction

def x (L : ℝ) (n : ℕ) := Real.log n / L
def amp (L : ℝ) (m : ℕ) (P : ℝ → ℝ) :=
  ∑ d ∈ m.divisors, (moebius d:ℝ) * P (x L d)

theorem partition {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hc : Nat.Coprime p m)
    (f : ℕ → ℝ) :
    (∑ d ∈ (p*m).divisors, f d) =
    (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f (p*d) := by
  have hv := Nat.mul_pos hp.pos hm
  have h0 := hp.coprime_iff_not_dvd.mp hc
  have he : (p*m).divisors = m.divisors ∪ m.divisors.image (fun d => p*d) := by
    ext n
    simp only [mem_union,mem_image,Nat.mem_divisors]
    constructor
    · rintro ⟨hd,_⟩
      by_cases h : p ∣ n
      · obtain ⟨d,rfl⟩ := h
        exact Or.inr ⟨d,⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hd,hm.ne'⟩,rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd,hm.ne'⟩
    · rintro (h|⟨d,h,rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right h.1 _,hv.ne'⟩
      · exact ⟨mul_dvd_mul_left p h.1,hv.ne'⟩
  have hd : Disjoint m.divisors (m.divisors.image (fun d => p*d)) := by
    rw [disjoint_left]
    intro n hn hk
    obtain ⟨d,_,rfl⟩ := mem_image.mp hk
    exact h0 (dvd_trans (dvd_mul_right p d) (Nat.mem_divisors.mp hn).1)
  rw [he,sum_union hd,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]

theorem difference {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hc : Nat.Coprime p m)
    (L : ℝ) (P : ℝ → ℝ) :
    amp L (p*m) P = amp L m (fun z => P z - P (z + x L p)) := by
  unfold amp
  rw [partition hp hm hc,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (Nat.mem_divisors.mp hd).1
  have hv := Nat.pos_of_dvd_of_pos hd' hm
  have ht : x L (p*d) = x L d + x L p := by
    rw [x,x,x,Nat.cast_mul,Real.log_mul (by exact_mod_cast hp.ne_zero)
      (by exact_mod_cast hv.ne'),add_div,add_comm]
  rw [isMultiplicative_moebius.map_mul_of_coprime (hc.of_dvd_right hd'),
    moebius_apply_prime hp,ht]
  push_cast
  ring

theorem insert_prime {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime)
    (hn : p ∉ s) (L : ℝ) (P : ℝ → ℝ) :
    amp L (∏ q ∈ insert p s, q) P =
    amp L (∏ q ∈ s, q) (fun z => P z - P (z + x L p)) := by
  rw [prod_insert hn]
  apply difference hp (prod_pos fun q hq => (hs q hq).pos)
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hn (h.symm ▸ hq))

end

#print axioms partition
#print axioms difference
#print axioms insert_prime
end GoldbachZfcReduction.DivisorDifference
