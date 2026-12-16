import RoughThin
import Paper7Divisor

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughPrimeSum
noncomputable section
open Filter Finset Real UniformTransfer RoughThin RoughTotal RoughLevels
open PowerLengths Paper7PrimeRows CollarPower RoughTail Paper7Cut
open ArithmeticFunction (moebius_eq_zero_of_not_squarefree)
open scoped Classical

def pure (X Y : ℕ) (D : ℕ → ℕ) :=
    ∑ p ∈ active X Y, primes X Y p (D p)

def eligible (X n D : ℕ) :=
    n.divisors.filter fun d => D < d ∧ Squarefree d ∧ _root_.Odd d ∧ Nat.Coprime d X

def inputs (X Y p D : ℕ) :=
    (Ioc Y (stop X p)).filter fun m => good X m ∧ p*m+D < X

variable {X Y p m : ℕ}

theorem restrict (he : Even X) (hp : p ∈ active X Y) (hm : m ∈ Ioc Y (stop X p))
    (hg : good X m) (D : ℕ) :
    highPart (X-p*m) D = ∑ d ∈ eligible X (X-p*m) D, weight d := by
  have hc : Nat.Coprime X (p*m) := Nat.coprime_mul_iff_right.mpr
    ⟨((bounds hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm,
      (hg.1.coprime_iff_not_dvd.mpr hg.2).symm⟩
  have hn := (PowerLift.extent hp hm).1.trans (Nat.sub_le X 2)
  have hx := (Nat.coprime_self_sub_right hn).mpr hc
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hd,h1,_⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,h1⟩
  intro d hd hf
  obtain ⟨hd,h1⟩ := mem_filter.mp hd
  have hdx := (hx.of_dvd_right (Nat.mem_divisors.mp hd).1).symm
  have ho := Nat.coprime_two_right.mp (hdx.of_dvd_right (even_iff_two_dvd.mp he))
  have hns : ¬ Squarefree d := fun h => hf (mem_filter.mpr ⟨hd,h1,h,ho,hdx⟩)
  simp [weight,moebius_eq_zero_of_not_squarefree hns]

theorem support (he : Even X) (D : ℕ → ℕ) :
    pure X Y D = ∑ p ∈ active X Y, ∑ m ∈ inputs X Y p (D p),
      ∑ d ∈ eligible X (X-p*m) (D p), weight d * log m := by
  refine sum_congr rfl fun p hp => ?_
  have hh : inputs X Y p (D p) ⊆ (Ioc Y (stop X p)).filter (good X) := by
    intro m hm
    obtain ⟨hm,hg,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm,hg⟩
  have ht : primes X Y p (D p) =
      ∑ m ∈ inputs X Y p (D p), highPart (X-p*m) (D p) * log m := by
    symm
    apply sum_subset hh
    intro m hm hx
    obtain ⟨hm,hg⟩ := mem_filter.mp hm
    have h1 : ¬ p*m+D p < X := fun h => hx (mem_filter.mpr ⟨hm,hg,h⟩)
    rw [RoughTail.zero (by omega : X-p*m ≤ D p),zero_mul]
  rw [ht]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hm,hg,_⟩ := mem_filter.mp hm
  rw [restrict he hp hm hg,sum_mul]

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ D : ℕ → ℕ, |big X Y D - pure X Y D| ≤ K * scale X A := by
  obtain ⟨B,hb,hB⟩ := RoughThin.uniform ha
  refine ⟨56*B,by positivity,?_⟩
  filter_upwards [hB,PowerReciprocal.bounded,absorb A] with X h hw hx
  intro ε h0 h1 Y D
  have hl : 0 < log X := by linarith [hx.2.1]
  have hf := mul_le_mul_of_nonneg_left (RoughLength.total (hw ε h0 h1))
    (show 0 ≤ B/(log X)^A by positivity)
  rw [big,pure,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (hf.trans (le_of_eq (by unfold scale; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_mul_eq_mul_div]
  exact h ε h0 h1 p hp (D p)

end

#print axioms restrict
#print axioms support
#print axioms uniform
end GoldbachZfcReduction.RoughPrimeSum
