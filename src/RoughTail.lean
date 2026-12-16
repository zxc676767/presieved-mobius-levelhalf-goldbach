import PowerPrefix

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughTail
noncomputable section
open Finset Paper7Cut PowerLengths PowerLift WeightedPan Paper7PrimeRows
open ArithmeticFunction (vonMangoldt)
open scoped Classical

def highPart (n D : ℕ) := ∑ d ∈ n.divisors.filter (fun d => D < d), weight d

def region (X Y p N D : ℕ) :=
  ∑ m ∈ Ioc Y N, highPart (X-p*m) D * vonMangoldt m

theorem split {n : ℕ} (hn : 0 < n) (D : ℕ) :
    vonMangoldt n = low n D + highPart n D := by
  have he : (Icc 2 D).filter (fun d => d ∣ n) = n.divisors.filter (fun d => 2 ≤ d ∧ d ≤ D) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hn.ne'⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
  have hf : ∑ d ∈ n.divisors.filter (fun d => 2 ≤ d ∧ d ≤ D), weight d =
      ∑ d ∈ n.divisors.filter (fun d => ¬ D < d), weight d := by
    apply sum_subset
    · intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp hd).1,not_lt.mpr (mem_filter.mp hd).2.2⟩
    intro d hd hn'
    obtain ⟨hs,ht⟩ := mem_filter.mp hd
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 hn
    have h1 : d = 1 := by
      by_contra h
      exact hn' (mem_filter.mpr ⟨hs,by omega,by omega⟩)
    rw [h1,weight_one]
  rw [← Paper7Cut.kernel n,low,← sum_filter,he,hf,highPart,add_comm,sum_filter_add_sum_filter_not]

theorem zero {n D : ℕ} (hn : n ≤ D) : highPart n D = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hm,hh⟩ := mem_filter.mp hd
  exact False.elim (not_le_of_gt hh ((Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hm).2) (Nat.mem_divisors.mp hm).1).trans hn))

theorem support (X Y p N D : ℕ) :
    region X Y p N D = ∑ m ∈ (Ioc Y N).filter (fun m => p*m+D < X),
      highPart (X-p*m) D * vonMangoldt m := by
  symm
  apply sum_subset (filter_subset _ _)
  intro m hm h
  have ht : X-p*m ≤ D := by
    by_contra he
    exact h (mem_filter.mpr ⟨hm,by omega⟩)
  rw [zero ht,zero_mul]

theorem row {X Y p m : ℕ} (hp : p ∈ active X Y) (hm : m ∈ Ioc Y (stop X p)) (D : ℕ) :
    PowerLift.kernel X p m = low (X-p*m) D * vonMangoldt m + highPart (X-p*m) D * vonMangoldt m := by
  obtain ⟨hu,hl⟩ := PowerLift.extent hp hm
  rw [PowerLift.kernel,split (by omega : 0 < X-p*m) D,add_mul]

end

#print axioms split
#print axioms zero
#print axioms support
#print axioms row
end GoldbachZfcReduction.RoughTail
