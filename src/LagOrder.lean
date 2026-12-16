import LagGroup

set_option autoImplicit false
namespace GoldbachZfcReduction.LagOrder
noncomputable section
open Finset Real Filter LagGroup
open scoped Classical

def small (G p : ℕ) := (Icc 1 G).filter fun g => Squarefree g ∧ p.Coprime g

theorem multiples {g : ℕ} (hg : 0 < g) (N J : ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ Ioc J N, if g ∣ h then f h else 0) =
    ∑ k ∈ Ioc (J/g) (N/g), f (g*k) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun k _ => g*k)
  · intro k hk
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hk
    rw [Nat.div_lt_iff_lt_mul hg] at h1
    rw [Nat.le_div_iff_mul_le hg] at h2
    rw [mul_comm] at h1 h2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hg he
  · intro h hh
    obtain ⟨hm,hd⟩ := mem_filter.mp hh
    have he := Nat.mul_div_cancel' hd
    refine ⟨h/g,mem_Ioc.mpr ⟨?_,Nat.div_le_div_right (mem_Ioc.mp hm).2⟩,he⟩
    rw [Nat.div_lt_iff_lt_mul hg,mul_comm,he]
    exact (mem_Ioc.mp hm).1
  · exact fun _ _ => rfl

theorem exchange (p N J G : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ h ∈ Ioc J N, ∑ g ∈ factors G p h, f h g) =
      ∑ g ∈ small G p, ∑ k ∈ Ioc (J/g) (N/g), f (g*k) g := by
  have he (h) : factors G p h = (small G p).filter (fun g => g ∣ h) := by
    ext g
    simp only [factors,small,mem_filter,mem_Icc]
    tauto
  simp only [he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  exact multiples (mem_Icc.mp (mem_filter.mp hg).1).1 N J (fun h => f h g)

end

#print axioms multiples
#print axioms exchange
end GoldbachZfcReduction.LagOrder
