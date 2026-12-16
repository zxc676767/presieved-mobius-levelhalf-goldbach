import LineKernel

set_option autoImplicit false
namespace GoldbachZfcReduction.LagGroup
noncomputable section
open Finset Real Filter LineKernel
open scoped Classical

open ArithmeticFunction (moebius isMultiplicative_moebius moebius_eq_zero_of_not_squarefree
  moebius_sq_eq_one_of_squarefree)

def factors (G p h : ℕ) :=
  (Icc 1 G).filter fun g => g ∣ h ∧ Squarefree g ∧ p.Coprime g

def kernel (p g k a : ℕ) : ℤ := moebius g * moebius (g*(a*(a+p*k)))

theorem coprime_step {a p k : ℕ} (hs : Squarefree (a*(a+p*k))) :
    a.Coprime k := by
  have hc := Nat.coprime_of_squarefree_mul hs
  have h1 := Nat.gcd_dvd_left a k
  have h2 : a.gcd k ∣ a+p*k := dvd_add h1 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  have ht := Nat.dvd_gcd h1 h2
  rw [hc.gcd_eq_one] at ht
  exact Nat.dvd_one.mp ht

theorem exact_factor {g d p h : ℕ} (hd : g ∣ d) (hh : g ∣ h)
    (hn : kernel p g (h/g) (d/g) ≠ 0) : d.gcd h = g := by
  have hs : Squarefree (d/g*(d/g+p*(h/g))) := by
    by_contra he
    have ht : ¬ Squarefree (g*(d/g*(d/g+p*(h/g)))) := fun hw => he hw.of_mul_right
    exact hn (by rw [kernel,moebius_eq_zero_of_not_squarefree ht,mul_zero])
  have he := Nat.gcd_mul_left g (d/g) (h/g)
  rwa [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' hh,(coprime_step hs).gcd_eq_one,mul_one] at he

theorem twist {g : ℕ} (hg : Squarefree g) (n : ℕ) :
    moebius g * moebius (g*n) =
      if Squarefree g ∧ g.Coprime n then moebius n else 0 := by
  by_cases hc : g.Coprime n
  · rw [if_pos ⟨hg,hc⟩,isMultiplicative_moebius.map_mul_of_coprime hc,← mul_assoc,← sq,
      moebius_sq_eq_one_of_squarefree hg,one_mul]
  have hn : ¬ Squarefree (g*n) := fun h => hc (Nat.coprime_of_squarefree_mul h)
  simp [moebius_eq_zero_of_not_squarefree hn,hc]

theorem split {d p : ℕ} (hd : 0 < d) (hc : d.Coprime p) (G h : ℕ) :
    (∑ g ∈ factors G p h, if g ∣ d then kernel p g (h/g) (d/g) else 0) =
      if d.gcd h ≤ G then LineKernel.reduced d p h else 0 := by
  have hg := Nat.gcd_pos_of_pos_left h hd
  have ha := Nat.gcd_dvd_left d h
  have hb := Nat.gcd_dvd_right d h
  have hp := hc.symm.of_dvd_right ha
  by_cases hv : d.gcd h ∈ factors G p h
  · rw [sum_eq_single_of_mem (d.gcd h) hv,if_pos ha,if_pos (mem_Icc.mp (mem_filter.mp hv).1).2]
    · exact twist (mem_filter.mp hv).2.2.1 _
    intro g hmem hne
    by_cases h0 : g ∣ d
    · rw [if_pos h0]
      exact Classical.byContradiction fun hn => hne (exact_factor h0 (mem_filter.mp hmem).2.1 hn).symm
    rw [if_neg h0]
  rw [sum_eq_zero]
  · by_cases h1 : d.gcd h ≤ G
    · have hs : ¬ Squarefree (d.gcd h) := fun hsf => hv
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨hg,h1⟩,hb,hsf,hp⟩)
      simp [LineKernel.reduced,h1,hs]
    rw [if_neg h1]
  intro g hmem
  by_cases h0 : g ∣ d
  · rw [if_pos h0]
    exact Classical.byContradiction fun hn => hv ((exact_factor h0 (mem_filter.mp hmem).2.1 hn).symm ▸ hmem)
  rw [if_neg h0]

end

#print axioms coprime_step
#print axioms exact_factor
#print axioms twist
#print axioms split
end GoldbachZfcReduction.LagGroup
