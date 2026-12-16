import PowerAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerDensities
noncomputable section
open Finset Real PowerLogMass ProperMass PowerAbel CollarReciprocal WeightedPan
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime vonMangoldt_ne_zero_iff)

def factor (X d : ℕ) : ℝ :=
  if d.Prime ∧ ¬ d ∣ X then log d / ((d:ℝ)-1) else 0

def removed (X d : ℕ) : ℝ :=
  proper d + if d ∈ X.primeFactors then log d else 0

variable {X Y d n : ℕ}

theorem nonprime {d : ℕ} (hd : ¬d.Prime) : proper d = vonMangoldt d := by
  by_cases h : vonMangoldt d = 0
  · simp [proper,h]
  have hs : ¬ Squarefree d := fun hs =>
    hd (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,vonMangoldt_ne_zero_iff.mp h⟩)
  simp [proper,bad,hs]

theorem removed_pos (X d : ℕ) : 0 ≤ removed X d :=
  add_nonneg (nonneg d) (by split <;> simp [log_natCast_nonneg])

theorem removed_mass (hx : 0 < X) (Y n : ℕ) :
    ∑ d ∈ Ioc Y n, removed X d ≤ 8*(Nat.sqrt n:ℝ) + log X := by
  have hp : ∑ p ∈ X.primeFactors, log p ≤ log X := by
    rw [← log_prod X.primeFactors (fun p : ℕ => (p:ℝ))
      (fun p h => by change (p:ℝ) ≠ 0; exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero),← Nat.cast_prod]
    have ht := CollarMass.pos (s:=X.primeFactors) fun _ h => Nat.prime_of_mem_primeFactors h
    exact log_le_log (by exact_mod_cast ht)
      (by exact_mod_cast Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X))
  unfold removed
  rw [sum_add_distrib,← sum_filter]
  apply add_le_add
  · have hs : Ioc Y n ⊆ Icc 1 n := fun d h =>
      mem_Icc.mpr ⟨by linarith [(mem_Ioc.mp h).1],(mem_Ioc.mp h).2⟩
    apply (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => nonneg d)).trans
    linarith only [proper_mass n,crude (Nat.sqrt n)]
  · exact (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun d _ _ => log_natCast_nonneg d)).trans hp

theorem losses (hx : 0 < X) (hy : 1 ≤ Y) (hd : Y < d) :
    vonMangoldt d / (d:ℝ) - factor X d ≤ removed X d / (Y:ℝ) ∧
    factor X d - vonMangoldt d / (d:ℝ) ≤ vonMangoldt d / (d:ℝ) / Y := by
  have hY : (0:ℝ) < Y := by exact_mod_cast hy
  have hd' : (Y:ℝ)+1 ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hd1 : 0 < (d:ℝ)-1 := by linarith
  have h0 : 0 ≤ vonMangoldt d / (d:ℝ) := div_nonneg vonMangoldt_nonneg hd0.le
  by_cases h : d.Prime ∧ ¬ d ∣ X
  · rw [factor,if_pos h,vonMangoldt_apply_prime h.1]
    have hl := log_natCast_nonneg d
    refine ⟨(sub_nonpos.mpr (div_le_div_of_nonneg_left hl hd1 (by linarith))).trans
      (div_nonneg (removed_pos X d) hY.le),?_⟩
    rw [show log d / ((d:ℝ)-1) - log d / (d:ℝ) = log d / (d:ℝ) / ((d:ℝ)-1) by
      field_simp; ring]
    exact div_le_div_of_nonneg_left (div_nonneg hl hd0.le) hY (by linarith)
  rw [factor,if_neg h,sub_zero,zero_sub]
  refine ⟨?_,(neg_nonpos.mpr h0).trans (div_nonneg h0 hY.le)⟩
  apply (div_le_div_of_nonneg_left vonMangoldt_nonneg hY (by linarith : (Y:ℝ) ≤ d)).trans
  apply div_le_div_of_nonneg_right _ hY.le
  unfold removed
  by_cases hp : d.Prime
  · have hw : d ∈ X.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,by tauto,hx.ne'⟩
    rw [if_pos hw,vonMangoldt_apply_prime hp]
    exact le_add_of_nonneg_left (nonneg _)
  rw [nonprime hp]
  exact le_add_of_nonneg_right (by split <;> simp [log_natCast_nonneg])

theorem density (hx : 0 < X) (hy : 2 ≤ Y) (hn : Y ≤ n) (hu : n ≤ X)
    (hs : (Nat.sqrt n:ℝ) ≤ 2*Y) (hl : log X ≤ Y) :
    |error (factor X) Y n| ≤ 25 := by
  have hy1 : 1 ≤ Y := by omega
  have hy2 : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have hY : (0:ℝ) < Y := by linarith
  have h1 := sum_le_sum (s:=Ioc Y n) fun d h => (losses hx hy1 (mem_Ioc.mp h).1).1
  have h2 := sum_le_sum (s:=Ioc Y n) fun d h => (losses hx hy1 (mem_Ioc.mp h).1).2
  rw [sum_sub_distrib,← sum_div] at h1 h2
  have hr : (∑ d ∈ Ioc Y n, removed X d) / (Y:ℝ) ≤ 17 :=
    (div_le_iff₀ hY).mpr (by linarith only [removed_mass hx Y n,hs,hl])
  have hi := abs_le.mp (interval hy1 hn)
  have h3 := log_le_log (by exact_mod_cast hy1.trans hn : (0:ℝ) < n) (by exact_mod_cast hu : (n:ℝ) ≤ X)
  have hm : (∑ d ∈ Ioc Y n, vonMangoldt d / (d:ℝ)) / (Y:ℝ) ≤ 5 :=
    (div_le_iff₀ hY).mpr (by linarith only [hi.2,h3,hl,hy2,log_natCast_nonneg Y])
  rw [error,abs_le]
  constructor <;> linarith only [h1,h2,hi.1,hi.2,hr,hm]

end

#print axioms nonprime
#print axioms removed_pos
#print axioms removed_mass
#print axioms losses
#print axioms density
end GoldbachZfcReduction.PowerDensities
