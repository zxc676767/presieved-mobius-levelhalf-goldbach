import CollarMass

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarCycles
noncomputable section
open Finset CollarMass

def packet (g : ℕ → ℕ → ℝ) (s : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ s, g p (n%p)

theorem invariant {s : Finset ℕ} (g : ℕ → ℕ → ℝ) {m n : ℕ}
    (h : Nat.ModEq (modulus s) m n) : packet g s m = packet g s n := by
  refine prod_congr rfl fun p hp => congrArg (g p) ?_
  exact h.of_dvd (dvd_prod_of_mem (fun p => p) hp)

theorem residues {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b)
    (g f : ℕ → ℝ) : ∑ n ∈ range (a*b), g (n%a)*f (n%b) =
      (∑ i ∈ range a, g i)*(∑ j ∈ range b, f j) := by
  rw [sum_mul_sum,← sum_product' (range a) (range b) (fun i j => g i * f j)]
  refine sum_bij' (fun n _ => (n%a,n%b)) (fun ij _ => (Nat.chineseRemainder hc ij.1 ij.2).val)
    (fun n _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),mem_range.mpr (Nat.mod_lt _ hb)⟩)
    (fun ij _ => mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne')) ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    have he := Nat.chineseRemainder_modEq_unique hc (Nat.mod_modEq n a).symm (Nat.mod_modEq n b).symm
    unfold Nat.ModEq at he
    rw [Nat.mod_eq_of_lt (mem_range.mp hn),
      Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hc _ _ ha.ne' hb.ne')] at he
    exact he.symm
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hu,hv⟩ := (Nat.chineseRemainder hc i j).property
    unfold Nat.ModEq at hu hv
    exact Prod.ext (hu.trans (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (hv.trans (Nat.mod_eq_of_lt (mem_range.mp hj)))

theorem full (g : ℕ → ℕ → ℝ) (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    ∑ n ∈ range (modulus s), packet g s n = ∏ p ∈ s, ∑ j ∈ range p, g p j := by
  induction s using Finset.induction_on with
  | empty => simp [modulus,packet]
  | @insert a s ha ih =>
    have hap := hp a (mem_insert_self _ _)
    have hs : ∀ p ∈ s, Nat.Prime p := fun p h => hp p (mem_insert_of_mem h)
    have hc : Nat.Coprime a (modulus s) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hap (hs q h)).mpr (fun he => ha (he.symm ▸ h))
    rw [show modulus (insert a s) = a*modulus s from prod_insert ha,prod_insert ha,← ih hs,
      ← residues hap.pos (pos hs) hc]
    apply sum_congr rfl
    intro n _
    rw [invariant g (Nat.mod_modEq n (modulus s))]
    exact prod_insert ha

theorem blocks (g : ℕ → ℕ → ℝ) (s : Finset ℕ) (k r : ℕ) :
    (∑ n ∈ range (k*modulus s+r), packet g s n) =
      k*(∑ n ∈ range (modulus s), packet g s n) + ∑ n ∈ range r, packet g s n := by
  have shift (l w : ℕ) : ∑ n ∈ range w, packet g s (l*modulus s+n) =
      ∑ n ∈ range w, packet g s n := by
    apply sum_congr rfl
    intro n _
    apply invariant
    simp [Nat.ModEq,Nat.add_mod]
  rw [sum_range_add,shift]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,shift,ih,Nat.cast_succ,add_mul,one_mul]

theorem incomplete {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) (g : ℕ → ℕ → ℝ) (N : ℕ)
    (B μ : ℝ) (hb : 0 ≤ B) (hm : 0 ≤ μ) (hg : ∀ n, packet g s n ≤ B)
    (ht : ∏ p ∈ s, ∑ j ∈ range p, g p j = (modulus s:ℝ)*μ) :
    ∑ n ∈ range N, packet g s n ≤ N*μ + (modulus s:ℝ)*B := by
  have he := blocks g s (N/modulus s) (N%modulus s)
  rw [Nat.div_add_mod' N (modulus s),full g s hp,ht] at he
  rw [he,← mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N (modulus s)) hm
  · apply (sum_le_sum fun n _ => hg n).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N (pos hp)).le) hb

end

#print axioms invariant
#print axioms residues
#print axioms full
#print axioms blocks
#print axioms incomplete
end GoldbachZfcReduction.CollarCycles
