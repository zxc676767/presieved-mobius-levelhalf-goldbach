import CollarCycles

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarVariance
noncomputable section
open Finset CollarMass CollarCycles

variable {s t u : Finset ℕ} {h : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {R : ℕ}

structure Local (s : Finset ℕ) (g : ℕ → ℕ → ℝ) (h : ℕ → ℝ) : Prop where
  prime : ∀ p ∈ s, Nat.Prime p
  nonneg : ∀ p ∈ s, 0 ≤ h p
  bound : ∀ p ∈ s, ∀ i ∈ range p, |g p i| ≤ p
  center : ∀ p ∈ s, ∑ i ∈ range p, g p i = 0
  square : ∀ p ∈ s, ∑ i ∈ range p, g p i * g p i = p*h p

def cross (g : ℕ → ℕ → ℝ) (t u : Finset ℕ) (p i : ℕ) :=
  (if p ∈ t then g p i else 1) * (if p ∈ u then g p i else 1)

theorem combine (g : ℕ → ℕ → ℝ) (t u : Finset ℕ) (n : ℕ) :
    packet (cross g t u) (t ∪ u) n = packet g t n * packet g u n := by
  have h1 : (t ∪ u).filter (fun p => p ∈ t) = t := by ext; simp [or_and_right]
  have h2 : (t ∪ u).filter (fun p => p ∈ u) = u := by ext; simp [or_and_right]
  rw [packet]
  simp only [cross,prod_mul_distrib,← prod_filter,h1,h2]
  rfl

theorem mean (H : Local s g h) (ht : t ⊆ s) (hu : u ⊆ s) :
    ∏ p ∈ t ∪ u, ∑ i ∈ range p, cross g t u p i =
      (modulus (t ∪ u):ℝ) * (if t=u then ∏ p ∈ t, h p else 0) := by
  by_cases he : t=u
  · subst u
    rw [if_pos rfl,union_idempotent,modulus,Nat.cast_prod,← prod_mul_distrib]
    exact prod_congr rfl fun p hp => by simpa only [cross,if_pos hp] using H.square p (ht hp)
  have hw : ∃ p ∈ t ∪ u, p ∉ t ∨ p ∉ u := by
    by_contra! bad
    exact he (Subset.antisymm (fun p hp => (bad p (mem_union_left _ hp)).2)
      (fun p hp => (bad p (mem_union_right _ hp)).1))
  obtain ⟨p,hp,hq⟩ := hw
  rw [if_neg he,mul_zero]
  apply prod_eq_zero hp
  have hz := H.center p (union_subset ht hu hp)
  rcases hq with hq|hq
  · have hf := (mem_union.mp hp).resolve_left hq
    simpa only [cross,if_neg hq,if_pos hf,one_mul] using hz
  · have hf := (mem_union.mp hp).resolve_right hq
    simpa only [cross,if_neg hq,if_pos hf,mul_one] using hz

theorem corr (H : Local s g h) (ht : t ∈ parts s R) (hu : u ∈ parts s R) (N : ℕ) :
    (∑ n ∈ range N, packet g t n * packet g u n) ≤
      N*(if t=u then ∏ p ∈ t, h p else 0) + (R:ℝ)^4 := by
  have ht' := mem_powerset.mp (mem_filter.mp ht).1
  have hu' := mem_powerset.mp (mem_filter.mp hu).1
  have hp : ∀ p ∈ t ∪ u, Nat.Prime p := fun p h => H.prime p (union_subset ht' hu' h)
  have hd : modulus (t ∪ u) ≤ R^2 := by
    have hh : 0 < modulus (t ∩ u) := pos fun p h => H.prime p (ht' (mem_inter.mp h).1)
    apply (Nat.le_mul_of_pos_right _ hh).trans
    rw [modulus,modulus,prod_union_inter,sq]
    exact Nat.mul_le_mul (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have hb (v : Finset ℕ) (hv : v ∈ parts s R) (n : ℕ) : |packet g v n| ≤ R := by
    have hv' := mem_powerset.mp (mem_filter.mp hv).1
    apply le_trans _ (show (modulus v:ℝ) ≤ R by exact_mod_cast (mem_filter.mp hv).2)
    rw [packet,abs_prod,modulus,Nat.cast_prod]
    exact prod_le_prod (fun _ _ => abs_nonneg _) fun p h =>
      H.bound _ (hv' h) _ (mem_range.mpr (Nat.mod_lt _ (H.prime p (hv' h)).pos))
  have hm : 0 ≤ (if t=u then ∏ p ∈ t, h p else 0) := by
    split
    · exact prod_nonneg (fun p h => H.nonneg p (ht' h))
    exact le_rfl
  have hh := incomplete hp (cross g t u) N ((R:ℝ)^2) _ (sq_nonneg _) hm
    (fun n => by
      rw [combine,sq]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hb _ ht _) (hb _ hu _) (abs_nonneg _) (Nat.cast_nonneg _))) (mean H ht' hu')
  simp only [combine] at hh
  apply hh.trans
  apply add_le_add_left
  rw [show (R:ℝ)^4 = (R:ℝ)^2*R^2 by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)

theorem positive (H : Local s g h) (hr : 1 ≤ R) : 1 ≤ mass s R h := by
  have he : ∅ ∈ parts s R := by simp [parts,modulus,hr]
  have hn (t : Finset ℕ) (ht : t ∈ parts s R) : 0 ≤ ∏ p ∈ t, h p :=
    prod_nonneg fun p h => H.nonneg _ (mem_powerset.mp (mem_filter.mp ht).1 h)
  simpa using single_le_sum hn he

theorem variance (H : Local s g h) (R N : ℕ) :
    ∑ n ∈ range N, (∑ t ∈ parts s R, packet g t n)^2 ≤ N*mass s R h + (R:ℝ)^6 := by
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  have hi (t : Finset ℕ) (ht : t ∈ parts s R) :
      (∑ n ∈ range N, ∑ u ∈ parts s R, packet g t n * packet g u n) ≤
        N*(∏ p ∈ t, h p) + (parts s R).card*(R:ℝ)^4 := by
    rw [sum_comm]
    apply (sum_le_sum fun u hu => corr H ht hu N).trans
    rw [sum_add_distrib,← mul_sum,sum_ite_eq,if_pos ht,sum_const,nsmul_eq_mul]
  apply (sum_le_sum hi).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mass]
  apply add_le_add_left
  have hc := cardinal H.prime R
  rw [show (R:ℝ)^6 = R*(R* (R:ℝ)^4) by ring]
  exact mul_le_mul (by exact_mod_cast hc)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) (by positivity) (by positivity)

theorem sieve (H : Local s g h) (hr : 1 ≤ R) {N : ℕ} {v : Finset ℕ}
    (hv : v ⊆ range N) (hs : ∀ n ∈ v, ∀ p ∈ s, g p (n%p) = h p) :
    v.card * mass s R h ≤ (N:ℝ)+ (R:ℝ)^6 := by
  have ht (n : ℕ) (hn : n ∈ v) : (mass s R h)^2 = (∑ t ∈ parts s R, packet g t n)^2 := by
    congr 1
    apply sum_congr rfl
    intro t h
    exact prod_congr rfl fun p hp => (hs n hn p (mem_powerset.mp (mem_filter.mp h).1 hp)).symm
  have hu := (sum_congr rfl ht).le.trans ((sum_le_sum_of_subset_of_nonneg hv
    (fun _ _ _ => sq_nonneg _)).trans (variance H R N))
  rw [sum_const,nsmul_eq_mul] at hu
  have h1 := positive H hr
  apply le_of_mul_le_mul_right _ (show 0 < mass s R h by linarith)
  linarith only [hu,le_mul_of_one_le_right (by positivity : 0 ≤ (R:ℝ)^6) h1]

end

#print axioms combine
#print axioms mean
#print axioms corr
#print axioms positive
#print axioms variance
#print axioms sieve
end GoldbachZfcReduction.CollarVariance
