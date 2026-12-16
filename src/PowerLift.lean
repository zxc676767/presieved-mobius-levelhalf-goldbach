import PowerDensities

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerLift
noncomputable section
open Filter Finset Real WeightedPan Paper7Balanced Paper7PrimeRows ProperMass CollarReciprocal
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime vonMangoldt_le_log)

def primeInputs (X Y p : ℕ) := (Ioc Y ((X-2)/p)).filter Nat.Prime
def kernel (X p m : ℕ) := vonMangoldt (X-p*m) * vonMangoldt m
def inner (X Y p : ℕ) := ∑ m ∈ primeInputs X Y p, kernel X p m
def full (X Y p : ℕ) := ∑ m ∈ Ioc Y ((X-2)/p), kernel X p m

variable {X p Y m : ℕ}

theorem extent (hp : p ∈ active X Y) (hm : m ∈ Ioc Y ((X-2)/p)) :
    p*m ≤ X-2 ∧ 2 ≤ p*m := by
  have hpr := (mem_filter.mp hp).2.1
  exact ⟨by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le hpr.pos).mp (mem_Ioc.mp hm).2,
    hpr.two_le.trans (Nat.le_mul_of_pos_right _ (by linarith [(mem_Ioc.mp hm).1]))⟩

theorem map_pair (hp : p ∈ active X Y) (hm : m ∈ primeInputs X Y p) :
    X-p*m ∈ Icc 1 (X-2) ∧ p ∈ rows X Y (X-p*m) ∧
      term X Y (X-p*m) p = kernel X p m := by
  obtain ⟨hj,hq⟩ := mem_filter.mp hm
  obtain ⟨hu,hl⟩ := extent hp hj
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
  have he : X-(X-p*m) = p*m := by omega
  have hv : (X-(X-p*m))/p = m := by rw [he,Nat.mul_div_cancel_left _ hpr.pos]
  have hr : p ∈ rows X Y (X-p*m) :=
    mem_filter.mpr ⟨hi,hpr,he.symm ▸ dvd_mul_right p m,by rw [hv]; exact (mem_Ioc.mp hj).1,
      by rw [hv]; exact hq⟩
  have hn : X-p*m ∈ Icc 2 (X-2) := mem_Icc.mpr ⟨by omega,by omega⟩
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hr,?_⟩
  rw [(pair hn hr).2.2.2.2.2,kernel,vonMangoldt_apply_prime hq,hv]

theorem upper (X Y : ℕ) :
    (∑ p ∈ active X Y, inner X Y p) ≤ balanced X Y := by
  let U := fun p => (Icc 1 (X-2)).filter fun n => p ∈ rows X Y n
  have hi (p : ℕ) (hp : p ∈ active X Y) : inner X Y p ≤ ∑ n ∈ U p, term X Y n p := by
    let f := fun m => X-p*m
    have ht : Set.InjOn f (primeInputs X Y p) := by
      intro m hm k hk he
      have h1 := (extent hp (mem_filter.mp hm).1).1
      have h2 := (extent hp (mem_filter.mp hk).1).1
      change X-p*m = X-p*k at he
      exact Nat.eq_of_mul_eq_mul_left (mem_filter.mp hp).2.1.pos (by omega)
    have hs : (primeInputs X Y p).image f ⊆ U p := by
      intro n hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      exact mem_filter.mpr ⟨(map_pair hp hm).1,(map_pair hp hm).2.1⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
      (fun n h _ => (estimate (mem_filter.mp h).1 (mem_filter.mp h).2).1))
    rw [sum_image ht]
    exact (sum_congr rfl fun m hm => (map_pair hp hm).2.2.symm).le
  apply (sum_le_sum hi).trans
  simp only [U,sum_filter]
  rw [sum_comm,balanced]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun p hp _ => (estimate hn hp).1)

theorem lower (X Y p : ℕ) : weighted X Y p ≤ inner X Y p := by
  have hs : mates X Y p ⊆ primeInputs X Y p := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=kernel X p) hs
    (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))
  apply le_of_eq
  refine sum_congr rfl fun m h => ?_
  obtain ⟨_,hm,hn⟩ := mem_filter.mp h
  change log ((X-p*m:ℕ):ℝ) * log m = vonMangoldt (X-p*m) * vonMangoldt m
  rw [vonMangoldt_apply_prime hm,vonMangoldt_apply_prime hn]

theorem powers (hp : p ∈ active X Y) :
    0 ≤ full X Y p - inner X Y p ∧
      full X Y p - inner X Y p ≤ 8*(Nat.sqrt ((X-2)/p):ℝ)*log X := by
  rw [full,inner,primeInputs,sum_filter,← sum_sub_distrib]
  refine ⟨sum_nonneg (fun m _ => ?_),?_⟩
  · split
    · exact sub_nonneg.mpr le_rfl
    · exact sub_nonneg.mpr (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  have ht : (∑ m ∈ Ioc Y ((X-2)/p), proper m) ≤ 8*(Nat.sqrt ((X-2)/p):ℝ) := by
    have hs : Ioc Y ((X-2)/p) ⊆ Icc 1 ((X-2)/p) := fun _ h =>
      mem_Icc.mpr ⟨by linarith [(mem_Ioc.mp h).1],(mem_Ioc.mp h).2⟩
    apply (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => ProperMass.nonneg d)).trans
    linarith only [proper_mass ((X-2)/p),crude (Nat.sqrt ((X-2)/p))]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (log_natCast_nonneg X))
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  split
  · rw [sub_self]
    exact mul_nonneg (ProperMass.nonneg _) (log_natCast_nonneg _)
  · rename_i h
    obtain ⟨h1,h2⟩ := extent hp hm
    rw [sub_zero,kernel,PowerDensities.nonprime h,mul_comm]
    exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans (log_le_log
      (by exact_mod_cast (show 0 < X-p*m by omega)) (by exact_mod_cast Nat.sub_le X (p*m)))) vonMangoldt_nonneg

end

#print axioms extent
#print axioms map_pair
#print axioms upper
#print axioms lower
#print axioms powers
end GoldbachZfcReduction.PowerLift
