import CoprimeKernel

/- The factor 2 is included in the exceptional set for all parities of m. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.KernelSupport
noncomputable section
open Finset CoprimeKernel

def exceptional (m : ℕ) :=
  (2*m).primeFactors.powerset.image (fun s => ∏ p ∈ s, p)

def shared (m a : ℕ) := ∏ p ∈ a.primeFactors with p ∣ 2*m, p

theorem shared_mem {m : ℕ} (hm : 0 < m) (a : ℕ) : shared m a ∈ exceptional m := by
  refine mem_image.mpr ⟨a.primeFactors.filter (fun p => p ∣ 2*m),mem_powerset.mpr ?_,rfl⟩
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h1,h2,by positivity⟩

theorem divides (m a : ℕ) : shared m a ∣ a := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd a)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem local_unit (m : ℕ) {p : ℕ} (hp : p.Prime) : |factor m p| ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [factor]
  split
  · simp
  · rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith : 0 < (p:ℝ)-1),
      div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    linarith

theorem product_unit (m : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, |factor m p|) ≤ 1 := by
  simpa only [prod_const_one] using prod_le_prod
    (fun p (_ : p ∈ s) => abs_nonneg (factor m p)) (fun p hp => local_unit m (h p hp))

theorem kernel_unit (m : ℕ) {n : ℕ} (hn : 0 < n) : |H m n| ≤ 1 := by
  rw [H,ArithmeticFunction.prodPrimeFactors_apply hn.ne',abs_prod]
  exact product_unit _ _ fun _ hp => Nat.prime_of_mem_primeFactors hp

theorem smaller (m : ℕ) {a n : ℕ} (ha : 0 < a) (hn : 0 < n) (h : a ∣ n) :
    |H m n| ≤ |H m a| := by
  have hs := Nat.primeFactors_mono h hn.ne'
  rw [H,ArithmeticFunction.prodPrimeFactors_apply hn.ne',
    ArithmeticFunction.prodPrimeFactors_apply ha.ne',abs_prod,abs_prod,
    ← prod_sdiff hs (f:=fun p => |factor m p|)]
  exact mul_le_of_le_one_left (prod_nonneg (fun _ _ => abs_nonneg _))
    (product_unit _ _ fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)

theorem local_square (m : ℕ) {p : ℕ} (hp : p.Prime) :
    (p:ℝ)*|factor m p|^2 ≤ if p ∣ 2*m then (p:ℝ) else 1 := by
  split
  · have h := local_unit m hp
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith [abs_nonneg (factor m p)])
  · next hn =>
    have h1 : ¬ p ∣ m := fun h => hn (dvd_mul_of_dvd_right h 2)
    have h2 : p ≠ 2 := fun h => hn (by rw [h]; exact dvd_mul_right _ _)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
    rw [factor,if_neg h1,sq_abs,div_pow,← mul_div_assoc,div_le_iff₀
      (sq_pos_of_pos (by linarith) : 0 < ((p:ℝ)-1)^2)]
    nlinarith

theorem square {a : ℕ} (ha : Squarefree a) (m : ℕ) :
    (a:ℝ)*|H m a|^2 ≤ shared m a := by
  have he := prod_le_prod (s:=a.primeFactors)
    (fun p _ => mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (sq_nonneg |factor m p|))
    (fun p hp => local_square m (Nat.prime_of_mem_primeFactors hp))
  rw [prod_mul_distrib,prod_pow,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ha] at he
  rw [H,ArithmeticFunction.prodPrimeFactors_apply ha.ne_zero,abs_prod,shared,Nat.cast_prod,prod_filter]
  exact he

theorem point {a b : ℕ} (ha : Squarefree a) (hb : 0 < b) (m : ℕ) :
    |H m (b^2*a)| * Real.sqrt (↑(b^2*a:ℕ):ℝ) ≤ (b:ℝ)*shared m a := by
  have ha' := Nat.pos_of_ne_zero ha.ne_zero
  have hp := Nat.mul_pos (pow_pos hb 2) ha'
  have hu := smaller m ha' hp (dvd_mul_left a (b^2))
  have hk : (1:ℝ) ≤ shared m a := by exact_mod_cast Nat.pos_of_dvd_of_pos (divides m a) ha'
  have hv : (a:ℝ)*|H m (b^2*a)|^2 ≤ (shared m a:ℝ)^2 := by
    apply le_trans _ (show (shared m a:ℝ) ≤ (shared m a:ℝ)^2 by nlinarith)
    apply le_trans _ (square ha m)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (b:ℝ))]

end

#print axioms shared_mem
#print axioms divides
#print axioms local_unit
#print axioms product_unit
#print axioms kernel_unit
#print axioms smaller
#print axioms local_square
#print axioms square
#print axioms point
end GoldbachZfcReduction.KernelSupport
