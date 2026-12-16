import Paper4MainError
import BVInduction

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Principal
noncomputable section
open Finset Real Paper4MainError PairDeletion
open ArithmeticFunction (moebius vonMangoldt vonMangoldt_nonneg)
open scoped Classical
variable {q : ℕ} [NeZero q]

/-- A nontrivial subgroup of multiples contributes zero to the first frequency. -/
theorem multiples {d : ℕ} (hd : d ∣ q) :
    (∑ x : ZMod q, if d ∣ x.val then ZMod.stdAddChar x else 0) =
      if d = q then 1 else 0 := by
  by_cases he : d = q
  · subst d
    have hh : ∀ x : ZMod q, q ∣ x.val ↔ x = 0 := by
      intro x
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,ZMod.natCast_zmod_val]
    simp only [hh,ite_true,sum_ite_eq',mem_univ,AddChar.map_zero_eq_one]
  rw [if_neg he]
  let f := fun x : ZMod q => if d ∣ x.val then ZMod.stdAddChar x else 0
  have hv : (ZMod.stdAddChar (d:ZMod q)) ≠ 1 := by
    intro h
    rw [← (ZMod.stdAddChar (N:=q)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff,
      ZMod.natCast_zmod_eq_zero_iff_dvd] at h
    exact he (Nat.dvd_antisymm hd h)
  have ht : (∑ x, f x) * ZMod.stdAddChar (d:ZMod q) = ∑ x, f x := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (d:ZMod q)) _ _ ?_
    intro x
    have hu : d ∣ (x + (d:ZMod q)).val ↔ d ∣ x.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd,
        ZMod.natCast_val,ZMod.natCast_val,ZMod.cast_add hd,ZMod.cast_natCast hd,
        ZMod.natCast_self,add_zero]
    change f x * _ = f (x + (d:ZMod q))
    simp only [f,hu,AddChar.map_add_eq_mul,ite_mul,zero_mul]
  exact (mul_eq_zero.mp (show (∑ x, f x) * (ZMod.stdAddChar (d:ZMod q) - 1) = 0 by
    rw [mul_sub,ht,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hv)

theorem sieve (x : ZMod q) :
    (∑ d ∈ q.divisors, if d ∣ x.val then (moebius d:ℂ) else 0) =
      if IsUnit x then 1 else 0 := by
  have hp := NeZero.pos q
  have he : q.divisors.filter (fun d => d ∣ x.val) = (x.val.gcd q).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    rw [and_iff_left hp.ne',and_iff_left (Nat.gcd_pos_of_pos_right _ hp).ne',and_comm]
  have hi : IsUnit x ↔ x.val.gcd q = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one,← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  rw [← sum_filter,he]
  simp only [hi]
  have hh := sum_moebius_divisors (x.val.gcd q)
  split <;> rename_i h
  · rw [if_pos h] at hh
    exact_mod_cast hh
  · rw [if_neg h] at hh
    exact_mod_cast hh

/-- This includes the modulus one. -/
theorem principal (q : ℕ) [NeZero q] : ram q = (moebius q:ℂ) := by
  let f := fun x : ZMod q => (if IsUnit x then (1:ℂ) else 0) * ZMod.stdAddChar x
  have he : ram q = ∑ x, f x := by
    refine Fintype.sum_of_injective Units.val Units.ext _ _ ?_ ?_
    · intro x hx
      simp [f,show ¬ IsUnit x by rintro ⟨u,rfl⟩; exact hx ⟨u,rfl⟩]
    · intro u
      simp [f,u.isUnit]
  rw [he]
  simp only [f,← sieve,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ d ∈ q.divisors, (moebius d:ℂ) * (if d=q then 1 else 0) := by
      refine sum_congr rfl fun d hd => ?_
      rw [← multiples (Nat.mem_divisors.mp hd).1,mul_sum]
      exact sum_congr rfl fun x _ => by by_cases h : d ∣ x.val <;> simp [h]
    _ = _ := by
      rw [sum_eq_single_of_mem q (Nat.mem_divisors.mpr ⟨dvd_refl q,NeZero.ne q⟩)
        (fun d _ h => by simp [h])]
      simp

theorem principal_bound (q : ℕ) [NeZero q] : ‖ram q‖ ≤ 1 := by
  rw [principal,Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))

theorem omitted_bound {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ log N) (hq : q ≤ N)
    {F : ℝ} (hf : 0 ≤ F) {b : ℕ → ℂ}
    (hb : ∀ n, ‖b n‖ ≤ F * vonMangoldt n) (a : ZMod q) :
    ‖omitted (domain (2*N)) b a‖ ≤ 6*F*(log N)^2 := by
  let G := fun p n : ℕ => if p ∣ n then vonMangoldt n else 0
  have hG : ∀ p n, 0 ≤ G p n := fun _ _ => ite_nonneg vonMangoldt_nonneg le_rfl
  have hp := NeZero.pos q
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ n ∈ domain (2*N),
    F * ∑ p ∈ q.primeFactors, G p n) (sum_le_sum ?_) ?_)
  · intro n _
    by_cases h : IsUnit (n:ZMod q)
    · rw [if_pos h,norm_zero]
      exact mul_nonneg hf (sum_nonneg fun p _ => hG p n)
    · obtain ⟨p,hp',h1,h2⟩ := BadModulus.common_prime (show ¬ Nat.Coprime q n by
        exact fun hc => h ((ZMod.isUnit_iff_coprime n q).mpr hc.symm))
      rw [if_neg h,norm_mul,AddChar.norm_apply,mul_one]
      have hs := single_le_sum (f:=fun p => G p n) (fun p _ => hG p n)
        (Nat.mem_primeFactors.mpr ⟨hp',h1,hp.ne'⟩)
      change G p n ≤ _ at hs
      rw [show G p n = vonMangoldt n by simp [G,h2]] at hs
      exact (hb n).trans (mul_le_mul_of_nonneg_left hs hf)
  rw [← mul_sum,sum_comm]
  have hlog : log ((2*N:ℕ):ℝ) ≤ 2*log N := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hm : (∑ p ∈ q.primeFactors, ∑ n ∈ domain (2*N), G p n) ≤
      (q.primeFactors.card:ℝ)*(2*log N) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p h => ?_
    have hh := BVInduction.charge (Nat.prime_of_mem_primeFactors h)
      (by omega : 1 ≤ 2*N) (le_refl _)
    exact (sum_le_sum_of_subset_of_nonneg
      (show domain (2*N) ⊆ Icc 1 (2*N) from fun n hn =>
        mem_Icc.mpr ⟨(inside.mp hn).1,(inside.mp hn).2.le⟩) (fun n _ _ => hG p n)).trans
      (hh.trans hlog)
  refine (mul_le_mul_of_nonneg_left hm hf).trans ?_
  have hc : (q.primeFactors.card:ℝ) ≤ 3*log N := by linarith [BVArithmetic.count hl hp hq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith :
    0 ≤ 2*log N)) hf).trans (by exact le_of_eq (by ring))

end

#print axioms multiples
#print axioms sieve
#print axioms principal
#print axioms principal_bound
#print axioms omitted_bound
end GoldbachZfcReduction.Paper4Principal
