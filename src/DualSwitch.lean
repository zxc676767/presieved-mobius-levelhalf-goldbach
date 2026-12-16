import DualAbel
import DualScale

set_option autoImplicit false
namespace GoldbachZfcReduction.DualSwitch
noncomputable section
open Finset Real Paper7Cut RoughTail Filter DualAbel CoprimeKernel QuarterRange UniformTransfer
open scoped Classical

def term (D d e : ℕ) := if Odd e then (if D < d then w d else 0) else 0
def signed (D n : ℕ) := if Odd n then highPart n D else 0
def mass (D t : ℕ) := ∑ n ∈ Icc 1 t, signed D n

theorem divisors (D n : ℕ) :
    signed D n = ∑ e ∈ n.divisors, term D (n/e) e := by
  rw [← Nat.sum_divisorsAntidiagonal' (term D),Nat.sum_divisorsAntidiagonal (term D)]
  rw [signed,highPart,sum_filter]
  rw [show (if Odd n then (∑ d ∈ n.divisors, if D < d then weight d else 0) else 0) =
    ∑ d ∈ n.divisors, if Odd n then (if D < d then weight d else 0) else 0 by
      by_cases h : Odd n <;> simp [h]]
  refine sum_congr rfl fun d hd => ?_
  have hh : Odd n ↔ Odd d ∧ Odd (n/d) := by
    rw [← Nat.odd_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  simp only [hh,term,w]
  by_cases he : Odd (n/d) <;> by_cases ho : Odd d <;> simp [he,ho]

theorem exchange (D t : ℕ) :
    mass D t = ∑ e ∈ Icc 1 t, if Odd e then ∑ d ∈ Ioc D (t/e), w d else 0 := by
  simp only [mass,divisors]
  rw [CoprimeKernel.exchange t (fun e d => term D d e)]
  refine sum_congr rfl fun e he => ?_
  by_cases ho : Odd e
  · simp only [term,if_pos ho]
    rw [← sum_filter]
    have hs : (Icc 1 (t/e)).filter (fun d => D < d) = Ioc D (t/e) := by
      ext d; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
    rw [hs]
  · simp [term,ho]

theorem bound {T D t : ℕ} {B : ℝ} (hl : 1 ≤ log T) (hd : 1 ≤ D) (hu : t ≤ T)
    (hb : 0 ≤ B) (hw : ∀ u : ℕ, D ≤ u → |DualOdd.oddSum u| ≤ B) :
    |mass D t| ≤ 4*B*T*(log T)^2 := by
  rw [exchange]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht : ∑ e ∈ Icc 1 t, (e:ℝ)⁻¹ ≤ 2*log T := by
    apply (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hu)
      (fun _ _ _ => by positivity)).trans
    exact (DivisorTail.harmonic T).trans (by linarith)
  have hp : 0 ≤ 2*B*T*log T := by positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left ht hp).trans (le_of_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  split
  · apply (DualAbel.all hd hb hw ((Nat.div_le_self t e).trans hu)).trans
    have hv := (MertensBounds.quotient_le t e).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hu) (by positivity : 0 ≤ (e:ℝ)⁻¹))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ 2*B)) (by linarith : 0 ≤ log T)).trans (le_of_eq (by ring))
  · rw [abs_zero]
    positivity

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ t : ℕ, t ≤ T →
      |mass (start T) t| ≤ C * scale T A := by
  obtain ⟨B,hb,hB⟩ := DualScale.window (A:=A+2) (by linarith)
  refine ⟨4*B,by positivity,?_⟩
  filter_upwards [hB,absorb A] with T h ht
  intro t hu
  have hl : 0 < log T := by linarith [ht.2.1]
  apply (bound ht.2.1 (Nat.succ_pos _) hu (by positivity) h).trans
  rw [scale,Real.rpow_add hl,Real.rpow_two]
  exact le_of_eq (by field_simp; ring)

end

#print axioms divisors
#print axioms exchange
#print axioms bound
#print axioms uniform
end GoldbachZfcReduction.DualSwitch
