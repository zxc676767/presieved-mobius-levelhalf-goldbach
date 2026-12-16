import ShiftWave
import Paper7Joint

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftPhase
noncomputable section
open Finset Real Paper7Davenport ReflectionWave Paper7Cut RoughTail
open scoped Classical

def term (α : ℝ) (d : ℕ) := (log d:ℂ)*twist α d

theorem fract (α : ℝ) (d : ℕ) : phase (d*α) = phase (d*Int.fract α) := by
  have hi : phase ((d:ℝ)*⌊α⌋) = 1 := by
    unfold phase
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I ((d:ℤ)*⌊α⌋) using 2
    push_cast
    ring
  rw [show (d:ℝ)*α = (d:ℝ)*Int.fract α + d*⌊α⌋ by unfold Int.fract; ring,
    ← ReflectionWave.add,hi,mul_one]

theorem exchange (T : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Icc 1 T, ∑ e ∈ n.divisors, f e (n/e)) =
      ∑ e ∈ Icc 1 T, ∑ d ∈ Icc 1 (T/e), f e d := by
  apply Complex.ext
  · simp only [Complex.re_sum]
    exact CoprimeKernel.exchange T (fun e d => (f e d).re)
  · simp only [Complex.im_sum]
    exact CoprimeKernel.exchange T (fun e d => (f e d).im)

def piece (D : ℕ) (α : ℝ) (e d : ℕ) :=
  if D < d then term (Int.fract (e*α)) d else 0

theorem single (D n : ℕ) (α : ℝ) :
    (highPart n D:ℂ) * phase (n*α) = -∑ e ∈ n.divisors, piece D α e (n/e) := by
  rw [← Nat.sum_divisorsAntidiagonal (piece D α),Nat.sum_divisorsAntidiagonal' (piece D α)]
  rw [highPart,Complex.ofReal_sum,sum_mul,sum_filter,← sum_neg_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hh : (d:ℝ) * ((↑(n/d:ℕ):ℝ)*α) = n*α := by
    rw [← mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  by_cases h : D < d
  · simp only [piece,term,twist,if_pos h,← fract,hh,weight,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  simp [piece,h]

theorem decompose (T D : ℕ) (α : ℝ) :
    ShiftWave.wave T D α =
      -∑ e ∈ Icc 1 T, ∑ d ∈ Ioc D (T/e), term (Int.fract (e*α)) d := by
  simp only [ShiftWave.wave,ShortProjection.F,SievePolynomial.poly,single,sum_neg_distrib]
  rw [exchange T (piece D α)]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  have hs : (Icc 1 (T/e)).filter (fun d => D < d) = Ioc D (T/e) := by
    ext d; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
  rw [← hs,sum_filter]
  rfl

theorem interval {M D : ℕ} (hd : D ≤ M) (α : ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hp : ∀ n ≤ M, ‖∑ j ∈ Icc 1 n, twist α j‖ ≤ K) :
    ‖∑ d ∈ Ioc D M, term α d‖ ≤ 4*log M*K := by
  have hs : Icc 1 M = Icc 1 D ∪ Ioc D M := by
    ext X; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  have hdis : Disjoint (Icc 1 D) (Ioc D M) := by rw [disjoint_left]; simp; omega
  have he : logSum (twist α) M = logSum (twist α) D + ∑ d ∈ Ioc D M, term α d := by
    rw [logSum,hs,sum_union hdis]; rfl
  rw [← sub_eq_of_eq_add' he]
  apply (norm_sub_le _ _).trans
  have hl : log D ≤ log M := by
    by_cases h : D=0
    · simp [h,log_natCast_nonneg]
    exact log_le_log (by positivity) (by exact_mod_cast hd)
  linarith only [log_bound (twist α) M hp,log_bound (twist α) D (fun n hn => hp n (hn.trans hd)),
    mul_le_mul_of_nonneg_right hl hk]

end

#print axioms fract
#print axioms exchange
#print axioms single
#print axioms decompose
#print axioms interval
end GoldbachZfcReduction.ShiftPhase
