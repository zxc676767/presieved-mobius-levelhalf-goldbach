import Paper7Ordinary
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/- Harmonic comparison with a real argument X/d and exact integer quotient. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.AnchorHarmonic
noncomputable section
open Finset Real CoprimeKernel SquareMain LogMoment
open ArithmeticFunction (coe_mul_zeta_apply)

def harm (u : ℕ) := ∑ k ∈ Icc 1 u, (k:ℝ)⁻¹
def kernelSum (X u : ℕ) := ∑ n ∈ Icc 1 u, H X n / (n:ℝ)
def conv (X T : ℕ) := ∑ d ∈ Icc 1 T, coeff X 1 d * harm (X/d)

theorem approx {X d : ℕ} (hd : 0 < d) (hx : d ≤ X) :
    |harm (X/d) - (log X + eulerMascheroniConstant - log d)| ≤ 2*(d:ℝ)/X := by
  let q := X/d
  have hq : 0 < q := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hx : 1*d ≤ X)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hx' : (0:ℝ) < X := by exact_mod_cast hd.trans_le hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : (q:ℝ) ≤ (X:ℝ)/d := by
    rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self X d
  have h2 : (X:ℝ)/d ≤ (q:ℝ)+1 := by
    rw [div_le_iff₀ hd']
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (X/d))).le
  have h3 := log_le_log hq' h1
  have h4 := log_le_log (div_pos hx' hd') h2
  have h5 := log_le_sub_one_of_pos (div_pos (show (0:ℝ) < q+1 by positivity) hq')
  rw [log_div (by positivity) hq'.ne'] at h5
  have h6 : ((q:ℝ)+1)/q-1 ≤ 2*(d:ℝ)/X := by
    rw [div_sub_one hq'.ne',div_le_div_iff₀ hq' hx']
    rw [div_le_iff₀ hd'] at h2
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have ha := eulerMascheroniSeq_lt_eulerMascheroniConstant q
  have hb := eulerMascheroniConstant_lt_eulerMascheroniSeq' q
  rw [eulerMascheroniSeq] at ha
  rw [eulerMascheroniSeq',if_neg hq.ne'] at hb
  rw [log_div hx'.ne' hd'.ne'] at h3 h4
  have hr : harm (X/d) = (harmonic q:ℝ) := by
    simp only [harm,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,q]
  rw [hr]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exact_sum (X : ℕ) : kernelSum X X = conv X X := by
  have ha : ∀ d : ℕ, 0 < d → coeff X 1 d = G X d / (d:ℝ) := by
    intro d hd
    rw [coeff,one_mul,LevelHalf.localFactor,g_apply]
    split
    · have h1 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [div_right_comm,mul_div_cancel_right₀ _ h1,div_eq_mul_inv]
    · simp
  unfold kernelSum conv
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, coeff X 1 d * (↑(n/d:ℕ):ℝ)⁻¹ := by
      refine sum_congr rfl fun n hn => ?_
      rw [euler,coe_mul_zeta_apply,sum_div]
      refine sum_congr rfl fun d hd => ?_
      rw [ha d (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (mem_Icc.mp hn).1),
        ← div_eq_mul_inv,div_div,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = _ := by
      rw [exchange X (fun d k => coeff X 1 d * (k:ℝ)⁻¹)]
      simp only [harm,mul_sum]

end

#print axioms approx
#print axioms exact_sum
end GoldbachZfcReduction.AnchorHarmonic
