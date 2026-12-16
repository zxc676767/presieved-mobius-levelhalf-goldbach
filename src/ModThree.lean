import Paper7Normalized

/- Recover both reduced classes modulo 3 at the same prefix n.
   The two targets are even, and neither is divisible by 3. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ModThree
noncomputable section
open Finset Filter ProgressionBridge Paper7Ordinary SquareScales UniformTransfer
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def psi (n : ℕ) := ∑ i ∈ Icc 1 n, vonMangoldt i
def err (n : ℕ) := psi n - n

theorem classes (n : ℕ) :
    psi n = prefixSum (6*n+2) 3 n + prefixSum (6*n+4) 3 n + prefixSum (3*n) 3 n := by
  simp only [psi,prefixSum,sum_filter,← sum_add_distrib,Nat.ModEq]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | ring

theorem exceptional {n : ℕ} (hn : 1 ≤ n) :
    |prefixSum (3*n) 3 n| ≤ Real.log (3*n:ℕ) := by
  let s := (Icc 1 n).filter (fun i => Nat.ModEq 3 i (3*n))
  have ht : ∀ i ∈ s, i ≤ 3*n ∧ Nat.ModEq 3 i (3*n) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp h1).2.trans (by omega),h2⟩
  have hv : ¬ Nat.Coprime 3 (3*n) := by simp [Nat.Coprime,Nat.gcd_mul_right]
  have h0 : 0 ≤ prefixSum (3*n) 3 n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [abs_of_nonneg h0]
  exact BadModulus.psi_nonunit (by omega : 1 ≤ 3*n) hv s ht

theorem level_three (A : ℝ) : ∀ᶠ X : ℕ in atTop, 3 ≤ level X A := by
  filter_upwards [margin (2*A+22) (1/4) (by norm_num),margin 0 (1/4) (by norm_num),
    eventually_ge_atTop 2] with X ht hu hx
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := Real.log_pos hp
  have hx' : (0:ℝ) < X := by linarith
  rw [Real.rpow_zero] at hu
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow,show (1:ℝ)/2=1/4+1/4 by norm_num,
    Real.rpow_add hx']
  change (↑(3:ℕ):ℝ)*(Real.log X)^(2*A+22) ≤ root X (1/4)*root X (1/4)
  norm_num
  nlinarith

theorem cell {X n : ℕ} {A B : ℝ} {F : ℕ → ℝ} (hl : 3 ≤ level X A)
    (hf : PrefixInput X (level X A) (2*A+5) B F) (hn : n ≤ X) (hu : Nat.Coprime 3 X) :
    |prefixSum X 3 n - (n:ℝ)/2| ≤ B * scale X (2*A+5+1) := by
  have h3 := mem_Icc.mpr (show 2 ≤ 3 ∧ 3 ≤ level X A from ⟨by decide,hl⟩)
  have ht := hf.bounds.coprime 3 h3 hu n hn
  have hv : Nat.totient 3 = 2 := by decide
  rw [LevelHalf.localFactor,if_pos hu,hv,Nat.cast_ofNat,← div_eq_mul_inv] at ht
  exact ht.trans ((single_le_sum (fun i hi => hf.bounds.nonneg i hi) h3).trans hf.total)

end

#print axioms classes
#print axioms exceptional
#print axioms level_three
#print axioms cell
end GoldbachZfcReduction.ModThree
