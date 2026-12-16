import Paper7Hyperbola

set_option autoImplicit false
namespace GoldbachZfcReduction.DualOdd
noncomputable section
open Filter Finset Real CoprimeKernel SquareScales MertensIdentity
open ArithmeticFunction (moebius isMultiplicative_moebius moebius_eq_zero_of_not_squarefree moebius_apply_prime)

def coeff (n : ℕ) := if Odd n then mu n / (n:ℝ) else 0
def oddSum (n : ℕ) := ∑ d ∈ Icc 1 n, coeff d

theorem twice (n : ℕ) : mu (2*n) / ((↑(2*n:ℕ)):ℝ) = -(coeff n)/2 := by
  by_cases h : Odd n
  · have hc := (Nat.coprime_two_right.mpr h).symm
    rw [coeff,if_pos h,mu,mu,isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime Nat.prime_two,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_neg,Int.cast_one]
    ring
  · have hs : ¬ Squarefree (2*n) :=
      fun hh => h (Nat.coprime_two_right.mp (Nat.coprime_of_squarefree_mul hh).symm)
    simp [mu,moebius_eq_zero_of_not_squarefree hs,coeff,h]

theorem halve (n : ℕ) : oddSum n = ordinary n + oddSum (n/2)/2 := by
  have he : (∑ d ∈ (Icc 1 n).filter (fun d => ¬Odd d), mu d / (d:ℝ)) =
      ∑ d ∈ Icc 1 (n/2), -(coeff d)/2 := by
    symm
    refine sum_bij' (fun d _ => 2*d) (fun d _ => d/2) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      dsimp only
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rw [Nat.odd_iff]; omega⟩
    · intro d hd
      dsimp only
      obtain ⟨h,h'⟩ := mem_filter.mp hd
      rw [Nat.odd_iff] at h'
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro d _; dsimp; omega
    · intro d hd
      dsimp only
      have h := (mem_filter.mp hd).2
      rw [Nat.odd_iff] at h
      omega
    · exact fun d _ => (twice d).symm
  rw [← sum_div,sum_neg_distrib] at he
  have ht := sum_filter_add_sum_filter_not (Icc 1 n) (fun d => Odd d) (fun d => mu d/(d:ℝ))
  rw [he,sum_filter] at ht
  change oddSum n + -(oddSum (n/2))/2 = ordinary n at ht
  rw [← ht]; ring

theorem trivial (n : ℕ) : |oddSum n| ≤ n := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d ∈ Icc 1 n, (1:ℝ)) _ (by simp)
  refine sum_le_sum fun d hd => ?_
  unfold coeff
  split
  · rw [abs_div,Nat.abs_cast]
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    exact (div_le_self (abs_nonneg _) hd').trans (MertensIdentity.unit _)
  · simp

theorem iterate {B U : ℝ} (hb : 0 ≤ B) (hu : 1 ≤ U)
    (h : ∀ n : ℕ, U ≤ n → |ordinary n| ≤ B) (n : ℕ) :
    |oddSum n| ≤ 2*B + (U+1)^2/((n:ℝ)+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : (n:ℝ) < U
    · apply (trivial n).trans
      apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hh := le_of_not_gt hn
    have hn' : 1 ≤ n := by exact_mod_cast hu.trans hh
    have ht := ih (n/2) (by omega)
    have hd : (n:ℝ)+1 ≤ 2*((↑(n/2:ℕ)):ℝ)+2 := by
      exact_mod_cast (show n+1 ≤ 2*(n/2)+2 by omega)
    have he := div_le_div_of_nonneg_left (sq_nonneg (U+1)) (by positivity : 0 < (n:ℝ)+1) hd
    rw [show 2*((↑(n/2:ℕ)):ℝ)+2 = (((↑(n/2:ℕ)):ℝ)+1)*2 by ring,← div_div] at he
    rw [halve]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h n hh,ht,he]

end

#print axioms twice
#print axioms halve
#print axioms trivial
#print axioms iterate
end GoldbachZfcReduction.DualOdd
