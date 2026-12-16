import OddPackets

set_option autoImplicit false
namespace GoldbachZfcReduction.OddWeights
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales OddPackets
open scoped ComplexConjugate Classical

variable {r D N x : ℕ}

theorem bounds (hr : r ∈ eligible D) :
    ‖(multiplier r:ℂ)‖ ≤ 1 ∧ 1 ≤ ‖(multiplier r:ℂ)‖ * (r.totient:ℝ) := by
  obtain ⟨_,hf,ho⟩ := mem_filter.mp hr
  have hh : ∀ p ∈ r.primeFactors, (3:ℝ) ≤ p := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have := hp.two_le
    have hn : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    exact_mod_cast (by omega : 3 ≤ p)
  have hv : |(ArithmeticFunction.moebius r:ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hf
  rw [Complex.norm_real,Real.norm_eq_abs,multiplier,abs_mul,hv,one_mul,
    abs_of_nonneg (prod_nonneg (s:=r.primeFactors) (f:=fun p : ℕ => ((p:ℝ)-2)⁻¹)
      (fun p hp => inv_nonneg.mpr (by linarith [hh p hp]))),Paper7Conductors.totient hf,
    ← prod_mul_distrib]
  constructor
  · exact prod_le_one (fun p hp => inv_nonneg.mpr (by linarith [hh p hp]))
      (fun p hp => inv_le_one_of_one_le₀ (by linarith [hh p hp]))
  · have he : (∏ _p ∈ r.primeFactors, (1:ℝ)) = 1 := by simp
    refine le_trans he.ge (prod_le_prod (fun _ _ => by norm_num) ?_)
    intro p hp
    rw [le_inv_mul_iff₀ (by linarith [hh p hp] : 0 < (p:ℝ)-2)]
    linarith

theorem packet_limit {K : ℝ} (hr : r ∈ eligible D) (hk : 0 ≤ K)
    (h : ∀ χ ∈ primitive r, ‖twist χ N‖ ≤ K) (x : ℕ) :
    ‖packetSum x N r‖ ≤ (D:ℝ)*K := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hr).1
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K ?_).trans ?_)
  · intro χ hc
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ hc)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (OddPackets.count (by omega : 0 < r)).trans h2) hk

theorem combine {K : ℝ} (hk : 0 ≤ K) (f : ℕ → ℂ)
    (h : ∀ r ∈ eligible D, ‖f r‖ ≤ K) :
    ‖∑ r ∈ eligible D, (multiplier r:ℂ) * f r‖ ≤ (D:ℝ)*K := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K ?_).trans ?_)
  · intro r hr
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bounds hr).1).trans (h r hr)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast number D) hk

theorem coarse {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ r ∈ eligible D, ∀ χ ∈ primitive r, ‖twist χ N‖ ≤ K) (x : ℕ) :
    ‖OddPackets.field x N D‖ ≤ (D:ℝ)^2*K := by
  rw [sq,mul_assoc]
  exact combine (by positivity) _ fun r hr => packet_limit hr hk (h r hr) x

end

#print axioms bounds
#print axioms packet_limit
#print axioms combine
#print axioms coarse
end GoldbachZfcReduction.OddWeights
