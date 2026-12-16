import OddWeights

set_option autoImplicit false
namespace GoldbachZfcReduction.OddFreeze
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales OddPackets OddWeights ArithmeticFunction
open scoped ComplexConjugate Classical

variable {N t r D : ℕ}

theorem shift (hN : N ≤ t) (χ : DirichletCharacter ℂ r) :
    ‖twist χ t - twist χ N‖ ≤ ((t:ℝ)-N)*Real.log t := by
  have hl := Real.log_natCast_nonneg t
  rw [twist,twist,← sum_sdiff_eq_sub (Icc_subset_Icc_right hN)]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (Real.log t) ?_).trans ?_
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_sdiff.mp hi).1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
      (ProperMass.log_bound ha hb)
  · rw [nsmul_eq_mul,card_sdiff (Icc_subset_Icc_right hN),Nat.card_Icc,Nat.card_Icc,
      Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.cast_sub hN]

theorem basic (χ : DirichletCharacter ℂ r) (N : ℕ) :
    ‖twist χ N‖ ≤ N*Real.log N := by
  simpa [twist] using shift (Nat.zero_le N) χ

theorem difference (hN : N ≤ t) (D x : ℕ) :
    ‖OddPackets.field x t D - OddPackets.field x N D‖ ≤
      (D:ℝ)^2 * (((t:ℝ)-N)*Real.log t) := by
  have hl := Real.log_natCast_nonneg t
  have hk := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hN : (N:ℝ) ≤ t)) hl
  rw [OddPackets.field,OddPackets.field,← sum_sub_distrib,sq,mul_assoc]
  simp_rw [← mul_sub]
  refine combine (mul_nonneg (Nat.cast_nonneg _) hk) _ ?_
  intro r hr
  have hu := mem_Icc.mp (mem_filter.mp hr).1
  simp only [packetSum,← sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (((t:ℝ)-N)*Real.log t) ?_).trans ?_
  · intro χ _
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (shift hN χ)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (OddPackets.count (by omega : 0 < r)).trans hu.2) hk

theorem short {M X : ℕ} (hN : 9 ≤ N) (hl : 1 ≤ Real.log N)
    (hm : 1 ≤ M) (hs : M^9 ≤ Nat.sqrt N) (hd : D ≤ M)
    (hx : N+2 ≤ X) (hu : X ≤ 2*N) (ht : X ≤ N+4+2*M^7) :
    ‖OddPackets.field X (X-2) D - OddPackets.field X N D‖ ≤ minorCost N := by
  have h1 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h3 : (1:ℝ) ≤ (M:ℝ)^7 := one_le_pow₀ h2
  have h4 : (↑(X-2:ℕ):ℝ)-N ≤ 4*(M:ℝ)^7 := by
    have hv : (↑(X-2:ℕ):ℝ) ≤ (N:ℝ)+2+2*(M:ℝ)^7 := by
      exact_mod_cast (by omega : X-2 ≤ N+2+2*M^7)
    linarith
  have h5 := Real.log_le_log (show 0 < (↑(X-2:ℕ):ℝ) by exact_mod_cast (by omega : 0 < X-2))
    (show (↑(X-2:ℕ):ℝ) ≤ (N:ℝ)^2 by exact_mod_cast (by nlinarith [Nat.sub_le X 2] : X-2 ≤ N^2))
  rw [Real.log_pow,Nat.cast_ofNat] at h5
  have h6 : (M:ℝ)^9 ≤ Nat.sqrt N := by exact_mod_cast hs
  have h7 : 0 ≤ (↑(X-2:ℕ):ℝ)-N := sub_nonneg.mpr (by exact_mod_cast (by omega : N ≤ X-2))
  apply (difference (by omega : N ≤ X-2) D X).trans
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg D) (Nat.cast_le.mpr hd) 2)
    (mul_le_mul h4 h5 (Real.log_natCast_nonneg _) (by positivity))
    (mul_nonneg h7 (Real.log_natCast_nonneg _)) (by positivity)).trans
  rw [show (M:ℝ)^2 * (4*M^7*(2*Real.log N)) = M^9 * (8*Real.log N) by ring,minorCost]
  rw [mul_comm (16:ℝ) (↑(Nat.sqrt N):ℝ),mul_assoc]
  exact mul_le_mul h6 (by nlinarith) (by linarith) (Nat.cast_nonneg _)

end

#print axioms shift
#print axioms basic
#print axioms difference
#print axioms short
end GoldbachZfcReduction.OddFreeze
