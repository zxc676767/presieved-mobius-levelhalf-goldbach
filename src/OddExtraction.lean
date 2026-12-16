import OddProjection
import OddWeights

set_option autoImplicit false
namespace GoldbachZfcReduction.OddExtraction
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales OddPackets OddWeights OddProjection
open scoped ComplexConjugate Classical

variable {q r D N H : ℕ} {K B : ℝ}

theorem error_row (hq : q ∈ eligible D) (hr : r ∈ eligible D)
    {ψ : DirichletCharacter ℂ q} (hp : IsPrimitive ψ) (hk : 0 ≤ K)
    (ht : ∀ r ∈ eligible D, ∀ χ ∈ primitive r, ‖twist χ N‖ ≤ K) (s H : ℕ) :
    ‖∑ j ∈ range H, sample ψ N r (s+j)‖ ≤ 2*(D:ℝ)^4*K := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hd : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have htq : (q:ℝ) ≤ D := by exact_mod_cast h2
  have hdd : (D:ℝ) ≤ D^2 := by nlinarith
  have hf : ∀ j, ‖sample ψ N r j‖ ≤ 2*(D:ℝ)^2*K := by
    intro j
    apply (norm_sub_le _ _).trans
    have hc : ‖(q:ℂ)*ψ (↑(2*j:ℕ))‖ ≤ D := by
      rw [norm_mul,Complex.norm_natCast]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (ψ.norm_le_one _)).trans htq
    have hb : ‖mainTerm ψ N r‖ ≤ (D:ℝ)^2*K := by
      unfold mainTerm
      split
      · rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul ((Nat.cast_le.mpr ((Nat.totient_le q).trans h2)).trans hdd)
          (ht q hq ψ (mem_filter.mpr ⟨mem_univ _,hp⟩)) (norm_nonneg _) (by positivity)
      · rw [norm_zero]; positivity
    rw [norm_mul _ (packetSum _ _ _)]
    exact (add_le_add (mul_le_mul hc (packet_limit hr hk (ht r hr) _) (norm_nonneg _)
      (by positivity)) hb).trans (by apply le_of_eq; ring)
  have ha := (mem_filter.mp hq).2.2
  have hb := (mem_filter.mp hr).2.2
  by_cases h : q = r
  · subst r
    apply (block (by omega : 0 < q) (by positivity) _ hf (on_level ha hp N) s H).trans
    exact (mul_le_mul_of_nonneg_right (htq.trans hdd) (by positivity :
      0 ≤ 2*(D:ℝ)^2*K)).trans (by apply le_of_eq; ring)
  · obtain ⟨h3,h4⟩ := mem_Icc.mp (mem_filter.mp hr).1
    have h5 : (↑(q*r:ℕ):ℝ) ≤ D^2 := by exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul h2 h4 : q*r ≤ D^2)
    apply (block (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < r)) (by positivity) _ hf
      (off ha hb h hp N) s H).trans
    exact (mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2*(D:ℝ)^2*K)).trans
      (by apply le_of_eq; ring)

theorem projection (hq : q ∈ eligible D) {ψ : DirichletCharacter ℂ q} (hp : IsPrimitive ψ)
    (hk : 0 ≤ K) (ht : ∀ r ∈ eligible D, ∀ χ ∈ primitive r, ‖twist χ N‖ ≤ K) (s H : ℕ) :
    ‖(∑ j ∈ range H, (q:ℂ) * ψ (↑(2*(s+j):ℕ)) * OddPackets.field (2*(s+j)) N D) -
      H * ((multiplier q:ℂ) * (q.totient * twist ψ N))‖ ≤ 2*(D:ℝ)^5*K := by
  have iden : ∀ j : ℕ, (q:ℂ) * ψ (↑(2*j:ℕ)) * OddPackets.field (2*j) N D -
      (multiplier q:ℂ) * (q.totient * twist ψ N) =
      ∑ r ∈ eligible D, (multiplier r:ℂ)*sample ψ N r j := by
    intro j
    simp only [sample,mainTerm,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',
      if_pos hq,OddPackets.field,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have hz : ∀ z : ℂ, (H:ℂ)*z = ∑ _j ∈ range H, z := by simp
  rw [hz,← sum_sub_distrib]
  simp_rw [iden]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (combine (by positivity) _ (fun _ hr => error_row hq hr hp hk ht s H)).trans
  apply le_of_eq; ring

theorem recover_twist (hq : q ∈ eligible D) {ψ : DirichletCharacter ℂ q} (hp : IsPrimitive ψ)
    (hk : 0 ≤ K) (ht : ∀ r ∈ eligible D, ∀ χ ∈ primitive r, ‖twist χ N‖ ≤ K)
    (s : ℕ) {B : ℝ}
    (hf : ∀ j ∈ range H, ‖OddPackets.field (2*(s+j)) N D‖ ≤ B) :
    (H:ℝ) * ‖twist ψ N‖ ≤ (H:ℝ)*((q:ℝ)*B) + 2*(D:ℝ)^5*K := by
  let z := (H:ℂ) * ((multiplier q:ℂ)*(q.totient*twist ψ N))
  let w := ∑ j ∈ range H, (q:ℂ) * ψ (↑(2*(s+j):ℕ)) * OddPackets.field (2*(s+j)) N D
  have hw : ‖w‖ ≤ (H:ℝ)*((q:ℝ)*B) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((q:ℝ)*B) ?_).trans ?_)
    · intro j hj
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (ψ.norm_le_one _))
        (hf j hj) (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [card_range,nsmul_eq_mul]
  have hz : (H:ℝ)*‖twist ψ N‖ ≤ ‖z‖ := by
    unfold z
    rw [norm_mul,Complex.norm_natCast,norm_mul,norm_mul,Complex.norm_natCast,← mul_assoc ‖_‖]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (bounds hq).2)
      (Nat.cast_nonneg _)
  have hd : ‖z-w‖ ≤ 2*(D:ℝ)^5*K := by rw [norm_sub_rev]; exact projection hq hp hk ht s H
  linarith only [hz,hw,hd,norm_sub_norm_le z w]

end

#print axioms error_row
#print axioms projection
#print axioms recover_twist
end GoldbachZfcReduction.OddExtraction
