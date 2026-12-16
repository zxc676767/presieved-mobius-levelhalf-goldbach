import OddPeriods

set_option autoImplicit false
namespace GoldbachZfcReduction.OddProjection
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales OddPackets
open scoped ComplexConjugate Classical

variable {q r D N : ℕ}

def mainTerm (ψ : DirichletCharacter ℂ q) (N r : ℕ) : ℂ :=
  if r = q then q.totient * twist ψ N else 0

def sample (ψ : DirichletCharacter ℂ q) (N r j : ℕ) :=
  (q:ℂ) * ψ (↑(2*j:ℕ)) * packetSum (2*j) N r - mainTerm ψ N r

theorem off (hq : _root_.Odd q) (hr : _root_.Odd r) (hne : q ≠ r)
    {ψ : DirichletCharacter ℂ q} (hp : IsPrimitive ψ) (N s : ℕ) :
    ∑ j ∈ range (q*r), sample ψ N r (s+j) = 0 := by
  simp only [sample,mainTerm,if_neg (Ne.symm hne),sub_zero,packetSum,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun χ hc => ?_
  have h := OddPeriods.distinct hq hr hne hp (mem_filter.mp hc).2 s
  apply Eq.trans (b:=(q:ℂ) * (∑ j ∈ range (q*r), ψ (↑(2*(s+j):ℕ)) *
      conj (χ (↑(2*(s+j):ℕ)))) * twist χ N)
  · rw [mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · rw [h,mul_zero,zero_mul]

theorem on_level (hq : _root_.Odd q)
    {ψ : DirichletCharacter ℂ q} (hp : IsPrimitive ψ) (N s : ℕ) :
    ∑ j ∈ range q, sample ψ N q (s+j) = 0 := by
  simp only [sample,mainTerm,if_true,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    packetSum,mul_sum]
  rw [sub_eq_zero,sum_comm]
  have hm : ψ ∈ primitive q := mem_filter.mpr ⟨mem_univ _,hp⟩
  calc
    _ = ∑ χ ∈ primitive q, (q:ℂ) * (if χ = ψ then (q.totient:ℂ) else 0) * twist χ N := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← OddPeriods.same hq ψ χ s,mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [mul_ite,ite_mul,hm,mul_assoc]

theorem block {p : ℕ} {K : ℝ} (hp : 0 < p) (hk : 0 ≤ K) (f : ℕ → ℂ)
    (hf : ∀ j, ‖f j‖ ≤ K) (hz : ∀ s, ∑ j ∈ range p, f (s+j) = 0)
    (s H : ℕ) : ‖∑ j ∈ range H, f (s+j)‖ ≤ p*K := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    by_cases h : H < p
    · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K (fun _ _ => hf _)).trans ?_)
      rw [card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hk
    · have he := ih (H-p) (by omega)
      nth_rw 1 [show H = H-p+p by omega]
      rw [sum_range_add]
      simp only [← add_assoc]
      rw [hz,add_zero]
      exact he

end

#print axioms off
#print axioms on_level
#print axioms block
end GoldbachZfcReduction.OddProjection
