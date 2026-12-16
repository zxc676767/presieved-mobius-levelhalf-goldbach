import Paper7Expanded

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Theorem12
noncomputable section
open Filter Finset SquareScales SquareTransfer SquareWindow SquareFactors
open UniformTransfer ArithmeticFunction Paper7Square Paper7Expanded

/-- Both numbered assertions. The cutoffs in PartTwo are the original ones. -/
def Statement : Prop :=
    (∀ s d : ℕ, 1 < s → Squarefree d → Nat.Coprime d s →
      -(∑ r ∈ (rad s).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) =
      (moebius d:ℝ)*vonMangoldt (rad s)) ∧
    (∀ s d : ℕ, 1 < s → Squarefree d → Nat.Coprime d s → 2 ≤ s.primeFactors.card →
      -(∑ r ∈ (rad s).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) = 0) ∧
    (∀ p k d : ℕ, p.Prime → 0 < k → Squarefree d → Nat.Coprime d (p^k) →
      -(∑ r ∈ (rad (p^k)).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) =
      (moebius d:ℝ)*Real.log p) ∧ PartTwo

def Window (c : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ y : ℝ, root X (1/6) ≤ y → y ≤ Real.sqrt X / (Real.log X)^(4*A+c) →
      |branch X ⌊y⌋₊| ≤ K*scale X A

theorem assemble {u : ℝ} (hu : u ≤ 16) (h : Expanded u) :
    Statement ∧ Window (14+u) := by
  refine ⟨⟨fun _ _ => radical_formula,fun _ _ => two_prime_factors,
    fun _ _ _ => one_prime_factor,original hu h⟩,?_⟩
  intro A ha
  obtain ⟨K,hk,hK⟩ := h A ha
  refine ⟨K,hk,?_⟩
  filter_upwards [hK,inclusion ha hu] with X ht hi
  intro y hlo hhi
  rw [← add_assoc] at hhi
  exact ht y (hi.1.trans hlo) hhi

theorem via_bv (bv : BVPublished.BombieriVinogradov) : Statement ∧ Window 20 := by
  convert assemble (u:=6) (by norm_num) (from_bv bv) using 1
  norm_num

theorem via_characters (sw : BVSmall.SiegelWalfisz) (bm : BVMean.BasicMean) :
    Statement ∧ Window 22 := by
  convert assemble (u:=8) (by norm_num) (from_characters sw bm) using 1
  norm_num

end

#print axioms assemble
#print axioms via_bv
#print axioms via_characters
end GoldbachZfcReduction.Paper7Theorem12
