import ProgressionDecay

/- Only one distribution input in the joint estimates.
   The endpoint implication still requires a separate signed estimate. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7SingleInput
noncomputable section
open Filter Finset UniformTransfer SquareScales Paper7Ordinary Paper7Series
open Paper7Cut WeightedPan DeletedPowers DeletedEndpoints CompositeExcess
open SquareFactors Paper7Square
open ArithmeticFunction (moebius vonMangoldt)

theorem estimates (hp : Progressions) {A : ℝ} (ha : 0 < A) :
    ∃ B C J : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J ∧ ∀ᶠ X : ℕ in atTop, Even X →
      (∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
        |SquareTransfer.branch X ⌊y⌋₊| ≤ (10+2*B+12*C)*scale X A) ∧
      (∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
        |discrepancy X (dual X ⌊y⌋₊) ⌊y⌋₊| ≤ (2*B+2*C+9)*scale X A ∧
        |smallSum X ⌊y⌋₊ (gzero X) - X*singular X| ≤ (2*B+2+2*C+J)*scale X A ∧
        deltaHigh X ⌊y⌋₊ (dual X ⌊y⌋₊) ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X ∧
        |comp X - (X*singular X + high X ⌊y⌋₊)| ≤ (2*B+2+2*C+J)*scale X A ∧
        |R X - (X*singular X + signedSum X ⌊y⌋₊)| ≤ (4*B+4*C+10+J)*scale X A ∧
        (∀ δ : ℝ, (4*B+4*C+11+J)*scale X A < δ*X*singular X →
          -(1-δ)*X*singular X ≤ signedSum X ⌊y⌋₊ →
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X)) :=
  Paper7Normalized.estimates (ProgressionDecay.ordinary hp) hp ha

theorem one_sided (hp : Progressions) {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
      -(1-δ)*X*singular X ≤ signedSum X ⌊y⌋₊ →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X :=
  Paper7Normalized.one_sided (ProgressionDecay.ordinary hp) hp ha hd

theorem endpoint (hp : Progressions) {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hs : ∀ᶠ X : ℕ in atTop, Even X →
      |signedSum X ⌊cap X A⌋₊| ≤ (1-δ)*singular X*X) :
    ∀ᶠ X : ℕ in atTop, Even X → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X :=
  Paper7Normalized.endpoint (ProgressionDecay.ordinary hp) hp ha hd hs

theorem radical_and_tail (hp : Progressions) :
    (∀ s d : ℕ, 1 < s → Squarefree d → Nat.Coprime d s →
      -(∑ r ∈ (rad s).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) =
      (moebius d:ℝ)*vonMangoldt (rad s)) ∧
    (∀ s d : ℕ, 1 < s → Squarefree d → Nat.Coprime d s → 2 ≤ s.primeFactors.card →
      -(∑ r ∈ (rad s).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) = 0) ∧
    (∀ p k d : ℕ, p.Prime → 0 < k → Squarefree d → Nat.Coprime d (p^k) →
      -(∑ r ∈ (rad (p^k)).divisors, (moebius (r*d):ℝ)*Real.log (r*d:ℕ)) =
      (moebius d:ℝ)*Real.log p) ∧ PartTwo :=
  Paper7Square.radical_and_tail (inputs (ProgressionDecay.ordinary hp) hp)

end

#print axioms estimates
#print axioms one_sided
#print axioms endpoint
#print axioms radical_and_tail
end GoldbachZfcReduction.Paper7SingleInput
