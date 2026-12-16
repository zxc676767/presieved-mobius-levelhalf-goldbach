import TriSum

set_option autoImplicit false
namespace GoldbachZfcReduction.TriTest
noncomputable section
open Finset Real Filter TriSum SplitScale RoughLevels Paper7Point
open scoped Classical

def count (X : ℕ) (ε : ℝ) (t : ℕ) : ℤ :=
  triples X (CollarPower.cut X ε) (pivot X) (edge X) (limit X 1) t

def grid (X : ℕ) := (Icc 0 ⌊(log X)^4⌋₊).filter fun k => PairMesh.gap X*k ≤ X

def test (ε : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, ∀ k ∈ grid X,
    (log X)^5 * (count X ε (PairMesh.gap X*k):ℝ) ≤ c*(X:ℝ)^2

theorem value (X : ℕ) (ε : ℝ) (t : ℕ) :
    TriClose.value X ε t = (count X ε t:ℝ) := TriSum.identity ..

theorem equivalent (ε : ℝ) : test ε ↔ PairGrid.test ε := by
  constructor
  · intro h c hc
    filter_upwards [h (c/2) (by positivity),TriClose.small (c:=c/2) (by positivity)] with X ht he
    intro k hk hv
    have hu := ht k (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hk⟩,hv⟩)
    have hs := (abs_le.mp (he ε (PairMesh.gap X*k))).1
    rw [value] at hs
    linarith only [hu,hs]
  · intro h c hc
    filter_upwards [h (c/2) (by positivity),TriClose.small (c:=c/2) (by positivity)] with X ht he
    intro k hk
    obtain ⟨hi,hv⟩ := mem_filter.mp hk
    have hu := ht k (mem_Icc.mp hi).2 hv
    have hs := (abs_le.mp (he ε (PairMesh.gap X*k))).2
    rw [value] at hs
    linarith only [hu,hs]

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ δ → test ε) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ := by
  apply PairGrid.sufficient hd
  exact fun ε h0 h1 => (equivalent ε).mp (h ε h0 h1)

end

#print axioms value
#print axioms equivalent
#print axioms sufficient
end GoldbachZfcReduction.TriTest
