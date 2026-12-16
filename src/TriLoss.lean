import TriEndpoint
import TriOpt

set_option autoImplicit false
namespace GoldbachZfcReduction.TriLoss
noncomputable section
open Finset Real Filter TriOpt TriTest Paper7Point
open scoped Classical

def deficit (X : ℕ) (δ : ℝ) : ℕ :=
  (grid X).sup fun k => loss X δ (PairMesh.gap X*k)

def test (δ : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in evens, (log X)^5 * (deficit X δ:ℝ) ≤ c*(X:ℝ)^2

theorem attained (X : ℕ) (δ : ℝ) :
    ∃ k ∈ grid X, deficit X δ = loss X δ (PairMesh.gap X*k) := by
  have h : (grid X).Nonempty := ⟨0,by simp [grid]⟩
  exact Finset.exists_mem_eq_sup (grid X) h (fun k => loss X δ (PairMesh.gap X*k))

theorem equivalent (δ : ℝ) : TriTest.test δ ↔ test δ := by
  constructor
  · intro h c hc
    have hh := h c hc
    rw [evens,Filter.eventually_inf_principal] at hh ⊢
    filter_upwards [hh,near 6,TriEndpoint.negligible hc] with X ht hu he
    intro hx
    obtain ⟨k,hk,hv⟩ := attained X δ
    rw [hv]
    have hp : 0 ≤ (log X)^5 := pow_nonneg (log_natCast_nonneg _) _
    have ha := mul_le_mul_of_nonneg_left (hu δ (PairMesh.gap X*k)) hp
    have hb := congrArg (fun a : ℝ => (log X)^5*a) (exact_gap X δ (PairMesh.gap X*k))
    dsimp only at hb
    linarith only [ha,hb,he,ht hx k hk]
  · intro h c hc
    filter_upwards [h (c/2) (by positivity)] with X ht
    intro k hk
    have hu : loss X δ (PairMesh.gap X*k) ≤ deficit X δ :=
      le_sup (f:=fun j => loss X δ (PairMesh.gap X*j)) hk
    have hp : 0 ≤ (log X)^5 := pow_nonneg (log_natCast_nonneg _) _
    have hv : (TriTest.count X δ (PairMesh.gap X*k):ℝ) ≤ 2*(deficit X δ:ℝ) := by
      linarith only [exact_gap X δ (PairMesh.gap X*k),
        (Nat.cast_le (α:=ℝ)).mpr hu,Nat.cast_nonneg (α:=ℝ) (excess X δ (PairMesh.gap X*k))]
    linarith only [ht,mul_le_mul_of_nonneg_left hv hp]

theorem sufficient {δ : ℝ} (hd : δ ≤ 1/6) (h : test δ) :
    Paper7PowerMain.cubicLaw CollarPower.value 4 δ :=
  TriEndpoint.sufficient hd ((equivalent δ).mpr h)

end

#print axioms attained
#print axioms equivalent
#print axioms sufficient
end GoldbachZfcReduction.TriLoss
