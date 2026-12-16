import Paper7LevelOne
import Paper7Normalized

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7PartI
noncomputable section
open Filter Finset Paper7Cut WeightedPan Paper7Series UniformTransfer SquareScales

def deviation (X : ℕ) (A : ℝ) := R X - (X*singular X + signedSum X ⌊cap X A⌋₊)

def bounds (A : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 4 ≤ X → Even X →
    (∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
      |discrepancy X (dual X ⌊y⌋₊) ⌊y⌋₊| ≤ K*scale X A) ∧
    |deviation X A| ≤ K*scale X A

def cancel (A δ : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, Even X → |signedSum X ⌊cap X A⌋₊| ≤ (1-δ)*singular X*X

def consequence (A : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → cancel A δ →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, Even X → (δ-ε)*singular X*X ≤ R X) ∧
    (∀ᶠ X : ℕ in atTop, Even X → 0 < R X ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X)

theorem finite (A : ℝ) (N : ℕ) :
    ∀ᶠ K : ℝ in atTop, ∀ X ∈ range N, 4 ≤ X →
      |deviation X A| ≤ K*scale X A ∧ ∀ Y ∈ range (⌊cap X A⌋₊+1),
        |discrepancy X (dual X Y) Y| ≤ K*scale X A := by
  refine (eventually_all_finset _).mpr fun X _ => ?_
  by_cases hx : 4 ≤ X
  · have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hs : 0 < scale X A := div_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hp) A)
    have hh (v : ℝ) : ∀ᶠ K : ℝ in atTop, |v| ≤ K*scale X A :=
      (eventually_ge_atTop (|v|/scale X A)).mono fun _ h => (div_le_iff₀ hs).mp h
    exact ((hh (deviation X A)).and ((eventually_all_finset _).mpr
      (fun Y _ => hh (discrepancy X (dual X Y) Y)))).mono fun _ h _ => h
  exact Eventually.of_forall fun _ hh => (hx hh).elim

theorem all_even {A : ℝ} (ha : 0 < A) : bounds A := by
  obtain ⟨B,hb,hB⟩ := Paper7Moving.original ha
  obtain ⟨C,_,hC⟩ := SiegelEnd.static ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hB.and hC)
  obtain ⟨K,hk,hu,hv⟩ := ((finite A N).and
    ((eventually_ge_atTop B).and (eventually_ge_atTop C))).exists
  refine ⟨K,hb.trans_le hu,?_⟩
  intro X hx he
  rcases lt_or_ge X N with hl|hl
  · obtain ⟨h1,h2⟩ := hk X (mem_range.mpr hl) hx
    exact ⟨fun y _ hy => h2 _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hy))),h1⟩
  obtain ⟨h1,h2⟩ := hN X hl
  have hs : 0 ≤ scale X A := by unfold scale; have := Real.log_natCast_nonneg X; positivity
  exact ⟨fun y h3 h4 => (h1 he y h3 h4).trans (mul_le_mul_of_nonneg_right hu hs),
    (h2 he).trans (mul_le_mul_of_nonneg_right hv hs)⟩

theorem endpoint {A : ℝ} (ha : 0 < A) : consequence A := by
  intro δ hd _ hs
  obtain ⟨K,_,hK⟩ := SiegelEnd.static ha
  have hlo : ∀ᶠ X : ℕ in atTop, Even X → δ*X*singular X - K*scale X A ≤ R X := by
    filter_upwards [hK,hs] with X he hv
    intro hx
    linarith only [(abs_le.mp (he hx)).1,(abs_le.mp (hv hx)).1]
  constructor
  · intro ε hε
    filter_upwards [hlo,Paper7Normalized.margin hε ha K] with X h h'
    intro he
    linarith only [h he,h']
  filter_upwards [hlo,Paper7Normalized.margin hd ha (K+1),absorb A] with X h h' hX
  intro he
  have hm := hX.2.2
  unfold minorCost at hm
  have hp : 4*(Nat.sqrt X:ℝ)*(Real.log X)^2 < R X := by
    linarith only [h he,h',hm,show 0 ≤ (Nat.sqrt X:ℝ)*(Real.log X)^2 by positivity]
  exact ⟨lt_of_le_of_lt (by positivity) hp,LevelHalf.primes_of_margin X hp⟩

theorem theorem11i (A : ℝ) (ha : 0 < A) : bounds A ∧ consequence A :=
  ⟨all_even ha,endpoint ha⟩

end

#print axioms finite
#print axioms all_even
#print axioms endpoint
#print axioms theorem11i
end GoldbachZfcReduction.Paper7PartI
