import PrincipalBias

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Secondary
noncomputable section
open Finset Filter UniformTransfer Paper7Cut WeightedPan DeletedPowers DeletedEndpoints CompositeExcess SquareScales Paper7Series

def correction (X : ℕ) (A : ℝ) := ConductorMain.secondary X (MovingScale.level X A)
def center (X : ℕ) (A : ℝ) := X*singular X + correction X A

theorem center_bound {A : ℝ} (ha : 0 < A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |Paper7Moving.commonValue X A - center X A| ≤ D*scale X A := by
  obtain ⟨H,hh,hH⟩ := ConductorSum.uniform ha
  obtain ⟨F,hf,hF⟩ := PrincipalBias.principal ha
  refine ⟨H+F,by positivity,?_⟩
  filter_upwards [hH,hF] with X hx hy
  intro he
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hx he) (hy he))

theorem estimates {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ,
      root X (1/4) ≤ y → y ≤ Paper7Moving.roof X A →
        |S1 X ⌊y⌋₊ - center X A| ≤ K*scale X A ∧
        |smallSum X ⌊y⌋₊ (gzero X) - center X A| ≤ K*scale X A ∧
        |comp X - (center X A + high X ⌊y⌋₊)| ≤ K*scale X A ∧
        |R X - (center X A + signedSum X ⌊y⌋₊)| ≤ K*scale X A ∧
        deltaHigh X ⌊y⌋₊ (dual X ⌊y⌋₊) ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X := by
  obtain ⟨D,hd,hD⟩ := center_bound ha
  obtain ⟨B,hb,hB⟩ := Paper7Moving.window ha
  refine ⟨2*B+D+1,by positivity,?_⟩
  filter_upwards [hD,hB,absorb A] with X hc hw hx
  obtain ⟨h9,hl,hm⟩ := hx
  intro he y hy hu
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]
    apply le_trans _ hy
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
  have h2 : ⌊y⌋₊ ≤ Nat.sqrt X := by
    have ht : (↑⌊y⌋₊:ℝ) ≤ Real.sqrt X :=
      (Nat.floor_le (le_trans (by unfold root; positivity) hy)).trans
        (hu.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl
          (show 0 ≤ MovingScale.index A by unfold MovingScale.index; linarith))))
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at ht
    exact Nat.le_sqrt'.mpr (by exact_mod_cast ht)
  obtain ⟨hdel,hsmall⟩ := hw y hy hu
  have hv := (abs_sub_le _ _ _).trans (add_le_add hsmall (hc he))
  have hs := small_costs hl h2
  have ht := abs_le.mp hv
  have h3 := gzero_blind_low X ⌊y⌋₊ (by omega)
  have h4 := abs_le.mp (excess_bound (by omega : 1 ≤ X) h1 (dual_pos h9 h2))
  have h5 := static_error X ⌊y⌋₊ h1 _ _ _ hv hdel
  have hg : 0 ≤ scale X A := le_trans (by unfold minorCost; positivity) hm
  have hbg := mul_nonneg hb.le hg
  refine ⟨by linarith only [hv,hg,hbg],?_,?_,?_,gzero_blind_high _ _ _ (by omega) h1⟩
  · apply abs_le.mpr
    constructor <;> linarith only [ht.1,ht.2,h3.1,h3.2,hs.1,hm,hbg]
  · apply abs_le.mpr
    constructor <;> linarith only [ht.1,ht.2,h4.1,h4.2,hs.2.1,hm,hbg]
  · unfold signedSum dual
    linarith only [h5,hg]

theorem pairs {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ,
      root X (1/4) ≤ y → y ≤ Paper7Moving.roof X A →
      -(1-δ)*X*singular X ≤ correction X A + signedSum X ⌊y⌋₊ →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X := by
  obtain ⟨K,_,hK⟩ := estimates ha
  filter_upwards [hK,Paper7Normalized.margin hd ha (K+1),absorb A] with X ht hm hv
  intro he y hy hu hn
  have hs := (abs_le.mp (ht he y hy hu).2.2.2.1).1
  unfold center at hs
  have hl := hv.2.2
  unfold minorCost at hl
  apply LevelHalf.primes_of_margin
  linarith only [hm,hs,hn,hl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt X))
    (sq_nonneg (Real.log X))]

end

#print axioms center_bound
#print axioms estimates
#print axioms pairs
end GoldbachZfcReduction.Paper7Secondary
