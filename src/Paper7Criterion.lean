import Paper7Secondary

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Criterion
noncomputable section
open Finset Filter UniformTransfer Paper7Cut WeightedPan DeletedPowers DeletedEndpoints CompositeExcess SquareScales Paper7Series

open Paper7Secondary

inductive Quantity where
  | small
  | deleted
  | composite
  | fixed

def value (k : Quantity) (X Y : ℕ) : ℝ :=
  match k with
  | .small => S1 X Y
  | .deleted => smallSum X Y (gzero X)
  | .composite => comp X - high X Y
  | .fixed => R X - signedSum X Y

def Saving (A : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, Even X → |f X| ≤ B*scale X A

def Uniform (A : ℝ) (k : Quantity) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ,
    root X (1/4) ≤ y → y ≤ Paper7Moving.roof X A →
    |value k X ⌊y⌋₊ - X*singular X| ≤ B*scale X A

theorem joint {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ,
      root X (1/4) ≤ y → y ≤ Paper7Moving.roof X A → ∀ k : Quantity,
        |value k X ⌊y⌋₊ - X*singular X - correction X A| ≤ K*scale X A := by
  obtain ⟨K,hk,hK⟩ := estimates ha
  refine ⟨K,hk.le,?_⟩
  filter_upwards [hK] with X hx
  intro he y hl hu k
  obtain ⟨a,b,c,d,_⟩ := hx he y hl hu
  rw [sub_sub,← center]
  cases k with
  | small => exact a
  | deleted => exact b
  | composite => rw [value,sub_sub,add_comm]; exact c
  | fixed => rw [value,sub_sub,add_comm]; exact d

theorem sufficient {A : ℝ} (ha : 0 < A)
    (hh : Saving A (fun X => correction X A)) (k : Quantity) : Uniform A k := by
  obtain ⟨K,hk,hK⟩ := joint ha
  obtain ⟨B,hb,hB⟩ := hh
  refine ⟨K+B,by positivity,?_⟩
  filter_upwards [hK,hB] with X hx hb'
  intro he y hl hu
  have h := hx he y hl hu k
  have h' := (abs_sub_abs_le_abs_sub _ _).trans h
  linarith only [h',hb' he]

theorem necessary {A : ℝ} (ha : 0 < A) (k : Quantity) {y : ℕ → ℝ}
    (hy : ∀ᶠ X : ℕ in atTop, Even X →
      root X (1/4) ≤ y X ∧ y X ≤ Paper7Moving.roof X A)
    (hv : Saving A (fun X => value k X ⌊y X⌋₊ - X*singular X)) :
    Saving A (fun X => correction X A) := by
  obtain ⟨K,hk,hK⟩ := joint ha
  obtain ⟨B,hb,hB⟩ := hv
  refine ⟨K+B,by positivity,?_⟩
  filter_upwards [hK,hB,hy] with X hx hb' ht
  intro he
  obtain ⟨h1,h2⟩ := ht he
  have h := hx he (y X) h1 h2 k
  rw [abs_sub_comm] at h
  have h' := (abs_sub_abs_le_abs_sub _ _).trans h
  linarith only [h',hb' he]

theorem equivalent {A : ℝ} (ha : 0 < A) (k : Quantity) :
    Uniform A k ↔ Saving A (fun X => correction X A) := by
  have hcap : ∀ᶠ X : ℕ in atTop, Even X →
      root X (1/4) ≤ cap X A ∧ cap X A ≤ Paper7Moving.roof X A := by
    filter_upwards [QuarterRange.range ha,Paper7Moving.contains ha] with X hq hc
    exact fun _ => ⟨hq.2.2.2.1.trans hq.2.2.2.2.1,hc⟩
  refine ⟨?_,fun h => sufficient ha h k⟩
  rintro ⟨K,hk,hK⟩
  apply necessary ha k hcap
  refine ⟨K,hk,?_⟩
  filter_upwards [hK,hcap] with X hx ht
  exact fun he => hx he _ (ht he).1 (ht he).2

theorem endpoint {A : ℝ} (ha : 0 < A) :
    Saving A (fun X => R X - (X*singular X + signedSum X ⌊cap X A⌋₊)) ↔
      Saving A (fun X => correction X A) := by
  have hcap : ∀ᶠ X : ℕ in atTop, Even X →
      root X (1/4) ≤ cap X A ∧ cap X A ≤ Paper7Moving.roof X A := by
    filter_upwards [QuarterRange.range ha,Paper7Moving.contains ha] with X hq hc
    exact fun _ => ⟨hq.2.2.2.1.trans hq.2.2.2.2.1,hc⟩
  have eq : (fun X => R X - (X*singular X + signedSum X ⌊cap X A⌋₊)) =
      (fun X => value .fixed X ⌊cap X A⌋₊ - X*singular X) := by
    funext X
    rw [value,sub_sub,add_comm]
  rw [eq]
  refine ⟨necessary ha .fixed hcap,fun h => ?_⟩
  obtain ⟨K,hk,hK⟩ := sufficient ha h .fixed
  refine ⟨K,hk,?_⟩
  filter_upwards [hK,hcap] with X hx ht
  exact fun he => hx he _ (ht he).1 (ht he).2

end

#print axioms joint
#print axioms sufficient
#print axioms necessary
#print axioms equivalent
#print axioms endpoint
end GoldbachZfcReduction.Paper7Criterion
