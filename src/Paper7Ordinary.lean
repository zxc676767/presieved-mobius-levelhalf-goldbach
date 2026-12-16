import OrdinaryUniform

/- Only the progression envelope depends on residue classes.
   Decay concerns a single fixed sequence, even when a and X both vary. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Ordinary
noncomputable section
open Filter Finset UniformTransfer SquareScales OrdinaryRange Paper7Square
open Paper7Cut WeightedPan EndpointMeans DeletedPowers DeletedEndpoints CompositeExcess

def Progressions : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ X : ℕ in atTop, Even X → ∃ F : ℕ → ℝ, PrefixInput X (level X A) (2*A+5) B F

theorem means (h : Decay) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, CommonInputs.Means X A C := by
  obtain ⟨C,hc,hC⟩ := OrdinaryUniform.uniform h ha
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,ranges ha,QuarterRange.range ha] with X hu hr hq
  obtain ⟨h9,_,_,_,hv,_⟩ := hq
  have ht := hr.2.2.2 (cap X A) hv le_rfl
  have hz := ht.1.trans (ht.2.2.2.2.trans (Nat.sqrt_le_self X))
  intro a h1 u hlo hhi
  obtain ⟨hap,ha'⟩ := mem_Icc.mp h1
  exact hu (a*X) u (by positivity) (by rw [sq]; exact Nat.mul_le_mul (ha'.trans hz) le_rfl) hlo hhi

theorem inputs (h : Decay) (hp : Progressions) : Inputs := by
  refine ⟨hp,fun A ha => ?_⟩
  obtain ⟨C,hc,hC⟩ := means h ha
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,ranges ha,eventually_ge_atTop 1] with X hu hr hx
  exact fun _ => (CommonInputs.reduced hx hr.2.2.1 hr.1 hc hu).2

theorem part_two (h : Decay) (hp : Progressions) : PartTwo :=
  conditional (inputs h hp)

theorem joint (h : Decay) (hp : Progressions) {A : ℝ} (ha : 0 < A) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, Even X →
      (∀ y : ℝ, root X (1/3) ≤ y → y ≤ cap X A →
        |SquareTransfer.branch X ⌊y⌋₊| ≤ (10+2*B+12*C)*scale X A) ∧
      (∀ y : ℝ, root X (1/4) ≤ y → y ≤ cap X A →
        |discrepancy X (dual X ⌊y⌋₊) ⌊y⌋₊| ≤ (2*B+2*C+9)*scale X A ∧
        |R X - (X*anchor X + signedSum X ⌊y⌋₊)| ≤ (4*B+4*C+10)*scale X A ∧
        ∀ σ J : ℝ, |anchor X - σ| ≤ J/(Real.log X)^A →
          |smallSum X ⌊y⌋₊ (gzero X) - X*σ| ≤ (2*B+2+2*C+J)*scale X A ∧
          |comp X - (X*σ + high X ⌊y⌋₊)| ≤ (2*B+2+2*C+J)*scale X A ∧
          |R X - (X*σ + signedSum X ⌊y⌋₊)| ≤ (4*B+4*C+10+J)*scale X A ∧
          (∀ δ : ℝ, (4*B+4*C+11+J)*scale X A < δ*X*σ →
            -(1-δ)*X*σ ≤ signedSum X ⌊y⌋₊ →
            ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X)) := by
  obtain ⟨B,hb,hB⟩ := hp A ha
  obtain ⟨C,hc,hC⟩ := means h ha
  refine ⟨B,C,hb,hc,?_⟩
  filter_upwards [hB,hC,CommonInputs.combined ha] with X hf hm ht
  intro he
  obtain ⟨F,hF⟩ := hf he
  exact ht B C F hb hc hF hm

end

#print axioms means
#print axioms inputs
#print axioms part_two
#print axioms joint
end GoldbachZfcReduction.Paper7Ordinary
