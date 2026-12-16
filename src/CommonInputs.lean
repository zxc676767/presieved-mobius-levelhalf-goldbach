import EndpointMeans

/- One progression envelope and one plain prefix family, independent of y.
   The anchor comparison is used only for conclusions normalized by σ. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.CommonInputs
noncomputable section
open Filter Finset Paper7Cut WeightedPan SquareScales Paper7Square UniformTransfer
open EndpointMeans DeletedPowers DeletedEndpoints CompositeExcess

def Means (X : ℕ) (A C : ℝ) : Prop :=
  ∀ a ∈ Icc 1 (Z X A), ∀ u : ℕ, root X (1/12) ≤ u → u ≤ X →
    |plain (a*X) u| ≤ C/(Real.log X)^(A+3)

theorem reduced {X : ℕ} {A C : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z X A) (hl : 1 ≤ Real.log X)
    (hc : 0 ≤ C) (hm : Means X A C) :
    Plain X A C ∧ PlainInput X A C := by
  have hp : 0 < Real.log X := by linarith
  constructor
  · intro u h1 h2
    have hb := hm 1 (mem_Icc.mpr ⟨le_rfl,hz⟩) u h1 h2
    rw [one_mul] at hb
    apply hb.trans
    apply div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hp _)
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  · intro a h u h1 h2
    have hu : root X (1/12) ≤ root X (1/4) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)
    exact hm a (Icc_subset_Icc (by decide) le_rfl h) u (hu.trans h1) (h2.trans (Nat.sqrt_le_self _))

theorem smaller {X : ℕ} {A B : ℝ} {F : ℕ → ℝ} (ha : 0 < A) (hb : 0 ≤ B)
    (hl : 1 ≤ Real.log X) (hq : ⌊cap X A⌋₊ ≤ level X A)
    (hf : PrefixInput X (level X A) (2*A+5) B F) :
    PrefixInput X ⌊cap X A⌋₊ A B F := by
  have he := restrict hq hf
  refine ⟨he.bounds,he.total.trans (mul_le_mul_of_nonneg_left ?_ hb)⟩
  unfold scale
  have hp : 0 < Real.log X := by linarith
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow_of_exponent_le hl (by linarith))

theorem combined {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ (B C : ℝ) (F : ℕ → ℝ), 0 ≤ B → 0 ≤ C →
      PrefixInput X (level X A) (2*A+5) B F → Means X A C →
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
  filter_upwards [ranges ha,QuarterRange.range ha,Paper7Square.uniform ha,
    simultaneous ha,uniform_composite A,uniform_static A] with X hr hq hs he hg hp
  obtain ⟨hl,_,hz,hR⟩ := hr
  obtain ⟨h9,_,_,_,hv,hQ⟩ := hq
  intro B C F hb hc hf hm
  obtain ⟨hu,hw⟩ := reduced (by omega : 1 ≤ X) hz hl hc hm
  have hcq := (hR (cap X A) hv le_rfl).2.2.1
  have htop := (Nat.le_mul_of_pos_left ⌊cap X A⌋₊ (pow_pos hz 2)).trans hcq
  have ht := smaller ha hb hl htop hf
  refine ⟨hs B C F hf hc hw,?_⟩
  intro y hlo hhi
  obtain ⟨ht0,hy,ht1⟩ := hQ y hlo hhi
  obtain ⟨hcut,hstat⟩ := he B C F ht hc hu y hlo hhi
  refine ⟨hcut,hstat,?_⟩
  intro σ J hj
  have hy1 := (show 1 ≤ QuarterRange.start X from Nat.succ_pos _).trans ht0
  have hf' := restrict (Nat.floor_mono hhi) ht
  have hy' := hy.trans (Nat.sqrt_le_self X)
  have hm' := identify (EndpointMeans.full hl ht0 hy' hu) hj
  have hd := short_mean hl ht0 hy' ht1 hu
  have hf2 := hg _ hy1 hy _ _ _ F hf' hm'
  rw [show 2*B+2+(2*C+J)=2*B+2+2*C+J by ring] at hf2
  have hf3 := hp _ hy1 hy _ _ _ _ F hf' hm' (by positivity : 0 ≤ 2*C+8) hd
  rw [show 4*B+2+(2*C+J)+(2*C+8)=4*B+4*C+10+J by ring,
      show 4*B+3+(2*C+J)+(2*C+8)=4*B+4*C+11+J by ring] at hf3
  exact ⟨hf2.1,hf2.2,hf3⟩

end

#print axioms reduced
#print axioms smaller
#print axioms combined
end GoldbachZfcReduction.CommonInputs
