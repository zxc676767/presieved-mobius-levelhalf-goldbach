import OddReverse

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7OddSW
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales OddPackets OddReverse
open scoped ComplexConjugate Classical

def Restricted := ∀ b c : ℝ, 0 < b → 0 < c → Control b c
def Family := ∀ A : ℝ, 0 < A → Static A

theorem suffices_at {A : ℝ} (ha : 0 < A)
    (h : Control (A + (3 + 2*MovingScale.index A)) (MovingScale.index A)) :
    Static A := by
  let c := MovingScale.index A
  let b := A + (3+2*c)
  obtain ⟨H,hh,hH⟩ := h
  obtain ⟨K,hk,hK⟩ := PrincipalBias.growth
  apply (Paper7Conductors.exact_criterion ha).mpr
  refine ⟨K*(1+H),by positivity,?_⟩
  filter_upwards [hH,hK,absorb b] with X ht hsg hx
  intro he
  obtain ⟨h9,hl,hsmall⟩ := hx
  have hp : 0 < Real.log X := by linarith
  let D := MovingScale.level X A
  have hd : (D:ℝ) ≤ (Real.log X)^c := (MovingScale.levels ha hl).2
  have hc : 0 ≤ scale X b := by unfold scale; positivity
  have hf : ∀ r ∈ eligible D, ∀ χ ∈ primitive r, ‖twist χ (X-2)‖ ≤ (1+H) * scale X b := by
    intro r hr χ hχ
    obtain ⟨hr,hf,ho⟩ := mem_filter.mp hr
    obtain ⟨h1,h2⟩ := mem_Icc.mp hr
    have ht' : ‖twist χ X‖ ≤ H * scale X b :=
      ht r h1 ho hf ((Nat.cast_le.mpr h2).trans hd) χ (mem_filter.mp hχ).2
    have hh' := OddFreeze.shift (Nat.sub_le X 2) χ
    rw [Nat.cast_sub (by omega : 2 ≤ X),Nat.cast_ofNat] at hh'
    have hs : (1:ℝ) ≤ Nat.sqrt X := by
      exact_mod_cast (Nat.le_sqrt'.mpr (by norm_num;omega : (1:ℕ)^2 ≤ X))
    unfold minorCost at hsmall
    have hn := norm_sub_norm_le (twist χ (X-2)) (twist χ X)
    rw [norm_sub_rev] at hn
    nlinarith only [hh',ht',hn,hsmall,mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log X)),
      show 2*Real.log X ≤ 16*(Real.log X)^2 by nlinarith]
  have hsum := OddWeights.coarse (show 0 ≤ (1+H) * scale X b by positivity) hf X
  have hf' := congrArg norm (normalize he A)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hf'
  rw [hf']
  refine (mul_le_mul (hsg he) (hsum.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
  have hb : (Real.log X)^3 * ((Real.log X)^c)^2 * scale X b = scale X A := by
    have hv := BVMean.scale_add hp A (3+2*c)
    rw [Real.rpow_add hp,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      mul_comm 2 c,Real.rpow_mul hp.le,Real.rpow_two] at hv
    rw [mul_comm c 2] at hv
    norm_num at hv
    exact hv
  rw [← hb]
  exact le_of_eq (by ring)

theorem equivalence : Family ↔ Restricted := by
  constructor
  · intro h b c hb hc
    exact necessary hb hc (h _ (add_pos hb hc))
  · intro h A ha
    have hc : 0 < MovingScale.index A := by unfold MovingScale.index; linarith
    exact suffices_at ha (h _ _ (by linarith) hc)

theorem from_SW (sw : BVSmall.SiegelWalfisz) : Restricted := by
  intro b c hb hc
  obtain ⟨B,hb',hB⟩ := sw b c hb hc
  refine ⟨B,hb',?_⟩
  filter_upwards [hB] with N h
  intro r hr _ _ hu χ hp
  have hn : χ ≠ 1 := by
    rintro rfl
    have ht := (isPrimitive_def _).mp hp
    rw [conductor_one (by omega : r ≠ 0)] at ht
    omega
  simpa only [err, if_neg hn,sub_zero] using h r (by omega) hu χ hp

theorem four (k : Paper7Criterion.Quantity) :
    (∀ A : ℝ, 0 < A → Paper7Criterion.Uniform A k) ↔ Restricted := by
  rw [← equivalence]
  apply forall_congr'
  intro A
  apply forall_congr'
  intro ha
  exact (Paper7Criterion.equivalent ha k).trans (Paper7Criterion.endpoint ha).symm

def Both : Prop := ∀ A : ℝ, 0 < A →
  (∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ y : ℝ,
    (X:ℝ)^(1/4:ℝ) ≤ y → y ≤ max 2 (Real.sqrt X/(Real.log X)^(4*A+30)) →
    |∑ e ∈ Icc 1 ((X-2)/(⌊y⌋₊+1)), (Paper7Cut.S2 X e (X-2) -
      Paper7Cut.S2 X e (X-e*(⌊y⌋₊+1)))| ≤ B*((X:ℝ)/(Real.log X)^A)) ∧ Static A

theorem both_iff : Both ↔ Restricted := by
  rw [← equivalence]
  exact ⟨fun h A ha => (h A ha).2,fun h A ha => ⟨Paper7Moving.original ha,h A ha⟩⟩

theorem conditional (sw : BVSmall.SiegelWalfisz) : Both :=
  both_iff.mpr (from_SW sw)

end

#print axioms suffices_at
#print axioms equivalence
#print axioms from_SW
#print axioms four
#print axioms both_iff
#print axioms conditional
end GoldbachZfcReduction.Paper7OddSW
