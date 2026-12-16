import ProgressionBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Quantified conditional form of Paper 7, 1.1(i) and 1.3(i).
   A single lower threshold for X works simultaneously for all admissible Y.
   The analytic hypotheses are separated by use, with no prime-pair condition. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.UniformTransfer
noncomputable section
open Filter Finset Paper7Cut WeightedPan DeletedPowers DeletedEndpoints
open LevelHalf CompositeExcess ProgressionBridge

def scale (X : ℕ) (A : ℝ) := (X:ℝ) / (Real.log X)^A

/-- All polynomially small losses are absorbed by this one error budget. -/
def minorCost (X : ℕ) : ℝ := 16*(Nat.sqrt X:ℝ)*(Real.log X)^2

theorem absorb (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, 9 ≤ X ∧ 1 ≤ Real.log X ∧ minorCost X ≤ scale X A := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  have hh := ((isLittleO_log_rpow_rpow_atTop (A+2) (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [eventually_ge_atTop 9,hlog,hh] with X hx hl he
  change 1 ≤ Real.log X at hl
  refine ⟨hx,hl,?_⟩
  have hL : 0 < Real.log X := by linarith
  have hp : (0:ℝ) ≤ X := Nat.cast_nonneg _
  change ‖(Real.log X)^(A+2)‖ ≤ 1/16 * ‖(X:ℝ)^((1:ℝ)/2)‖ at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL _),
    abs_of_nonneg (Real.rpow_nonneg hp _), ← Real.sqrt_eq_rpow,
    Real.rpow_add hL,Real.rpow_two] at he
  have hs : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hp]
    exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt X))
  rw [scale,le_div_iff₀ (Real.rpow_pos_of_pos hL _),minorCost]
  calc
    _ = (Nat.sqrt X : ℝ) * (16*((Real.log X)^A * (Real.log X)^2)) := by ring
    _ ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul hs (by linarith) (by positivity) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hp

/-- BV-type prefix envelope with log exponent A+1. -/
structure PrefixInput (X Y : ℕ) (A B : ℝ) (F : ℕ → ℝ) : Prop where
  bounds : Envelope X Y F
  total : (∑ d ∈ Icc 2 Y, F d) ≤ B * scale X (A+1)

def FullMean (X Y : ℕ) (σ A C : ℝ) : Prop :=
  |(∑ d ∈ Icc 2 Y, weight d * localFactor X d) - σ| ≤ C/(Real.log X)^A

def ShortMean (X Y : ℕ) (A D : ℝ) : Prop :=
  |∑ d ∈ Icc 2 Y, weight d * (d * localFactor X d)| ≤
    D * Y/(Real.log X)^A

theorem cost_bound {X Y : ℕ} {A B : ℝ} {F : ℕ → ℝ}
    (hl : 1 ≤ Real.log X) (hy : Y ≤ Nat.sqrt X)
    (hc : minorCost X ≤ scale X A) (hf : PrefixInput X Y A B F) :
    cost X Y F ≤ (2*B+1)*scale X A := by
  have hp : 0 < Real.log X := by linarith
  have hs : (Y:ℝ) ≤ (Nat.sqrt X:ℝ) := by exact_mod_cast hy
  have hsmall : 2*(Y:ℝ)*(Real.log X)^2 ≤ scale X A := by
    apply le_trans _ hc
    unfold minorCost
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) Y]) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hf.total (by positivity : 0 ≤ 2*Real.log X)
  have he : 2*Real.log X * (B * scale X (A+1)) = 2*B*scale X A := by
    unfold scale
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp [hp.ne',(Real.rpow_pos_of_pos hp A).ne']
    ring
  rw [he] at hmain
  rw [cost,add_mul,one_mul]
  exact add_le_add hmain hsmall

theorem main_term {X Y : ℕ} {A B C σ : ℝ} {F : ℕ → ℝ}
    (hx : 9 ≤ X) (hl : 1 ≤ Real.log X) (hy : Y ≤ Nat.sqrt X)
    (hc : minorCost X ≤ scale X A) (hf : PrefixInput X Y A B F)
    (hm : FullMean X Y σ A C) :
    |S1 X Y - X*σ| ≤ (2*B+1+C)*scale X A := by
  have hb := ((both hx hl hy hf.bounds).1).trans (cost_bound hl hy hc hf)
  have ht := (compare Y (fun d => prog X d 1) (full X)).trans hb
  have he : (∑ d ∈ Icc 2 Y, weight d * full X d) =
      (X:ℝ) * ∑ d ∈ Icc 2 Y, weight d * localFactor X d := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold full
    ring
  rw [he] at ht
  have ha : |(X:ℝ) * (∑ d ∈ Icc 2 Y, weight d * localFactor X d) - X*σ| ≤ C*scale X A := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) X)).trans
    unfold scale
    exact le_of_eq (by ring)
  change |(∑ d ∈ Icc 2 Y, weight d * prog X d 1) - X*σ| ≤ _
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ht ha)

theorem cut_term {X Y : ℕ} {A B D : ℝ} {F : ℕ → ℝ}
    (hx : 9 ≤ X) (hl : 1 ≤ Real.log X) (hy : Y ≤ Nat.sqrt X) (hy1 : 1 ≤ Y)
    (hc : minorCost X ≤ scale X A) (hf : PrefixInput X Y A B F)
    (hd : 0 ≤ D) (hm : ShortMean X Y A D) :
    |discrepancy X (dual X Y) Y| ≤ (2*B+1+D)*scale X A := by
  have hb := ((both hx hl hy hf.bounds).2).trans (cost_bound hl hy hc hf)
  have ht := (compare Y (fun d => prog X d (cut X Y d)) (short X Y)).trans hb
  have he : (∑ d ∈ Icc 2 Y, weight d * short X Y d) =
      (dual X Y:ℝ) * ∑ d ∈ Icc 2 Y, weight d * (d * localFactor X d) := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold short
    ring
  rw [he] at ht
  have hu : (dual X Y:ℝ)*Y ≤ X := by
    have hv : dual X Y * Y ≤ X :=
      (Nat.mul_le_mul_left _ (Nat.le_succ Y)).trans
        ((Nat.div_mul_le_self (X-2) (Y+1)).trans (Nat.sub_le _ _))
    exact_mod_cast hv
  have hL : 0 < Real.log X := by linarith
  have ha : |(dual X Y:ℝ) * ∑ d ∈ Icc 2 Y, weight d * (d * localFactor X d)| ≤ D*scale X A := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (dual X Y))).trans
    rw [scale,← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hL A).le
    nlinarith [mul_le_mul_of_nonneg_left hu hd]
  rw [fubini_flip X _ _ hy1]
  change |∑ d ∈ Icc 2 Y, weight d * prog X d (cut X Y d)| ≤ _
  linarith [(abs_sub_abs_le_abs_sub _ _).trans ht]

theorem small_costs {X Y : ℕ} (hl : 1 ≤ Real.log X) (hy : Y ≤ Nat.sqrt X) :
    (8*Real.log 2*(Nat.sqrt X:ℝ)+4*Real.log 2*Y)*Real.log X ≤ minorCost X ∧
    8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X + Y*(Real.log X)^2 ≤ minorCost X ∧
    16*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X ≤ minorCost X := by
  have hp : 0 ≤ Real.log X := by linarith
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : (Y:ℝ) ≤ (Nat.sqrt X:ℝ) := by exact_mod_cast hy
  have h1 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (Nat.sqrt X:ℝ)*Real.log X)
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (Y:ℝ)*Real.log X)
  have h4 := mul_le_mul_of_nonneg_right hs hp
  have h5 := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log X))
  have h6 := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (Nat.sqrt X:ℝ)*Real.log X)
  have h7 : 0 ≤ (Nat.sqrt X:ℝ)*Real.log X := by positivity
  unfold minorCost
  constructor
  · linarith
  constructor <;> linarith

/-- No short mean or cancellation hypothesis enters these two estimates. -/
theorem uniform_composite (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 1 ≤ Y → Y ≤ Nat.sqrt X →
      ∀ (B C σ : ℝ) (F : ℕ → ℝ), PrefixInput X Y A B F → FullMean X Y σ A C →
      |smallSum X Y (gzero X) - X*σ| ≤ (2*B+2+C)*scale X A ∧
      |comp X - (X*σ + high X Y)| ≤ (2*B+2+C)*scale X A := by
  filter_upwards [absorb A] with X h
  obtain ⟨hx,hl,hc⟩ := h
  intro Y hy1 hy B C σ F hf hm
  have ht := abs_le.mp (main_term hx hl hy hc hf hm)
  have hs := small_costs hl hy
  have hd := gzero_blind_low X Y (by omega)
  have he := abs_le.mp (excess_bound (by omega : 1 ≤ X) hy1 (dual_pos hx hy))
  have hg : 0 ≤ scale X A := le_trans (by unfold minorCost; positivity) hc
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [hs.1,hd.1,hd.2,ht.1,ht.2]
  · apply abs_le.mpr
    constructor <;> linarith [hs.2.1,he.1,he.2,ht.1,ht.2]

def signedSum (X Y : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 (dual X Y), S2 X e (X-2)

/-- The remaining cancellation need only be one-sided. -/
theorem uniform_static (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, 1 ≤ Y → Y ≤ Nat.sqrt X →
      ∀ (B C D σ : ℝ) (F : ℕ → ℝ), PrefixInput X Y A B F → FullMean X Y σ A C →
      0 ≤ D → ShortMean X Y A D →
      |R X - (X*σ + signedSum X Y)| ≤ (4*B+2+C+D)*scale X A ∧
      (∀ δ : ℝ, (4*B+3+C+D)*scale X A < δ*X*σ →
        -(1-δ)*X*σ ≤ signedSum X Y →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X) := by
  filter_upwards [absorb A] with X h
  obtain ⟨hx,hl,hc⟩ := h
  intro Y hy1 hy B C D σ F hf hm hd hs
  have ht := main_term hx hl hy hc hf hm
  have hu := cut_term hx hl hy hy1 hc hf hd hs
  have hv : |R X - (X*σ + signedSum X Y)| ≤ (4*B+2+C+D)*scale X A := by
    apply (static_error X Y hy1 (X*σ) _ _ ht hu).trans
    exact le_of_eq (by ring)
  refine ⟨hv,?_⟩
  intro δ hmarg hsign
  apply ProperMass.primes_of_smaller_margin (by omega)
  linarith [(small_costs hl hy).2.2, (abs_le.mp hv).1]

end

#print axioms small_costs
#print axioms uniform_composite
#print axioms uniform_static
#print axioms absorb
#print axioms cost_bound
#print axioms main_term
#print axioms cut_term
end GoldbachZfcReduction.UniformTransfer
