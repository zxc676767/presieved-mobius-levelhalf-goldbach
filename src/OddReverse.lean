import OddExtraction
import OddPlateau
import OddFreeze

set_option autoImplicit false
namespace GoldbachZfcReduction.OddReverse
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales OddPackets
open scoped ComplexConjugate Classical

def Control (b c : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 2 ≤ q → _root_.Odd q →
    Squarefree q → (q:ℝ) ≤ (Real.log N)^c →
    ∀ ψ : DirichletCharacter ℂ q, IsPrimitive ψ → ‖twist ψ N‖ ≤ B * scale N b

def Static (A : ℝ) := Paper7Criterion.Saving A
  (fun X => Paper7Cut.R X - (X*Paper7Series.singular X +
    UniformTransfer.signedSum X ⌊SquareScales.cap X A⌋₊))

theorem at_field {A K : ℝ} {X N : ℕ} (ha : 0 < A) (hk : 0 ≤ K)
    (he : Even X) (hl : 1 ≤ Real.log N) (hn : 1 ≤ N) (hx : N ≤ X) (hu : X ≤ 2*N)
    (hr : |remainder X A| ≤ K * scale X A) :
    ‖OddPackets.field X (X-2) (MovingScale.level X A)‖ ≤ 2*K*scale N A := by
  have hf := congrArg norm (normalize he A)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hf
  apply (le_mul_of_one_le_left (norm_nonneg _) ((Paper7Series.positive X).trans
    (le_abs_self _))).trans
  rw [← hf]
  have hlog := Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < N)
    (by exact_mod_cast hx : (N:ℝ) ≤ X)
  have hs : scale X A ≤ 2 * scale N A := by
    rw [scale,scale,← mul_div_assoc]
    have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log N) hlog ha.le
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg X)
      (Real.rpow_pos_of_pos (by linarith : 0 < Real.log N) A) hpow).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hu) (Real.rpow_nonneg (by linarith) A))
  exact hr.trans ((mul_le_mul_of_nonneg_left hs hk).trans (by apply le_of_eq; ring))

theorem end_cost {A : ℝ} {N D M : ℕ} (hl : 1 ≤ Real.log N)
    (hm : 1 ≤ M) (hd : D ≤ M) (h : MovingScale.level N A ≤ M) :
    2*(D:ℝ)^5*((N:ℝ)*Real.log N) ≤ (M:ℝ)^6*(4*scale N A) := by
  have hp : 0 < Real.log N := by linarith
  have he := Real.rpow_le_rpow_of_exponent_le hl
    (show A+1 ≤ MovingScale.index A by unfold MovingScale.index; linarith)
  have hf : (Real.log N)^(MovingScale.index A) < (MovingScale.level N A:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h' : (MovingScale.level N A:ℝ) ≤ M := by exact_mod_cast h
  rw [Real.rpow_add hp,Real.rpow_one] at he
  have hu : Real.log N * (Real.log N)^A ≤ 2*(M:ℝ) := by linarith
  have hn := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd : (D:ℝ) ≤ M) 5)
    hu (by positivity) (by positivity)
  rw [scale,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg N)]

theorem necessary {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : Static (b+c)) :
    Control b c := by
  let A := b+c
  have ha : 0 < A := add_pos hb hc
  obtain ⟨K,hk,hK⟩ := (Paper7Conductors.exact_criterion ha).mp hs
  obtain ⟨n,hn⟩ := eventually_atTop.1 hK
  refine ⟨2*K+5,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 64,absorb A,OddPlateau.small ha]
    with N hN h64 h0 hsize
  obtain ⟨h9,hl,hcost⟩ := h0
  have hlog : 0 < Real.log N := by linarith
  let M := MovingScale.level (2*N) A
  obtain ⟨s,D,hd,hu,hs⟩ := OddPlateau.locate ha h64 hl (rfl : MovingScale.level (2*N) A = M) hsize
  have hm := ((MovingScale.levels ha hl).1.trans hd).trans hu
  have hfield : ∀ j ∈ range (M^6), ‖OddPackets.field (2*(s+j)) N D‖ ≤ (2*K+1)*scale N A := by
    intro j hj
    let X := 2*(s+j)
    obtain ⟨hx,hx',ht,hD⟩ := hs j hj
    have ht' := OddFreeze.short h9 hl hm hsize hu hx hx' ht
    have hX : Even X := ⟨s+j,by unfold X; omega⟩
    have hX' : n ≤ X := by unfold X; omega
    have hf := at_field ha hk hX hl (by omega) (by unfold X;omega) hx' (hn X hX' hX)
    rw [hD] at hf
    have hw := norm_sub_norm_le (OddPackets.field X N D) (OddPackets.field X (X-2) D)
    rw [norm_sub_rev] at hw
    unfold X at hf hw
    linarith only [hf,hw,ht',hcost]
  intro q hq ho hf hq' ψ hp
  have hD : q ∈ eligible D := by
    have he := Real.rpow_le_rpow_of_exponent_le hl
      (show c ≤ MovingScale.index A by unfold MovingScale.index; dsimp [A]; linarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,(Nat.le_floor (hq'.trans he)).trans hd⟩,hf,ho⟩
  have hr := OddExtraction.recover_twist hD hp
    (show 0 ≤ (N:ℝ)*Real.log N by positivity) (fun _ _ χ _ => OddFreeze.basic χ N) s hfield
  rw [Nat.cast_pow] at hr
  have ht := end_cost (A:=A) hl hm hu (hd.trans hu)
  have hc' : (q:ℝ)*scale N A ≤ scale N b := by
    rw [← BVMean.scale_add hlog b c]
    exact mul_le_mul_of_nonneg_right hq' (by unfold scale; positivity)
  have hs' := (le_mul_of_one_le_left (show 0 ≤ scale N A by unfold scale; positivity)
    (by exact_mod_cast (by omega : 1 ≤ q) : (1:ℝ) ≤ q)).trans hc'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ)^6)
  linarith only [hr,ht,mul_le_mul_of_nonneg_left hc' (show 0 ≤ (M:ℝ)^6*(2*K+1) by positivity),
    mul_le_mul_of_nonneg_left hs' (show 0 ≤ (M:ℝ)^6 by positivity)]

end

#print axioms at_field
#print axioms end_cost
#print axioms necessary
end GoldbachZfcReduction.OddReverse
