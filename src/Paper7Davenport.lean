import ShortGlobal
import UniformTransfer

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Davenport
noncomputable section
open Finset Filter Real ShortProjection Paper7ShortTransfer
open ArithmeticFunction (moebius)
open UniformTransfer

def logSum (χ : ℕ → ℂ) (T : ℕ) :=
  ∑ j ∈ Icc 1 T, (Real.log j:ℂ) * χ j

theorem remainder (χ : ℕ → ℂ) (T : ℕ) {K : ℝ}
    (hp : ∀ n ≤ T, ‖∑ j ∈ Icc 1 n, χ j‖ ≤ K) :
    ‖(Real.log T:ℂ) * (∑ j ∈ Icc 1 T, χ j) - logSum χ T‖ ≤ Real.log T * K := by
  induction T with
  | zero => simp [logSum]
  | succ n ih =>
    let d := Real.log (n.succ) - Real.log n
    have hd : 0 ≤ d := by
      cases n with
      | zero => simp [d]
      | succ n =>
        exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _))
    let S := ∑ j ∈ Icc 1 n, χ j
    have he : (Real.log n.succ:ℂ) * (∑ j ∈ Icc 1 n.succ, χ j) - logSum χ n.succ =
        (Real.log n * S - logSum χ n) + d * S := by
      unfold logSum S d
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Complex.ofReal_sub]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (ih fun j hj => hp j (by omega)) ?_).trans
      (show Real.log n * K + d * K ≤ Real.log n.succ * K by unfold d; apply le_of_eq; ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hp n (Nat.le_succ _)) hd

theorem log_bound (χ : ℕ → ℂ) (T : ℕ) {K : ℝ}
    (hp : ∀ n ≤ T, ‖∑ j ∈ Icc 1 n, χ j‖ ≤ K) :
    ‖logSum χ T‖ ≤ 2 * Real.log T * K := by
  have hl : 0 ≤ Real.log T := by
    cases T with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  let S := (Real.log T:ℂ) * (∑ j ∈ Icc 1 T, χ j)
  have hb : ‖S‖ ≤ Real.log T * K := by
    unfold S
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (hp T le_rfl) hl
  calc
    _ = ‖S - (S - logSum χ T)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add hb (remainder χ T hp)).trans
      (by apply le_of_eq; ring))

def twist (α : ℝ) (n : ℕ) := ((moebius n:ℝ):ℂ)*ReflectionWave.phase (n*α)

/-- External unweighted Mobius input. The cutoff n can vary up to the common scale M. -/
def PrefixBound : Prop :=
  ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop,
    ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ n ≤ M, ‖∑ j ∈ Icc 1 n, twist α j‖ ≤ C*M/(log M)^b

theorem identity (M : ℕ) (α : ℝ) :
    F (Icc 2 M) coeff α = logSum (twist α) M := by
  unfold F SievePolynomial.poly logSum
  rw [← sum_subset (show Icc 2 M ⊆ Icc 1 M from Icc_subset_Icc (by decide) le_rfl)]
  · refine sum_congr rfl fun n _ => ?_
    simp only [coeff,twist,Complex.ofReal_mul]
    ring
  · intro n hn hn'
    rw [mem_Icc] at hn hn'
    have : n = 1 := by omega
    simp [this]

theorem global_bound (hd : PrefixBound) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop,
      (∑ k ∈ Icc 1 M, |Paper7Cut.S2 k 1 (k-2)|^2) ≤ C*M^3/(log M)^A := by
  let b := A/2+2
  obtain ⟨C,hc,h⟩ := hd b (by unfold b; linarith)
  refine ⟨4*C^2,by positivity,?_⟩
  filter_upwards [h,absorb A] with M hM hm
  have hp : 0 < log M := by linarith [hm.2.1]
  have hb : ∀ α ∈ Set.Icc (0:ℝ) 1, ‖F (Icc 2 M) coeff α‖ ≤
      2 * log M * (C*M/(log M)^b) := by
    intro α hα
    rw [identity]
    exact log_bound _ _ (hM α hα)
  refine (ShortGlobal.global_estimate M hb).trans (le_of_eq ?_)
  have he : ((log M)^b)^2 = (log M)^A * (log M)^4 := by
    rw [← Real.rpow_mul_natCast hp.le,show b*(2:ℕ) = A+4 by unfold b; push_cast; ring,
        Real.rpow_add hp,show (log M)^((4:ℝ)) = (log M)^4 by norm_cast]
  rw [mul_pow,div_pow,he]
  field_simp
  ring

theorem paper (hd : PrefixBound) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ k ∈ Icc 1 (2*X), |Paper7Cut.S2 k 1 (k-2)|^2) ≤ C*X^3/(log X)^A := by
  obtain ⟨C,hc,h⟩ := global_bound hd ha
  refine ⟨8*C,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (f:=fun X : ℕ => X) (fun X => by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually h,absorb A] with X hh hx
  have h0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := hx.1; omega)
  have hp : 0 < log X := by linarith [hx.2.1]
  refine hh.trans ?_
  dsimp only
  push_cast
  rw [show C*(2*(X:ℝ))^3 = 8*C*X^3 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow hp.le (Real.log_le_log h0 (by linarith)) ha.le)

end

#print axioms remainder
#print axioms log_bound
#print axioms identity
#print axioms global_bound
#print axioms paper
end GoldbachZfcReduction.Paper7Davenport
