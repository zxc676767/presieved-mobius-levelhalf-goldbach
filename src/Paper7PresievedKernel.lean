import Paper7VaughanMu
import Paper7PartICop
import Paper7SingleInput
import PresievedFormula
import Paper7SieveLaw

/- Paper 7, Theorem 1.4 (`thm:presieved`), Clauses (ii), (iii), (iv), (v):
   1. General-power divisor moments `tau_pow_inv_sum` and `plain_uniform_any_eta`
      for arbitrary small exponent `0 < η` and modulus `0 < m ≤ X^3` in ZFC.
   2. Selberg pre-sieve divisor expansion `presieve_divisor_expansion`, `r = 1`
      normalization, `|λ_r^+| ≤ B^2 * τ(r)^2`, and rough invariance `W^+(m) = 1`
      whenever `P^-(m) > T`.
   3. Unconditional ZFC proof of higher-order zero self-annihilation for all
      squarefree `r > 1` coprime to `X` and `S_1^{W^+}(X; Y_δ) = S(X) X + O_A(X/(log X)^A)`
      across the entire range `0 < δ < 1/4` at the literal cutoff `B_1 = 4A + 120`
      (`theorem14ii_S1_unconditional`).
   4. Finite-mass elimination of the `e = 1` logarithmic blowup and unconditional
      `g_zero` parity lower bound on `I_1^{W^+, -}` (`theorem14iii_finite_mass`,
      `theorem14iii_gzero_lower`).
   5. Asymmetric Vaughan Type-I healing `|T_I^{W^+}(X; U, V)| ≪_A X/(log X)^A` and
      bounded-mass composite-only Goldbach kernel representation (`eq:composite-only-RX`,
      `composite_only_RX_unconditional`) across the full range `0 < δ < 1/4` in ZFC. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace GoldbachZfcReduction.Paper7PresievedKernel
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales SquareCoordinates SquareMain LogMoment WeightedMoment
open KernelSupport KernelMass KernelTransfer ExceptionalCount OrdinaryRange
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open OddProgressions Paper7VaughanMu Paper7PartICop PresievedFormula Paper7Square
open scoped ArithmeticFunction Classical

/- ### 1. General-Power Divisor Moments and Cauchy-Schwarz Progression Envelopes -/

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by
  unfold tau; positivity

theorem tau_pow_inv_sum (k Y : ℕ) :
    (∑ n ∈ Icc 1 Y, (tau n) ^ k * (n : ℝ)⁻¹) ≤ (H Y) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    exact DivisorTail.harmonic Y
  | succ k ih =>
    have hstep : ∀ n ∈ Icc 1 Y,
        (tau n) ^ (k + 1) * (n : ℝ)⁻¹ ≤
          ∑ d ∈ n.divisors, ((tau d) ^ k * (d : ℝ)⁻¹) *
            ((tau (n / d)) ^ k * ((n / d : ℕ) : ℝ)⁻¹) := by
      intro n _
      have heq1 : (tau n) ^ (k + 1) * (n : ℝ)⁻¹ =
          ∑ _d ∈ n.divisors, (tau n) ^ k * (n : ℝ)⁻¹ := by
        rw [sum_const, nsmul_eq_mul, tau, pow_succ', mul_assoc]
      rw [heq1]
      refine sum_le_sum fun d hd => ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have htau : (tau n) ^ k ≤ (tau d) ^ k * (tau (n / d)) ^ k := by
        rw [← mul_pow]
        have hsub := VaughanDivisors.submul d (n / d)
        rw [hmul] at hsub
        exact pow_le_pow_left₀ (tau_nonneg n) hsub k
      have hinv : (n : ℝ)⁻¹ = (d : ℝ)⁻¹ * ((n / d : ℕ) : ℝ)⁻¹ := by
        rw [← mul_inv, ← Nat.cast_mul, hmul]
      rw [hinv]
      calc (tau n) ^ k * ((d : ℝ)⁻¹ * ((n / d : ℕ) : ℝ)⁻¹)
          ≤ ((tau d) ^ k * (tau (n / d)) ^ k) * ((d : ℝ)⁻¹ * ((n / d : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right htau (by positivity)
        _ = ((tau d) ^ k * (d : ℝ)⁻¹) * ((tau (n / d)) ^ k * ((n / d : ℕ) : ℝ)⁻¹) := by ring
    calc (∑ n ∈ Icc 1 Y, (tau n) ^ (k + 1) * (n : ℝ)⁻¹)
        ≤ ∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors,
            ((tau d) ^ k * (d : ℝ)⁻¹) * ((tau (n / d)) ^ k * ((n / d : ℕ) : ℝ)⁻¹) :=
          sum_le_sum hstep
      _ = ∑ d ∈ Icc 1 Y, ∑ j ∈ Icc 1 (Y / d),
            ((tau d) ^ k * (d : ℝ)⁻¹) * ((tau j) ^ k * (j : ℝ)⁻¹) :=
          CoprimeKernel.exchange Y (fun d j =>
            ((tau d) ^ k * (d : ℝ)⁻¹) * ((tau j) ^ k * (j : ℝ)⁻¹))
      _ ≤ (∑ d ∈ Icc 1 Y, (tau d) ^ k * (d : ℝ)⁻¹) *
            (∑ j ∈ Icc 1 Y, (tau j) ^ k * (j : ℝ)⁻¹) := by
          rw [sum_mul]
          refine sum_le_sum fun d _ => ?_
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (tau_nonneg d) k) (by positivity))
          exact sum_le_sum_of_subset_of_nonneg
            (Icc_subset_Icc le_rfl (Nat.div_le_self Y d))
            (fun j _ _ => mul_nonneg (pow_nonneg (tau_nonneg j) k) (by positivity))
      _ ≤ (H Y) ^ (2 ^ k) * (H Y) ^ (2 ^ k) :=
          mul_le_mul ih ih
            (sum_nonneg fun j _ => mul_nonneg (pow_nonneg (tau_nonneg j) k) (by positivity))
            (pow_nonneg (hpos Y) _)
      _ = (H Y) ^ (2 ^ (k + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

theorem tau_pow_sum (k Y : ℕ) :
    (∑ n ∈ Icc 1 Y, (tau n) ^ k) ≤ (Y : ℝ) * (H Y) ^ (2 ^ k) := by
  calc (∑ n ∈ Icc 1 Y, (tau n) ^ k)
      ≤ ∑ n ∈ Icc 1 Y, (Y : ℝ) * ((tau n) ^ k * (n : ℝ)⁻¹) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hnY⟩ := mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have h1 : (1 : ℝ) ≤ (Y : ℝ) * (n : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hn_pos]
          exact_mod_cast hnY
        calc (tau n) ^ k = 1 * (tau n) ^ k := (one_mul _).symm
          _ ≤ ((Y : ℝ) * (n : ℝ)⁻¹) * (tau n) ^ k :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg (tau_nonneg n) k)
          _ = (Y : ℝ) * ((tau n) ^ k * (n : ℝ)⁻¹) := by ring
    _ = (Y : ℝ) * ∑ n ∈ Icc 1 Y, (tau n) ^ k * (n : ℝ)⁻¹ := by rw [← mul_sum]
    _ ≤ (Y : ℝ) * (H Y) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (tau_pow_inv_sum k Y) (Nat.cast_nonneg Y)

theorem tau_pow_minProgErr_cauchy {k Q X : ℕ} (hl : 1 ≤ Real.log X) (hQX : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, (tau q) ^ k * minProgErr X q) ^ 2 ≤
      5 * (2 : ℝ) ^ (2 ^ (2 * k)) * (X : ℝ) * (Real.log X) ^ (2 ^ (2 * k) + 1) *
        ∑ q ∈ Icc 1 Q, oddFamily X q := by
  let u (q : ℕ) : ℝ := (tau q) ^ k / √(q : ℝ)
  let v (q : ℕ) : ℝ := √(q : ℝ) * minProgErr X q
  have hprod : ∀ q ∈ Icc 1 Q, (tau q) ^ k * minProgErr X q = u q * v q := by
    intro q hq
    have hsq_ne : √(q : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast (mem_Icc.mp hq).1)
    dsimp [u, v]; field_simp [hsq_ne]; ring
  have hu2 : (∑ q ∈ Icc 1 Q, (u q) ^ 2) ≤ (2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log X) ^ (2 ^ (2 * k)) := by
    have heq : ∀ q ∈ Icc 1 Q, (u q) ^ 2 = (tau q) ^ (2 * k) * (q : ℝ)⁻¹ := by
      intro q _
      dsimp [u]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q), ← pow_mul, mul_comm k 2, div_eq_mul_inv]
    rw [sum_congr rfl heq]
    have hHX : H Q ≤ 2 * Real.log X :=
      (hmono hQX).trans (by unfold H; linarith)
    calc (∑ q ∈ Icc 1 Q, (tau q) ^ (2 * k) * (q : ℝ)⁻¹)
        ≤ (H Q) ^ (2 ^ (2 * k)) := tau_pow_inv_sum (2 * k) Q
      _ ≤ (2 * Real.log X) ^ (2 ^ (2 * k)) :=
          pow_le_pow_left₀ (hpos Q) hHX _
      _ = (2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log X) ^ (2 ^ (2 * k)) := mul_pow _ _ _
  have hv2 : (∑ q ∈ Icc 1 Q, (v q) ^ 2) ≤
      5 * (X : ℝ) * Real.log X * ∑ q ∈ Icc 1 Q, oddFamily X q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hmin1 : minProgErr X q ≤ oddFamily X q := min_le_left _ _
    have hmin2 : (q : ℝ) * minProgErr X q ≤ 5 * (X : ℝ) * Real.log X :=
      (le_div_iff₀' hq_pos).mp (min_le_right _ _)
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), sq, ← mul_assoc]
    calc (q : ℝ) * minProgErr X q * minProgErr X q
        ≤ (5 * (X : ℝ) * Real.log X) * minProgErr X q :=
          mul_le_mul_of_nonneg_right hmin2 (minProgErr_nonneg hl q)
      _ ≤ (5 * (X : ℝ) * Real.log X) * oddFamily X q :=
          mul_le_mul_of_nonneg_left hmin1 (by positivity)
  rw [sum_congr rfl hprod]
  refine (RootCauchy.finset_cauchy_schwarz _ u v).trans ?_
  calc (∑ q ∈ Icc 1 Q, (u q) ^ 2) * (∑ q ∈ Icc 1 Q, (v q) ^ 2)
      ≤ ((2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log X) ^ (2 ^ (2 * k))) *
          (5 * (X : ℝ) * Real.log X * ∑ q ∈ Icc 1 Q, oddFamily X q) :=
        mul_le_mul hu2 hv2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 5 * (2 : ℝ) ^ (2 ^ (2 * k)) * (X : ℝ) * (Real.log X) ^ (2 ^ (2 * k) + 1) *
          ∑ q ∈ Icc 1 Q, oddFamily X q := by
        rw [pow_succ]
        ring

/- ### 2. Arbitrary-Exponent `plain` Uniform Cancellation in ZFC (`0 < η`, `0 < m ≤ X^3`) -/

theorem quotient_any_eta {η : ℝ} {X u d : ℕ} (hη : 0 < η) (hx : 1 ≤ X)
    (hD : 2 ≤ root X (η / 4)) (hu : root X η ≤ u) (hd : 0 < d)
    (hd' : (d : ℝ) ≤ root X (η / 4)) :
    root X (η / 2) ≤ ((u / d : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0 : ℝ) < X := by linarith
  have hq : 1 ≤ root X (η / 2) := Real.one_le_rpow h1 (by positivity)
  let k := ⌊root X (η / 2)⌋₊ + 1
  have hk : (k : ℝ) ≤ root X (η / 2) * root X (η / 4) := by
    unfold k
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.floor_le (show 0 ≤ root X (η / 2) by linarith)]
  have hv : (k : ℝ) * d ≤ (u : ℝ) := by
    have hexp_le : root X (η / 2) * root X (η / 4) * root X (η / 4) ≤ root X η := by
      unfold root
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hmul_kd : (k : ℝ) * d ≤ (root X (η / 2) * root X (η / 4)) * root X (η / 4) :=
      mul_le_mul hk hd' (Nat.cast_nonneg _) (by nlinarith)
    exact hmul_kd.trans (hexp_le.trans hu)
  have ht := (Nat.le_div_iff_mul_le hd).mpr (show k * d ≤ u by exact_mod_cast hv)
  apply le_trans _ (show (k : ℝ) ≤ ((u / d : ℕ) : ℝ) by exact_mod_cast ht)
  unfold k
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem at_scale_any_eta {η c K : ℝ} (hη : 0 < η) (hc : 0 < c) (hk : 0 ≤ K)
    (he : ∀ᶠ n : ℕ in atTop, |CoprimeKernel.ordinary n| ≤ K / (Real.log n) ^ c) :
    ∀ᶠ X : ℕ in atTop, ∀ u d : ℕ, root X η ≤ u → 0 < d →
      (d : ℝ) ≤ root X (η / 4) →
      |CoprimeKernel.ordinary (u / d)| ≤ K * (2 / η) ^ c / (Real.log X) ^ c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hr := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (N : ℝ))
  filter_upwards [hr, margin 0 (η / 4) (by positivity), eventually_ge_atTop 2] with X hn hm hx
  rw [Real.rpow_zero] at hm
  intro u d hu hd hd'
  have hv := quotient_any_eta hη (by omega : 1 ≤ X) (by linarith) hu hd hd'
  have ht : (N : ℝ) ≤ ((u / d : ℕ) : ℝ) := le_trans hn hv
  apply (hN (u / d) (by exact_mod_cast ht)).trans
  have hp : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hl := Real.log_pos hp
  have h0 : (0 : ℝ) < X := by linarith
  have hg := Real.log_le_log (Real.rpow_pos_of_pos h0 (η / 2)) hv
  rw [Real.log_rpow h0] at hg
  have h1 : 0 < (η / 2) * Real.log X := by positivity
  have h2 : (η / 2) * Real.log X ≤ Real.log ((u / d : ℕ) : ℝ) := hg
  refine le_trans (div_le_div_of_nonneg_left hk (Real.rpow_pos_of_pos h1 c)
    (Real.rpow_le_rpow h1.le h2 hc.le)) ?_
  have heq : (η / 2) * Real.log X = Real.log X / (2 / η) := by
    field_simp [hη.ne']; ring
  rw [heq, Real.div_rpow hl.le (by positivity), div_div_eq_mul_div]

theorem exceptional_scaled_any_eta {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X m : ℕ, 2 ≤ X → 0 < m → m ≤ X ^ 3 →
      ((exceptional m).card : ℝ) ≤ C * root X (η / 16) := by
  obtain ⟨C, hc, h⟩ := ExceptionalCount.count (show (0 : ℝ) < η / 64 by positivity)
  refine ⟨C, hc, fun X m hx hm hu => (h m hm).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  have hk : 2 * m ≤ X ^ 4 := by
    rw [show X ^ 4 = X * X ^ 3 by ring]
    exact Nat.mul_le_mul hx hu
  have he : (↑(2 * m : ℕ) : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast hk
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) he (by positivity : (0 : ℝ) ≤ η / 64)).trans ?_
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), root]
  exact le_of_eq (by congr 1; push_cast; ring)

/-- Unconditional ZFC uniform cancellation of `plain m u` across arbitrary small
    exponent `0 < η` and modulus `0 < m ≤ X^3`. -/
theorem plain_uniform_any_eta {η A : ℝ} (hη : 0 < η) (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℕ in atTop, ∀ m u : ℕ, 0 < m → m ≤ X ^ 3 →
      root X η ≤ u → u ≤ X → |plain m u| ≤ M / (Real.log X) ^ (A + 3) := by
  have hdecay : Decay := ProgressionDecay.ordinary OddProgressions.unconditional_progressions
  obtain ⟨K, hk, hk'⟩ := hdecay (A + 4) (by linarith)
  obtain ⟨C, hc, hc'⟩ := exceptional_scaled_any_eta hη
  refine ⟨2 * K * (2 / η) ^ (A + 4) + 4 * C, by positivity, ?_⟩
  filter_upwards [at_scale_any_eta hη (by linarith : 0 < A + 4) hk hk',
    ranges ha, margin (A + 6) (η / 16) (by positivity), eventually_ge_atTop 2]
    with X hs hr ht hx
  have hl : 1 ≤ Real.log X := hr.1
  have hp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hg : 0 < Real.log X := by linarith
  intro m u hm hm' hu hu'
  have hv := KernelTransfer.finite_bound hm hu' (Real.rpow_pos_of_pos hp (η / 4))
    (show 0 ≤ K * (2 / η) ^ (A + 4) / (Real.log X) ^ (A + 4) by positivity)
    (fun d hd hd' => hs u d hu (mem_Icc.mp hd).1 hd')
  have hshort : K * (2 / η) ^ (A + 4) / (Real.log X) ^ (A + 4) * (1 + Real.log X) ≤
      2 * K * (2 / η) ^ (A + 4) / (Real.log X) ^ (A + 3) := by
    have he : (Real.log X) ^ (A + 4) = (Real.log X) ^ (A + 3) * Real.log X := by
      rw [← Real.rpow_add_one hg.ne' (A + 3)]
      congr 1; ring
    apply le_trans (mul_le_mul_of_nonneg_left (show 1 + Real.log X ≤ 2 * Real.log X by linarith)
      (by positivity))
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  have hlong : ((exceptional m).card : ℝ) * (1 + Real.log X) ^ 3 / Real.sqrt (root X (η / 4)) ≤
      4 * C / (Real.log X) ^ (A + 3) := by
    have hsqrt : Real.sqrt (root X (η / 4)) = root X (η / 16) * root X (η / 16) := by
      unfold root
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1; ring
    have hcard := hc' X m hx hm hm'
    have h1L : (1 + Real.log X) ^ 3 ≤ 8 * (Real.log X) ^ 3 := by
      calc (1 + Real.log X) ^ 3 ≤ (2 * Real.log X) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 * (Real.log X) ^ 3 := by ring
    have hstep1 : ((exceptional m).card : ℝ) * (1 + Real.log X) ^ 3 / Real.sqrt (root X (η / 4)) ≤
        8 * C * (Real.log X) ^ 3 / root X (η / 16) := by
      rw [hsqrt]
      have hr_pos : 0 < root X (η / 16) := by unfold root; positivity
      calc ((exceptional m).card : ℝ) * (1 + Real.log X) ^ 3 / (root X (η / 16) * root X (η / 16))
          ≤ (C * root X (η / 16)) * (8 * (Real.log X) ^ 3) / (root X (η / 16) * root X (η / 16)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hcard h1L (by positivity) (by positivity)) (by positivity)
        _ = 8 * C * (Real.log X) ^ 3 / root X (η / 16) := by
            field_simp [hr_pos.ne']; ring
    refine hstep1.trans ?_
    have hr_pos : 0 < root X (η / 16) := by unfold root; positivity
    have hpow_add : (Real.log X) ^ 3 * (Real.log X) ^ (A + 3) = (Real.log X) ^ (A + 6) := by
      rw [← Real.rpow_natCast (Real.log X) 3, ← Real.rpow_add hg]
      congr 1; push_cast; ring
    rw [div_le_div_iff₀ hr_pos (by positivity), mul_assoc, hpow_add]
    linarith only [mul_le_mul_of_nonneg_left ht hc]
  rw [add_div]
  exact hv.trans (add_le_add hshort hlong)

/- ### 3. Selberg Pre-Sieve Divisor Expansion (`eq:def-Wplus`) and Rough Invariance -/

def selbergLambda (T : ℕ) (ρ : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), ρ p.1 * ρ p.2

theorem presieve_divisor_expansion {T m : ℕ} (hm : 0 < m) (ρ : ℕ → ℝ) :
    boundedSqPresieve T ρ m =
      ∑ r ∈ m.divisors.filter (fun r => r ≤ T * T), selbergLambda T ρ r := by
  unfold boundedSqPresieve selbergLambda
  let S := m.divisors.filter (fun u => u ≤ T)
  rw [sq, sum_mul_sum, ← sum_product']
  calc (∑ p ∈ S ×ˢ S, ρ p.1 * ρ p.2)
      = ∑ p ∈ S ×ˢ S, ∑ r ∈ m.divisors.filter (fun r => r ≤ T * T),
          if Nat.lcm p.1 p.2 = r then ρ p.1 * ρ p.2 else 0 := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        obtain ⟨hd1, hu1⟩ := mem_filter.mp h1
        obtain ⟨hd2, hu2⟩ := mem_filter.mp h2
        have hlcm_dvd : Nat.lcm p.1 p.2 ∣ m :=
          Nat.lcm_dvd (Nat.mem_divisors.mp hd1).1 (Nat.mem_divisors.mp hd2).1
        have hlcm_le : Nat.lcm p.1 p.2 ≤ T * T :=
          (Nat.div_le_self (p.1 * p.2) _).trans (Nat.mul_le_mul hu1 hu2)
        have hmem : Nat.lcm p.1 p.2 ∈ m.divisors.filter (fun r => r ≤ T * T) :=
          mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hlcm_dvd, hm.ne'⟩, hlcm_le⟩
        rw [sum_ite_eq, if_pos hmem]
    _ = ∑ r ∈ m.divisors.filter (fun r => r ≤ T * T),
          ∑ p ∈ S ×ˢ S, if Nat.lcm p.1 p.2 = r then ρ p.1 * ρ p.2 else 0 := sum_comm
    _ = ∑ r ∈ m.divisors.filter (fun r => r ≤ T * T),
          ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), ρ p.1 * ρ p.2 := by
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨hr_div, _⟩ := mem_filter.mp hr
        have hr_dvd := (Nat.mem_divisors.mp hr_div).1
        rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [mem_filter, mem_product, S, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨⟨hd1, hu1⟩, ⟨hd2, hu2⟩⟩, hlcm⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd1.1 hm, hu1⟩,
                  ⟨Nat.pos_of_dvd_of_pos hd2.1 hm, hu2⟩⟩, hlcm⟩
        · rintro ⟨⟨⟨_, hu1⟩, ⟨_, hu2⟩⟩, hlcm⟩
          subst hlcm
          exact ⟨⟨⟨⟨dvd_trans (Nat.dvd_lcm_left _ _) hr_dvd, hm.ne'⟩, hu1⟩,
                  ⟨⟨dvd_trans (Nat.dvd_lcm_right _ _) hr_dvd, hm.ne'⟩, hu2⟩⟩, rfl⟩

theorem selbergLambda_one {T : ℕ} (ht : 1 ≤ T) (ρ : ℕ → ℝ) (h1 : ρ 1 = 1) :
    selbergLambda T ρ 1 = 1 := by
  unfold selbergLambda
  have hset : (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = 1) = {(1, 1)} := by
    ext p
    simp only [mem_filter, mem_product, mem_Icc, mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨_, hl⟩
      have hd1 : p.1 ∣ 1 := hl ▸ Nat.dvd_lcm_left p.1 p.2
      have hd2 : p.2 ∣ 1 := hl ▸ Nat.dvd_lcm_right p.1 p.2
      exact ⟨Nat.eq_one_of_dvd_one hd1, Nat.eq_one_of_dvd_one hd2⟩
    · rintro ⟨h1', h2'⟩
      rw [h1', h2']
      exact ⟨⟨⟨le_rfl, ht⟩, ⟨le_rfl, ht⟩⟩, by decide⟩
  rw [hset, sum_singleton, h1, mul_one]

theorem squarefree_lcm_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact False.elim (not_squarefree_zero ha)
  rcases eq_or_ne b 0 with rfl | hb0
  · exact False.elim (not_squarefree_zero hb)
  have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hv1 : a.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : p * p ∣ a := by
      simpa [sq] using (Nat.pow_dvd_pow p (by omega : 2 ≤ a.factorization p)).trans
        (Nat.ordProj_dvd a p)
    exact hp.not_unit (ha p h2)
  have hv2 : b.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : p * p ∣ b := by
      simpa [sq] using (Nat.pow_dvd_pow p (by omega : 2 ≤ b.factorization p)).trans
        (Nat.ordProj_dvd b p)
    exact hp.not_unit (hb p h2)
  have hvp : 2 ≤ (Nat.lcm a b).factorization p := by
    have hpp_ne : p * p ≠ 0 := mul_ne_zero hp.ne_zero hp.ne_zero
    have hle := (Nat.factorization_le_iff_dvd hpp_ne hlcm_ne).mpr hpp p
    simpa [← sq, hp.factorization_pow] using hle
  rw [Nat.factorization_lcm ha0 hb0] at hvp
  dsimp at hvp
  omega

theorem selbergLambda_zero_of_not_squarefree (T : ℕ) (ρ : ℕ → ℝ)
    (hz : ∀ u, ¬ Squarefree u → ρ u = 0) {r : ℕ} (hr : ¬ Squarefree r) :
    selbergLambda T ρ r = 0 := by
  unfold selbergLambda
  refine sum_eq_zero fun p hp => ?_
  have hl := (mem_filter.mp hp).2
  by_cases h1 : Squarefree p.1
  · by_cases h2 : Squarefree p.2
    · exact False.elim (hr (hl ▸ squarefree_lcm_of_squarefree h1 h2))
    · rw [hz p.2 h2, mul_zero]
  · rw [hz p.1 h1, zero_mul]

theorem selbergLambda_zero_of_not_coprime (T X : ℕ) (ρ : ℕ → ℝ)
    (hcop : ∀ u, ¬ Nat.Coprime u X → ρ u = 0) {r : ℕ} (hr : ¬ Nat.Coprime r X) :
    selbergLambda T ρ r = 0 := by
  unfold selbergLambda
  refine sum_eq_zero fun p hp => ?_
  have hl := (mem_filter.mp hp).2
  by_cases h1 : Nat.Coprime p.1 X
  · by_cases h2 : Nat.Coprime p.2 X
    · exfalso
      apply hr
      rw [← hl]
      exact (Nat.coprime_mul_iff_left.mpr ⟨h1, h2⟩).of_dvd_left (Nat.lcm_dvd_mul p.1 p.2)
    · rw [hcop p.2 h2, mul_zero]
  · rw [hcop p.1 h1, zero_mul]

theorem selbergLambda_abs_le_tau_sq (T : ℕ) (ρ : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ u ∈ Icc 1 T, |ρ u| ≤ B) {r : ℕ} (hr : 0 < r) :
    |selbergLambda T ρ r| ≤ B ^ 2 * (tau r) ^ 2 := by
  unfold selbergLambda
  let F := (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r)
  have hsub : F ⊆ r.divisors ×ˢ r.divisors := by
    intro p hp
    obtain ⟨_, hl⟩ := mem_filter.mp hp
    rw [← hl] at hr ⊢
    exact mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _, hr.ne'⟩,
       Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _, hr.ne'⟩⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (B ^ 2) fun p hp => ?_).trans ?_
  · obtain ⟨hpI, _⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpI
    rw [abs_mul, sq]
    exact mul_le_mul (hb p.1 h1) (hb p.2 h2) (abs_nonneg _) hB
  · rw [nsmul_eq_mul, mul_comm _ (B ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
    have hc : F.card ≤ r.divisors.card * r.divisors.card := by
      simpa [card_product] using card_le_card hsub
    rw [tau, sq]
    exact_mod_cast hc

/-- Paper 7, Theorem 1.4(v): Pre-sieve rough invariance `W^+(m) = 1` whenever
    `m` has no prime factor `≤ T` (`P^-(m) > T`). -/
theorem presieve_rough_eq_one {T m : ℕ} (ht : 1 ≤ T) (hm : 0 < m)
    (ρ : ℕ → ℝ) (h1 : ρ 1 = 1) (hrough : ∀ p : ℕ, p.Prime → p ≤ T → ¬ p ∣ m) :
    boundedSqPresieve T ρ m = 1 := by
  unfold boundedSqPresieve
  have hset : m.divisors.filter (fun u => u ≤ T) = {1} := by
    ext u
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, huT⟩
      by_contra hne1
      have hu0 : u ≠ 0 := (Nat.pos_of_dvd_of_pos hd hm).ne'
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hne1
      have hpT : p ≤ T := (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hpu).trans huT
      exact hrough p hp hpT (dvd_trans hpu hd)
    · rintro rfl
      exact ⟨⟨one_dvd m, hm.ne'⟩, ht⟩
  rw [hset, sum_singleton, h1, one_pow]

/- ### 4. Higher-Order `r > 1` Zero Self-Annihilation and Unconditional Theorem 1.4(ii) -/

theorem lcm_linear_value {r r₁ b : ℕ} (hr₁ : r₁ ∈ r.divisors) (hb : b.Coprime r) :
    Nat.lcm (b * r₁) r = r * b := by
  have hr₁_dvd : r₁ ∣ r := (Nat.mem_divisors.mp hr₁).1
  have he := Nat.gcd_mul_of_coprime_of_dvd hb hr₁_dvd
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hr₁)
  have hm := Nat.gcd_mul_lcm (b * r₁) r
  rw [he] at hm
  rw [hm]; ring

theorem localFactor_linear {r b : ℕ} (hb : b.Coprime r) (X : ℕ) :
    localFactor X (r * b) = localFactor X r * localFactor (r * X) b := by
  unfold localFactor
  by_cases hc : Nat.Coprime (r * b) X
  · obtain ⟨h1, h2⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [if_pos hc, if_pos h1, if_pos (Nat.coprime_mul_iff_right.mpr ⟨hb, h2⟩),
      Nat.totient_mul hb.symm, Nat.cast_mul, mul_inv]
  · rw [if_neg hc]
    by_cases h1 : Nat.Coprime r X
    · have hn : ¬ Nat.Coprime b (r * X) := fun h =>
        hc (Nat.coprime_mul_iff_left.mpr ⟨h1, (Nat.coprime_mul_iff_right.mp h).2⟩)
      rw [if_neg hn, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- Exact higher-order `r > 1` zero self-annihilation (`Paper 7`, Theorem 1.4(ii)):
    cancels `-H_r'(1)` identically via `∑_{r₁ ∣ r} μ(r₁) = 0` without differentiating `L_r(s)`. -/
theorem higher_zero_annihilation {X Y r : ℕ} {ε : ℝ} (hr2 : 2 ≤ r) (hrX : r ≤ X)
    (hyX : Y ≤ X) (hYr : 1 ≤ Y / r)
    (he : ∀ t ∈ Icc (Y / r) Y, |plain (r * X) t| ≤ ε) :
    |∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤
      3 * ε * Real.log X * tau r * localFactor X r := by
  have hr0 : 0 < r := by omega
  have hre : (∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)) =
      ∑ z ∈ indexes r Y, weight (z.2 * z.1) * localFactor X (r * z.2) := by
    classical
    calc (∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r))
        = ∑ d ∈ (Icc 1 Y).filter Squarefree, weight d * localFactor X (Nat.lcm d r) := by
          rw [sum_filter]
          have heq : ∀ d, (if Squarefree d then weight d * localFactor X (Nat.lcm d r) else 0) =
              weight d * localFactor X (Nat.lcm d r) := by
            intro d; split
            · rfl
            · simp [weight, moebius_eq_zero_of_not_squarefree (by assumption)]
          simp_rw [heq]
          apply sum_subset (Icc_subset_Icc (by decide) le_rfl)
          intro d hd hn
          simp only [mem_Icc] at hd hn
          rw [show d = 1 by omega, weight_one, zero_mul]
      _ = ∑ z ∈ (indexes r Y).filter (fun z => Squarefree (z.2 * z.1)),
            weight (z.2 * z.1) * localFactor X (r * z.2) := by
          refine sum_bij' (fun d _ => splitD r d) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
          · intro d hd
            obtain ⟨hm, hs⟩ := mem_filter.mp hd
            obtain ⟨hi, he'⟩ := split_mem hr0 hm hs
            exact mem_filter.mpr ⟨hi, by rw [he']; exact hs⟩
          · intro z hz'
            obtain ⟨hi, hs⟩ := mem_filter.mp hz'
            exact mem_filter.mpr ⟨(merge hi).1, hs⟩
          · exact fun d hd => (split_mem hr0 (mem_filter.mp hd).1 (mem_filter.mp hd).2).2
          · exact fun _ h => (merge (mem_filter.mp h).1).2.1
          · intro d hd
            obtain ⟨hi, he'⟩ := split_mem hr0 (mem_filter.mp hd).1 (mem_filter.mp hd).2
            obtain ⟨hs_prod, hb_cop, _⟩ := mem_filter.mp hi
            have hr₁_div := (mem_product.mp hs_prod).1
            have hlcm := lcm_linear_value hr₁_div hb_cop
            rw [he'] at hlcm
            rw [he', hlcm]
      _ = ∑ z ∈ indexes r Y, weight (z.2 * z.1) * localFactor X (r * z.2) := by
          apply sum_subset (filter_subset _ _)
          intro z _ hn
          have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hn (mem_filter.mpr ⟨by assumption, hs⟩)
          simp [weight, moebius_eq_zero_of_not_squarefree hns]
  rw [hre, sum_rows r Y (fun r₁ b => weight (b * r₁) * localFactor X (r * b))]
  have hrow : ∀ r₁ ∈ r.divisors,
      (∑ b ∈ (Icc 1 (Y / r₁)).filter (fun b => b.Coprime r),
        weight (b * r₁) * localFactor X (r * b)) =
      -localFactor X r * ((moebius r₁ : ℝ) * raw X Y r r₁) := by
    intro r₁ hr₁
    rw [sum_filter, raw, moment, partialSum, sum_mul, ← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun b hbI => ?_
    by_cases hb : b.Coprime r
    · rw [if_pos hb, localFactor_linear hb X]
      have hc : b.Coprime r₁ := hb.of_dvd_right (Nat.mem_divisors.mp hr₁).1
      have hb1 : 1 ≤ b := (mem_Icc.mp hbI).1
      rw [weight, isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast (show 0 < b from hb1).ne')
          (by exact_mod_cast (Nat.pos_of_mem_divisors hr₁).ne'), coeff]
      ring
    · have hs : ¬ Nat.Coprime b (r * X) := fun he' => hb (Nat.coprime_mul_iff_right.mp he').1
      simp [hb, coeff, localFactor, hs]
  rw [sum_congr rfl hrow, ← mul_sum]
  have hmu0 : (∑ r₁ ∈ r.divisors, (moebius r₁ : ℝ)) = 0 := by
    have h := sum_moebius_divisors r
    rw [if_neg (by omega : r ≠ 1)] at h
    exact_mod_cast h
  have hshift_eq : (∑ r₁ ∈ r.divisors, (moebius r₁ : ℝ) * raw X Y r r₁) =
      ∑ r₁ ∈ r.divisors, (moebius r₁ : ℝ) * shift X Y r r₁ := by
    simp only [shift, mul_sub, sum_sub_distrib, ← sum_mul, hmu0, zero_mul, sub_zero]
  rw [hshift_eq, abs_mul, abs_neg, abs_of_nonneg (ProgressionBridge.local_unit hr0).1]
  have hsum_bound : |∑ r₁ ∈ r.divisors, (moebius r₁ : ℝ) * shift X Y r r₁| ≤
      tau r * (3 * ε * Real.log X) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (3 * ε * Real.log X) fun r₁ hr₁ => ?_).trans ?_
    · have hr₁_le : r₁ ≤ r := Nat.le_of_dvd hr0 (Nat.mem_divisors.mp hr₁).1
      have hr₁_pos : 1 ≤ r₁ := Nat.pos_of_mem_divisors hr₁
      have hYr₁ : Y / r ≤ Y / r₁ := Nat.div_le_div_left hr₁_le hr₁_pos
      have h1 : 1 ≤ Y / r₁ := hYr.trans hYr₁
      have h2 : Y / r₁ ≤ Y := Nat.div_le_self Y r₁
      have hsub_t : ∀ t ∈ Icc (Y / r₁) Y, |partialSum (coeff X r) t| ≤ ε := by
        intro t ht
        rw [plain_eq]
        exact he t (Icc_subset_Icc hYr₁ le_rfl ht)
      have hsh := LogMoment.shifted h1 h2 hyX hr₁_pos (hr₁_le.trans hrX) hsub_t
      have hmu_le : |(moebius r₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      rw [abs_mul, shift]
      calc |(moebius r₁ : ℝ)| * |raw X Y r r₁ - moment (coeff X r) Y|
          ≤ 1 * (3 * ε * Real.log X) :=
            mul_le_mul hmu_le hsh (abs_nonneg _) zero_le_one
        _ = 3 * ε * Real.log X := one_mul _
    · rw [nsmul_eq_mul, tau]
  calc localFactor X r * |∑ r₁ ∈ r.divisors, (moebius r₁ : ℝ) * shift X Y r r₁|
      ≤ localFactor X r * (tau r * (3 * ε * Real.log X)) :=
        mul_le_mul_of_nonneg_left hsum_bound (ProgressionBridge.local_unit hr0).1
    _ = 3 * ε * Real.log X * tau r * localFactor X r := by ring

def S1Presieved (X Y : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
    vonMangoldt n * W (X - n)

def presieveCut (X : ℕ) (δ : ℝ) : ℕ := ⌊(X : ℝ) ^ (δ / 2)⌋₊

def yDeltaGen (X : ℕ) (δ B₁ : ℝ) : ℕ :=
  ⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁⌋₊

def yDelta (X : ℕ) (δ A : ℝ) : ℕ := yDeltaGen X δ (4 * A + 120)

theorem S1Presieved_fubini {X Y T : ℕ} (ρ : ℕ → ℝ) :
    S1Presieved X Y (boundedSqPresieve T ρ) =
      ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1 := by
  unfold S1Presieved prog
  calc (∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
          vonMangoldt n * boundedSqPresieve T ρ (X - n))
      = ∑ d ∈ Icc 2 Y, ∑ r ∈ Icc 1 (T * T),
          selbergLambda T ρ r * (weight d *
            ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (Nat.lcm d r) n X), vonMangoldt n) := by
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        calc (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
                weight d * (vonMangoldt n * boundedSqPresieve T ρ (X - n)))
            = ∑ n ∈ Icc 1 (X - 2), ∑ r ∈ Icc 1 (T * T),
                if d ∣ X - n ∧ r ∣ X - n then
                  selbergLambda T ρ r * (weight d * vonMangoldt n)
                else 0 := by
              rw [sum_filter]
              refine sum_congr rfl fun n hn => ?_
              obtain ⟨_, hn2⟩ := mem_Icc.mp hn
              have hm : 0 < X - n := by omega
              have hmod : Nat.ModEq d n X ↔ d ∣ X - n :=
                Nat.modEq_iff_dvd' (by omega : n ≤ X)
              rw [presieve_divisor_expansion hm ρ]
              by_cases hd : d ∣ X - n
              · rw [if_pos (hmod.mpr hd), mul_sum, mul_sum]
                have hset : (X - n).divisors.filter (fun r => r ≤ T * T) =
                    (Icc 1 (T * T)).filter (fun r => r ∣ X - n) := by
                  ext r
                  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
                  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm, h.2⟩, h.1.1⟩,
                         fun h => ⟨⟨h.2, hm.ne'⟩, h.1.2⟩⟩
                rw [hset, sum_filter]
                refine sum_congr rfl fun r _ => ?_
                by_cases hr : r ∣ X - n
                · simp [hd, hr]; ring
                · simp [hd, hr]
              · rw [if_neg (fun h => hd (hmod.mp h))]
                symm; refine sum_eq_zero fun r _ => by simp [hd]
          _ = ∑ r ∈ Icc 1 (T * T), ∑ n ∈ Icc 1 (X - 2),
                if d ∣ X - n ∧ r ∣ X - n then
                  selbergLambda T ρ r * (weight d * vonMangoldt n)
                else 0 := sum_comm
          _ = ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r * (weight d *
                ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (Nat.lcm d r) n X),
                  vonMangoldt n) := by
              refine sum_congr rfl fun r _ => ?_
              rw [sum_filter, mul_sum, mul_sum]
              refine sum_congr rfl fun n hn => ?_
              obtain ⟨_, hn2⟩ := mem_Icc.mp hn
              have hiff : (d ∣ X - n ∧ r ∣ X - n) ↔ Nat.ModEq (Nat.lcm d r) n X := by
                rw [Nat.modEq_iff_dvd' (by omega : n ≤ X), Nat.lcm_dvd_iff]
              by_cases h : d ∣ X - n ∧ r ∣ X - n
              · rw [if_pos h, if_pos (hiff.mp h)]
              · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), mul_zero, mul_zero]
    _ = ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ d ∈ Icc 2 Y, weight d *
            ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (Nat.lcm d r) n X),
              vonMangoldt n := by
        rw [sum_comm]
        exact sum_congr rfl fun r _ => by rw [mul_sum]

theorem prog_one_approx {X q : ℕ} (he : Even X) (hl : 1 ≤ Real.log X)
    (hq1 : 1 ≤ q) (hqX : q ≤ X) :
    |prog X q 1 - (X : ℝ) * localFactor X q| ≤ minProgErr X q + (Real.log X) ^ 2 + 2 := by
  have hprog_eq : prog X q 1 = ProgressionBridge.prefixSum X q (X - 2) := rfl
  rw [hprog_eq]
  by_cases hc : Nat.Coprime q X
  · have hodd : _root_.Odd q := odd_of_coprime_even hc he
    have hX2 : X - 2 ≤ X := Nat.sub_le X 2
    have hm1 : |ProgressionBridge.prefixSum X q (X - 2) - ((X - 2 : ℕ) : ℝ) * localFactor X q| ≤
        minProgErr X q := by
      refine le_min ?_ (trivial_prefix_err hl hq1 hqX hX2)
      rw [oddFamily, if_pos hodd]
      exact BVCharacter.estimate hq1 hc hX2
    have hm2 : |((X - 2 : ℕ) : ℝ) * localFactor X q - (X : ℝ) * localFactor X q| ≤ 2 := by
      have hloc := ProgressionBridge.local_unit (X := X) hq1
      have hdiff : |(X : ℝ) - ((X - 2 : ℕ) : ℝ)| ≤ 2 := by
        by_cases h2 : 2 ≤ X
        · rw [Nat.cast_sub h2]; norm_num
        · have : X = 1 := by omega
          subst this; norm_num
      rw [abs_sub_comm, ← sub_mul, abs_mul, abs_of_nonneg hloc.1]
      calc |(X : ℝ) - ((X - 2 : ℕ) : ℝ)| * localFactor X q
          ≤ 2 * 1 := mul_le_mul hdiff hloc.2 hloc.1 (by norm_num)
        _ = 2 := mul_one 2
    have hsq_nn : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
    linarith [(abs_sub_le (ProgressionBridge.prefixSum X q (X - 2))
      (((X - 2 : ℕ) : ℝ) * localFactor X q) ((X : ℝ) * localFactor X q)).trans (add_le_add hm1 hm2)]
  · have hloc0 : localFactor X q = 0 := by unfold localFactor; rw [if_neg hc]
    rw [hloc0, mul_zero, sub_zero, ← hprog_eq]
    have hX1 : 1 ≤ X := by
      by_contra h0
      have : X = 0 := by omega
      subst this; simp at hl; linarith
    have hbad1 := BadModulus.prog_nonunit hX1 hc 1
    have hbad : |prog X q 1| ≤ (Real.log X) ^ 2 :=
      hbad1.trans (by nlinarith [hl])
    have hm_nn := minProgErr_nonneg hl q
    linarith

theorem triple_lcm_sum_le {T Y : ℕ} (g : ℕ → ℝ) (hg : ∀ q ∈ Icc 1 (Y * (T * T)), 0 ≤ g q) :
    (∑ r ∈ Icc 2 (T * T), ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
      ∑ d ∈ Icc 2 Y, g (Nat.lcm d r)) ≤
      ∑ q ∈ Icc 1 (Y * (T * T)), (tau q) ^ 3 * g q := by
  let Q := Y * (T * T)
  have hstep1 : (∑ r ∈ Icc 2 (T * T),
      ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
        ∑ d ∈ Icc 2 Y, g (Nat.lcm d r)) ≤
      ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ d ∈ Icc 2 Y, g (Nat.lcm d (Nat.lcm p.1 p.2)) := by
    calc (∑ r ∈ Icc 2 (T * T),
            ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
              ∑ d ∈ Icc 2 Y, g (Nat.lcm d r))
        = ∑ r ∈ Icc 2 (T * T), ∑ p ∈ Icc 1 T ×ˢ Icc 1 T,
            if Nat.lcm p.1 p.2 = r then ∑ d ∈ Icc 2 Y, g (Nat.lcm d (Nat.lcm p.1 p.2)) else 0 := by
          refine sum_congr rfl fun r _ => ?_
          rw [sum_filter]
          refine sum_congr rfl fun p _ => ?_
          by_cases h : Nat.lcm p.1 p.2 = r
          · rw [if_pos h, if_pos h, h]
          · rw [if_neg h, if_neg h]
      _ = ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ r ∈ Icc 2 (T * T),
            if Nat.lcm p.1 p.2 = r then ∑ d ∈ Icc 2 Y, g (Nat.lcm d (Nat.lcm p.1 p.2)) else 0 :=
          sum_comm
      _ ≤ ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ d ∈ Icc 2 Y, g (Nat.lcm d (Nat.lcm p.1 p.2)) := by
          refine sum_le_sum fun p hp => ?_
          rw [sum_ite_eq]
          split
          · exact le_rfl
          · refine sum_nonneg fun d hd => hg _ ?_
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            have hu1 := mem_Icc.mp h1
            have hu2 := mem_Icc.mp h2
            have hdI := mem_Icc.mp hd
            have hlcm1 : 1 ≤ Nat.lcm d (Nat.lcm p.1 p.2) :=
              Nat.lcm_pos (by omega) (Nat.lcm_pos hu1.1 hu2.1)
            have hlcm2 : Nat.lcm d (Nat.lcm p.1 p.2) ≤ Q :=
              (Nat.div_le_self _ _).trans
                (Nat.mul_le_mul hdI.2 ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hu1.2 hu2.2)))
            exact mem_Icc.mpr ⟨hlcm1, hlcm2⟩
  refine hstep1.trans ?_
  rw [← sum_product']
  calc (∑ z ∈ (Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Y, g (Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2)))
      = ∑ z ∈ (Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Y,
          ∑ q ∈ Icc 1 Q, if Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q then g q else 0 := by
        refine sum_congr rfl fun z hz => ?_
        obtain ⟨hp, hd⟩ := mem_product.mp hz
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hu1 := mem_Icc.mp h1
        have hu2 := mem_Icc.mp h2
        have hdI := mem_Icc.mp hd
        have hmem : Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) ∈ Icc 1 Q :=
          mem_Icc.mpr ⟨Nat.lcm_pos (by omega) (Nat.lcm_pos hu1.1 hu2.1),
            (Nat.div_le_self _ _).trans
              (Nat.mul_le_mul hdI.2 ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hu1.2 hu2.2)))⟩
        rw [sum_ite_eq, if_pos hmem]
    _ = ∑ q ∈ Icc 1 Q, ∑ z ∈ ((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Y).filter
          (fun z => Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q), g q := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => (sum_filter _ _).symm
    _ ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 3 * g q := by
        refine sum_le_sum fun q hq => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hg q hq)
        have hq0 : 0 < q := (mem_Icc.mp hq).1
        have hsub : ((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Y).filter
            (fun z => Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q) ⊆
            (q.divisors ×ˢ q.divisors) ×ˢ q.divisors := by
          intro z hz
          obtain ⟨_, hl⟩ := mem_filter.mp hz
          rw [← hl] at hq0 ⊢
          exact mem_product.mpr ⟨mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), hq0.ne'⟩,
             Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _), hq0.ne'⟩⟩,
             Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _, hq0.ne'⟩⟩
        have hc : (((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 2 Y).filter
            (fun z => Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q)).card ≤ q.divisors.card ^ 3 :=
          (card_le_card hsub).trans_eq (by simp [card_product, pow_three, mul_assoc])
        rw [tau]
        exact_mod_cast hc

/-- Unconditional ZFC proof of Paper 7, Theorem 1.4(ii) (`eq:S1-Wplus`) for any
    cutoff exponent `B₁ ≥ 2 * A + 76` across the ENTIRE range `0 < δ < 1/4`. -/
theorem S1Presieved_unconditional_gen {δ A B₁ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (ha : 0 < A) (hB₁ : 2 * A + 76 ≤ B₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ρ : ℕ → ℕ → ℝ,
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        |S1Presieved X (yDeltaGen X δ B₁) (boundedSqPresieve (presieveCut X δ) (ρ X)) -
          (X : ℝ) * singular X| ≤ K * scale X A := by
  let η : ℝ := (1 / 2 - 2 * δ) / 2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨K₁, hK₁, hS1⟩ := SiegelEnd.four .small A ha
  obtain ⟨M, hM, hplain⟩ := plain_uniform_any_eta hη (A := A + 7) (by linarith)
  obtain ⟨B_bv, hB_bv, hbv⟩ := odd_family_bv (b := 2 * A + 68) (by linarith)
  let C_cs : ℝ := √(5 * (2 : ℝ) ^ 64 * B_bv)
  refine ⟨K₁ + 2304 * M + C_cs + 3 * (2 : ℝ) ^ 8 + 1, by positivity, ?_⟩
  have hT_ge1 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hY_lo : ∀ᶠ X : ℕ in atTop, root X (1 / 4) ≤ (yDeltaGen X δ B₁ : ℝ) := by
    have hexp : 0 < (1 / 4 - δ) / 2 := by linarith
    have hr_big := ((tendsto_rpow_atTop hexp).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin B₁ ((1 / 4 - δ) / 2) hexp, hr_big, eventually_ge_atTop 2]
      with X hm hr4 hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    have hdiv : 2 * root X (1 / 4) ≤ (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
      calc 2 * root X (1 / 4) * (Real.log X) ^ B₁
          ≤ 2 * root X (1 / 4) * (root X ((1 / 4 - δ) / 2) / 2) :=
            mul_le_mul_of_nonneg_left hm (by unfold root; positivity)
        _ = (X : ℝ) ^ (1 / 4 + (1 / 4 - δ) / 2) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ ((1 / 4 - δ) / 2) / 2) =
              (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ ((1 / 4 - δ) / 2) by ring,
              ← Real.rpow_add hXp]
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁)
    have hge1 : 1 ≤ root X (1 / 4) := Real.one_le_rpow h1.le (by norm_num)
    change root X (1 / 4) ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁⌋₊ : ℝ)
    linarith
  have hYr_lo : ∀ᶠ X : ℕ in atTop,
      root X η ≤ ((yDeltaGen X δ B₁ / (presieveCut X δ * presieveCut X δ) : ℕ) : ℝ) := by
    have hr_big := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin B₁ (η / 2) (by positivity), hr_big, hT_ge1, eventually_ge_atTop 2]
      with X hm hr4 hT2 hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    let T := presieveCut X δ
    let Y := yDeltaGen X δ B₁
    have hT_pos : 0 < T * T := by
      have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; linarith)
      exact Nat.mul_pos hT1 hT1
    have hTT_le : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
      push_cast
      calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hr_ge1 : 1 ≤ root X η := Real.one_le_rpow h1.le hη.le
    have hY_ge : 2 * ((root X η + 1) * ((T * T : ℕ) : ℝ)) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
      have h2r : 2 * (root X η + 1) ≤ 4 * root X η := by linarith
      calc 2 * ((root X η + 1) * ((T * T : ℕ) : ℝ)) * (Real.log X) ^ B₁
          = (2 * (root X η + 1)) * ((T * T : ℕ) : ℝ) * (Real.log X) ^ B₁ := by ring
        _ ≤ (4 * root X η) * (X : ℝ) ^ δ * (root X (η / 2) / 2) := by
            refine mul_le_mul (mul_le_mul h2r hTT_le (Nat.cast_nonneg _) (by unfold root; positivity))
              hm (by positivity) (by unfold root; positivity)
        _ = 2 * (root X η * (X : ℝ) ^ δ * root X (η / 2)) := by ring
        _ ≤ root X (η / 2) * (root X η * (X : ℝ) ^ δ * root X (η / 2)) :=
            mul_le_mul_of_nonneg_right (by dsimp [root] at hr4 ⊢; linarith) (by unfold root; positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            have heq : (X : ℝ) ^ (η / 2) * ((X : ℝ) ^ η * (X : ℝ) ^ δ * (X : ℝ) ^ (η / 2)) =
                (X : ℝ) ^ (η / 2 + η + δ + η / 2) := by
              rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]; ring_nf
            rw [heq]; congr 1; unfold η; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁)
    have hTT_ge1 : (1 : ℝ) ≤ ((T * T : ℕ) : ℝ) := by exact_mod_cast hT_pos
    have hY_mul : (⌊root X η⌋₊ + 1 : ℕ) * (T * T) ≤ Y := by
      have hcast : (((⌊root X η⌋₊ + 1) * (T * T) : ℕ) : ℝ) ≤ (Y : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfl_r : (⌊root X η⌋₊ : ℝ) ≤ root X η := Nat.floor_le (by unfold root; positivity)
        have hprod1 : ((⌊root X η⌋₊ : ℝ) + 1) * ((T * T : ℕ) : ℝ) ≤
            (root X η + 1) * ((T * T : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hfl_r]) (by positivity)
        have hprod2 : 2 * ((root X η + 1) * ((T * T : ℕ) : ℝ)) ≤ (Y : ℝ) + 1 := by
          change _ ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁⌋₊ : ℝ) + 1
          linarith only [hY_ge, hfl]
        have hge2 : (1 : ℝ) ≤ (root X η + 1) * ((T * T : ℕ) : ℝ) := by
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ (root X η + 1) * ((T * T : ℕ) : ℝ) :=
                mul_le_mul (by linarith only [hr_ge1]) hTT_ge1 zero_le_one (by linarith only [hr_ge1])
        linarith only [hprod1, hprod2, hge2]
      exact_mod_cast hcast
    have hdiv_nat : ⌊root X η⌋₊ + 1 ≤ Y / (T * T) :=
      (Nat.le_div_iff_mul_le hT_pos).mpr hY_mul
    calc root X η ≤ (⌊root X η⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      _ ≤ ((Y / (T * T) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
  filter_upwards [hS1, hplain, hbv, hT_ge1, hY_lo, hYr_lo, absorb (A + 10), absorb A]
    with X h1_main hp_unif hbv_X hT2 hY4 hYr_eta hxA10 hxA he ρ hρ
  obtain ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  obtain ⟨h9, hl, _⟩ := hxA
  obtain ⟨_, _, hcostA10⟩ := hxA10
  have hlog_pos : 0 < Real.log X := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let T := presieveCut X δ
  let Y := yDeltaGen X δ B₁
  let Q := Y * (T * T)
  have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; linarith)
  have hX1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hTT_le : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
    push_cast
    calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
      _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
  have hY_le_roof : (Y : ℝ) ≤ Paper7Moving.roof X A := by
    unfold Paper7Moving.roof
    refine (Nat.floor_le (by positivity)).trans ?_
    have hnum : (X : ℝ) ^ (1 / 2 - δ) ≤ Real.sqrt X := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1_r (by linarith)
    calc (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁
        ≤ Real.sqrt X / (Real.log X) ^ B₁ :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ Real.sqrt X / (Real.log X) ^ (MovingScale.index A) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog_pos _)
            (Real.rpow_le_rpow_of_exponent_le hl (by unfold MovingScale.index; linarith))
  have hQ_bv : (Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 68 + 8) := by
    dsimp only [Q]
    rw [Nat.cast_mul]
    calc (Y : ℝ) * ((T * T : ℕ) : ℝ)
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ B₁) * (X : ℝ) ^ δ :=
          mul_le_mul (Nat.floor_le (by positivity)) hTT_le (Nat.cast_nonneg _) (by positivity)
      _ = Real.sqrt X / (Real.log X) ^ B₁ := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hXp, show 1 / 2 - δ + δ = 1 / 2 by ring,
            ← Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 68 + 8) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog_pos _)
            (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have hQ_nsqrt : Q ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Q : ℝ) ≤ Real.sqrt X :=
      hQ_bv.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hQX : Q ≤ X := hQ_nsqrt.trans (Nat.sqrt_le_self X)
  have hYX : Y ≤ X := (Nat.le_mul_of_pos_right Y (Nat.mul_pos hT1 hT1)).trans hQX
  have hTT_X : T * T ≤ X := by
    have hY1 : 1 ≤ Y := by
      have : (1 : ℝ) ≤ (Y : ℝ) := (Real.one_le_rpow hX1_r (by norm_num)).trans hY4
      exact_mod_cast this
    exact (Nat.le_mul_of_pos_left (T * T) hY1).trans hQX
  rw [S1Presieved_fubini]
  have hr1_split : (∑ r ∈ Icc 1 (T * T), selbergLambda T (ρ X) r *
      ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1) =
      S1 X Y + ∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
        ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1 := by
    have hI : Icc 1 (T * T) = insert 1 (Icc 2 (T * T)) := by
      ext r; simp only [mem_Icc, mem_insert]
      have : 1 ≤ T * T := Nat.mul_pos hT1 hT1
      omega
    rw [hI, sum_insert (by simp), selbergLambda_one hT1 (ρ X) hρ1, one_mul]
    congr 1
    refine sum_congr rfl fun d _ => by rw [Nat.lcm_one_right]; rfl
  rw [hr1_split]
  have h_r1 : |S1 X Y - (X : ℝ) * singular X| ≤ K₁ * scale X A := by
    have hfl_Y : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
    have h_call := h1_main he (Y : ℝ) hY4 hY_le_roof
    simpa [Paper7Criterion.value, hfl_Y] using h_call
  have h_r2_split : (∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
      ∑ d ∈ Icc 2 Y, weight d * prog X (Nat.lcm d r) 1) =
      ((X : ℝ) * ∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
        ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)) +
      (∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
        ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h_r2_main : |(X : ℝ) * ∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
      ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤ 2304 * M * scale X A := by
    rw [abs_mul, abs_of_nonneg hXp.le]
    have hinner : |∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
        ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤
        2304 * M / (Real.log X) ^ A := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ r ∈ Icc 2 (T * T),
          |selbergLambda T (ρ X) r * ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| ≤
            3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
              ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) := by
        intro r hr
        obtain ⟨hr2, hrTT⟩ := mem_Icc.mp hr
        by_cases hsf : Squarefree r
        · by_cases hcop : Nat.Coprime r X
          · have hr0 : 0 < r := by omega
            have hrX : r ≤ X := hrTT.trans hTT_X
            have hYr_ge : Y / (T * T) ≤ Y / r := Nat.div_le_div_left hrTT hr0
            have hYr_root : root X η ≤ ((Y / r : ℕ) : ℝ) :=
              hYr_eta.trans (by exact_mod_cast hYr_ge)
            have hYr1 : 1 ≤ Y / r := by
              have : (1 : ℝ) ≤ ((Y / r : ℕ) : ℝ) :=
                (Real.one_le_rpow hX1_r hη.le).trans hYr_root
              exact_mod_cast this
            have he_r : ∀ t ∈ Icc (Y / r) Y, |plain (r * X) t| ≤ M / (Real.log X) ^ (A + 10) := by
              intro t ht
              have hrX_pos : 0 < r * X := Nat.mul_pos hr0 (by omega)
              have hrX_cube : r * X ≤ X ^ 3 := by
                calc r * X ≤ X * X := Nat.mul_le_mul_right X hrX
                  _ ≤ X * X * X := Nat.le_mul_of_pos_right _ (by omega)
                  _ = X ^ 3 := by ring
              have ht_lo : root X η ≤ (t : ℝ) :=
                hYr_root.trans (by exact_mod_cast (mem_Icc.mp ht).1)
              have ht_hi : t ≤ X := (mem_Icc.mp ht).2.trans hYX
              simpa [show A + 7 + 3 = A + 10 by ring] using
                hp_unif (r * X) t hrX_pos hrX_cube ht_lo ht_hi
            have hhz := higher_zero_annihilation hr2 hrX hYX hYr1 he_r
            have hlam := selbergLambda_abs_le_tau_sq T (ρ X) zero_le_one hρ_bd hr0
            rw [one_pow, one_mul] at hlam
            rw [abs_mul]
            calc |selbergLambda T (ρ X) r| *
                    |∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)|
                ≤ (tau r) ^ 2 *
                    (3 * (M / (Real.log X) ^ (A + 10)) * Real.log X * tau r * localFactor X r) :=
                  mul_le_mul hlam hhz (abs_nonneg _) (sq_nonneg _)
              _ = 3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
                    ((tau r) ^ 3 * (r.totient : ℝ)⁻¹) := by
                  unfold localFactor; rw [if_pos hcop]; ring
          · rw [selbergLambda_zero_of_not_coprime T X (ρ X) hρ_cop hcop, zero_mul, abs_zero]
            have htr := tau_nonneg r; positivity
        · rw [selbergLambda_zero_of_not_squarefree T (ρ X) hρ_sf hsf, zero_mul, abs_zero]
          have htr := tau_nonneg r; positivity
      apply (sum_le_sum hterm).trans
      rw [← mul_sum]
      have htot_sum : (∑ r ∈ Icc 2 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹) ≤
          3 * 2 ^ 8 * (Real.log X) ^ 9 := by
        calc (∑ r ∈ Icc 2 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹)
            ≤ ∑ r ∈ Icc 1 X, (tau r) ^ 3 * (3 * Real.log X * (r : ℝ)⁻¹) := by
              refine (sum_le_sum fun r hr => ?_).trans
                (sum_le_sum_of_subset_of_nonneg
                  (Icc_subset_Icc (by decide) hTT_X)
                  (fun r _ _ => mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity)))
              obtain ⟨hr2, hrTT⟩ := mem_Icc.mp hr
              exact mul_le_mul_of_nonneg_left
                (BVArithmetic.reciprocal hl (by omega) (hrTT.trans hTT_X))
                (pow_nonneg (tau_nonneg r) 3)
          _ = 3 * Real.log X * ∑ r ∈ Icc 1 X, (tau r) ^ 3 * (r : ℝ)⁻¹ := by
              rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
          _ ≤ 3 * Real.log X * (H X) ^ (2 ^ 3) :=
              mul_le_mul_of_nonneg_left (tau_pow_inv_sum 3 X) (by positivity)
          _ ≤ 3 * Real.log X * (2 * Real.log X) ^ 8 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 8) (by positivity)
          _ = 3 * 2 ^ 8 * (Real.log X) ^ 9 := by ring
      have hLA := Real.rpow_pos_of_pos hlog_pos A
      have hpow10 : (Real.log X) ^ (A + 10) = (Real.log X) ^ A * (Real.log X) ^ 10 := by
        rw [show A + 10 = A + ((10 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hlog_pos, Real.rpow_natCast]
      calc 3 * (M / (Real.log X) ^ (A + 10)) * Real.log X *
              (∑ r ∈ Icc 2 (T * T), (tau r) ^ 3 * (r.totient : ℝ)⁻¹)
          ≤ 3 * (M / (Real.log X) ^ (A + 10)) * Real.log X * (3 * 2 ^ 8 * (Real.log X) ^ 9) :=
            mul_le_mul_of_nonneg_left htot_sum (by positivity)
        _ = 2304 * M / (Real.log X) ^ A := by
            rw [hpow10]; field_simp [hlog_pos.ne', hLA.ne']; ring
    calc (X : ℝ) * |∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
            ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)|
        ≤ (X : ℝ) * (2304 * M / (Real.log X) ^ A) :=
          mul_le_mul_of_nonneg_left hinner hXp.le
      _ = 2304 * M * scale X A := by unfold scale; ring
  have h_r2_err : |∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
      ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))| ≤
      (C_cs + 3 * (2 : ℝ) ^ 8) * scale X A := by
    let g (q : ℕ) : ℝ := Real.log X * (minProgErr X q + (Real.log X) ^ 2 + 2)
    have hg_nn : ∀ q ∈ Icc 1 Q, 0 ≤ g q := fun q _ =>
      mul_nonneg hlog_pos.le (add_nonneg (add_nonneg (minProgErr_nonneg hl q) (sq_nonneg _)) zero_le_two)
    have hstep1 : |∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
        ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))| ≤
        ∑ q ∈ Icc 1 Q, (tau q) ^ 3 * g q := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun r hr => ?_).trans (triple_lcm_sum_le g hg_nn)
      rw [abs_mul]
      have hlam_le : |selbergLambda T (ρ X) r| ≤
          ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ) := by
        unfold selbergLambda
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
        obtain ⟨hpI, _⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpI
        rw [abs_mul]
        exact mul_le_one₀ (hρ_bd p.1 h1) (abs_nonneg _) (hρ_bd p.2 h2)
      have hd_le : |∑ d ∈ Icc 2 Y, weight d *
          (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))| ≤
          ∑ d ∈ Icc 2 Y, g (Nat.lcm d r) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
        obtain ⟨hd2, hdY⟩ := mem_Icc.mp hd
        obtain ⟨hr2, hrTT⟩ := mem_Icc.mp hr
        have hq1 : 1 ≤ Nat.lcm d r := Nat.lcm_pos (by omega) (by omega)
        have hqX : Nat.lcm d r ≤ X :=
          ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hdY hrTT)).trans hQX
        have hw_le : |weight d| ≤ Real.log X :=
          BadModulus.weight_bound (by omega) (hdY.trans hYX)
        rw [abs_mul]
        exact mul_le_mul hw_le (prog_one_approx he hl hq1 hqX) (abs_nonneg _) hlog_pos.le
      calc |selbergLambda T (ρ X) r| *
              |∑ d ∈ Icc 2 Y, weight d *
                (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))|
          ≤ (∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ)) *
              (∑ d ∈ Icc 2 Y, g (Nat.lcm d r)) :=
            mul_le_mul hlam_le hd_le (abs_nonneg _)
              (sum_nonneg fun p _ => zero_le_one)
        _ = ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
              ∑ d ∈ Icc 2 Y, g (Nat.lcm d r) := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
    refine hstep1.trans ?_
    have hsplit_g : (∑ q ∈ Icc 1 Q, (tau q) ^ 3 * g q) =
        Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 3 * minProgErr X q) +
          (Real.log X * ((Real.log X) ^ 2 + 2)) * ∑ q ∈ Icc 1 Q, (tau q) ^ 3 := by
      simp only [g, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun q _ => by ring
    rw [hsplit_g]
    have herr1 : Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 3 * minProgErr X q) ≤
        C_cs * scale X A := by
      have hbv_Q : (∑ q ∈ Icc 1 Q, oddFamily X q) ≤ B_bv * scale X (2 * A + 68) :=
        hbv_X Q hQ_bv
      have hcs := tau_pow_minProgErr_cauchy (k := 3) hl hQX
      have hsum_nn : 0 ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 3 * minProgErr X q :=
        sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nonneg q) 3) (minProgErr_nonneg hl q)
      have hsq_le : (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 3 * minProgErr X q) ^ 2 ≤
          (C_cs * scale X A) ^ 2 := by
        calc (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 3 * minProgErr X q) ^ 2
            = (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 3 * minProgErr X q) ^ 2 := by ring
          _ ≤ (Real.log X) ^ 2 * (5 * (2 : ℝ) ^ 64 * (X : ℝ) * (Real.log X) ^ 65 *
                ∑ q ∈ Icc 1 Q, oddFamily X q) := by
              simpa [show 2 ^ (2 * 3) = 64 by norm_num] using
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ (Real.log X) ^ 2 * (5 * (2 : ℝ) ^ 64 * (X : ℝ) * (Real.log X) ^ 65 *
                (B_bv * scale X (2 * A + 68))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbv_Q (by positivity)) (sq_nonneg _)
          _ ≤ (C_cs * scale X A) ^ 2 := by
              dsimp [C_cs]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              unfold scale
              have hLA := Real.rpow_pos_of_pos hlog_pos A
              have hLB := Real.rpow_pos_of_pos hlog_pos (2 * A + 68)
              have hpow : (Real.log X) ^ (2 * A + 68) =
                  ((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 67 * Real.log X := by
                rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, mul_comm A 2,
                  show 2 * A + 68 = 2 * A + ((67 : ℕ) : ℝ) + 1 by push_cast; ring,
                  Real.rpow_add hlog_pos, Real.rpow_one, Real.rpow_add hlog_pos, Real.rpow_natCast]
              have hstep : 5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 * (Real.log X) ^ 67 /
                  (Real.log X) ^ (2 * A + 68) ≤
                  5 * (2 : ℝ) ^ 64 * B_bv * ((X : ℝ) / (Real.log X) ^ A) ^ 2 := by
                rw [hpow, div_pow]
                have hcancel : 5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 * (Real.log X) ^ 67 /
                    (((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 67 * Real.log X) =
                    (5 * (2 : ℝ) ^ 64 * B_bv * ((X : ℝ) ^ 2 / ((Real.log X) ^ A) ^ 2)) /
                      Real.log X := by
                  field_simp [hlog_pos.ne', hLA.ne']; ring
                rw [hcancel]
                exact div_le_self (by positivity) hl
              calc (Real.log X) ^ 2 * (5 * (2 : ℝ) ^ 64 * (X : ℝ) * (Real.log X) ^ 65 *
                      (B_bv * ((X : ℝ) / (Real.log X) ^ (2 * A + 68))))
                  = 5 * (2 : ℝ) ^ 64 * B_bv * (X : ℝ) ^ 2 * (Real.log X) ^ 67 /
                      (Real.log X) ^ (2 * A + 68) := by
                    field_simp [hLB.ne']; ring
                _ ≤ 5 * (2 : ℝ) ^ 64 * B_bv * ((X : ℝ) / (Real.log X) ^ A) ^ 2 := hstep
      have hrhs_nn : 0 ≤ C_cs * scale X A := by dsimp [C_cs]; unfold scale; positivity
      rw [← Real.sqrt_sq (mul_nonneg hlog_pos.le hsum_nn), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_le
    have herr2 : (Real.log X * ((Real.log X) ^ 2 + 2)) * (∑ q ∈ Icc 1 Q, (tau q) ^ 3) ≤
        3 * (2 : ℝ) ^ 8 * scale X A := by
      have hHQ : H Q ≤ 2 * Real.log X :=
        (hmono hQX).trans (by unfold H; linarith)
      have htau_Q : (∑ q ∈ Icc 1 Q, (tau q) ^ 3) ≤ (Nat.sqrt X : ℝ) * (2 : ℝ) ^ 8 * (Real.log X) ^ 8 := by
        calc (∑ q ∈ Icc 1 Q, (tau q) ^ 3)
            ≤ (Q : ℝ) * (H Q) ^ 8 := tau_pow_sum 3 Q
          _ ≤ (Nat.sqrt X : ℝ) * (2 * Real.log X) ^ 8 :=
              mul_le_mul (by exact_mod_cast hQ_nsqrt) (pow_le_pow_left₀ (hpos Q) hHQ 8)
                (pow_nonneg (hpos Q) 8) (Nat.cast_nonneg _)
          _ = (Nat.sqrt X : ℝ) * (2 : ℝ) ^ 8 * (Real.log X) ^ 8 := by ring
      have hL3 : Real.log X * ((Real.log X) ^ 2 + 2) ≤ 3 * (Real.log X) ^ 3 := by
        have h2L2 : (2 : ℝ) ≤ 2 * (Real.log X) ^ 2 := by
          have : (1 : ℝ) ≤ (Real.log X) ^ 2 := one_le_pow₀ hl
          linarith only [this]
        calc Real.log X * ((Real.log X) ^ 2 + 2)
            ≤ Real.log X * ((Real.log X) ^ 2 + 2 * (Real.log X) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [h2L2]) hlog_pos.le
          _ = 3 * (Real.log X) ^ 3 := by ring
      calc (Real.log X * ((Real.log X) ^ 2 + 2)) * (∑ q ∈ Icc 1 Q, (tau q) ^ 3)
          ≤ (3 * (Real.log X) ^ 3) * ((Nat.sqrt X : ℝ) * (2 : ℝ) ^ 8 * (Real.log X) ^ 8) :=
            mul_le_mul hL3 htau_Q (sum_nonneg fun q _ => pow_nonneg (tau_nonneg q) 3) (by positivity)
        _ ≤ 3 * (2 : ℝ) ^ 8 * (minorCost X * (Real.log X) ^ 10) := by
            unfold minorCost
            have : (3 * (Real.log X) ^ 3) * ((Nat.sqrt X : ℝ) * (2 : ℝ) ^ 8 * (Real.log X) ^ 8) =
                3 * (2 : ℝ) ^ 8 * ((Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 9) := by ring
            rw [this]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 9
                ≤ 16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 10 := by
                  have h9_10 : (Real.log X) ^ 9 ≤ (Real.log X) ^ 10 := by
                    calc (Real.log X) ^ 9 = (Real.log X) ^ 9 * 1 := (mul_one _).symm
                      _ ≤ (Real.log X) ^ 9 * Real.log X :=
                          mul_le_mul_of_nonneg_left hl (by positivity)
                      _ = (Real.log X) ^ 10 := by ring
                  calc (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 9
                      ≤ (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 10 :=
                        mul_le_mul_of_nonneg_left h9_10 (by positivity)
                    _ ≤ 16 * ((Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 10) :=
                        le_mul_of_one_le_left (by positivity) (by norm_num)
                    _ = 16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 10 := by ring
              _ = (16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2) * (Real.log X) ^ 10 := by ring
        _ ≤ 3 * (2 : ℝ) ^ 8 * (scale X (A + 10) * (Real.log X) ^ 10) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcostA10 (by positivity)) (by positivity)
        _ = 3 * (2 : ℝ) ^ 8 * scale X A := by
            unfold scale
            have hLA := Real.rpow_pos_of_pos hlog_pos A
            rw [show A + 10 = A + ((10 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_add hlog_pos, Real.rpow_natCast]
            field_simp [hlog_pos.ne', hLA.ne']; ring
    exact (add_le_add herr1 herr2).trans_eq (by ring)
  rw [h_r2_split]
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  calc |(S1 X Y + (((X : ℝ) * ∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
          ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)) +
        (∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
          ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))))) -
          (X : ℝ) * singular X|
      = |(S1 X Y - (X : ℝ) * singular X) +
          (((X : ℝ) * ∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
            ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)) +
          (∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
            ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))))| := by
        ring_nf
    _ ≤ |S1 X Y - (X : ℝ) * singular X| +
          (|(X : ℝ) * ∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
              ∑ d ∈ Icc 2 Y, weight d * localFactor X (Nat.lcm d r)| +
           |∑ r ∈ Icc 2 (T * T), selbergLambda T (ρ X) r *
              ∑ d ∈ Icc 2 Y, weight d * (prog X (Nat.lcm d r) 1 - (X : ℝ) * localFactor X (Nat.lcm d r))|) :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ K₁ * scale X A + (2304 * M * scale X A + (C_cs + 3 * (2 : ℝ) ^ 8) * scale X A) :=
        add_le_add h_r1 (add_le_add h_r2_main h_r2_err)
    _ ≤ (K₁ + 2304 * M + C_cs + 3 * (2 : ℝ) ^ 8 + 1) * scale X A := by
        linarith only [hs_nn]

/-- Literal `B_1 = 4A + 120` specialization (`Paper 7`, Theorem 1.4(ii), `eq:S1-Wplus`). -/
theorem theorem14ii_S1_unconditional {δ A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ρ : ℕ → ℕ → ℝ,
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        |S1Presieved X (yDelta X δ A) (boundedSqPresieve (presieveCut X δ) (ρ X)) -
          (X : ℝ) * singular X| ≤ K * scale X A :=
  S1Presieved_unconditional_gen hδ0 hδ1 ha (by linarith)

/- ### 5. Theorem 1.4(iii): Finite-Mass Elimination of `e = 1` Log Blowup and `g_zero` Lower Bound -/

/-- Paper 7, Theorem 1.4(iii) (`eq:I1-Wplus-mass`):
    Eliminates the logarithmic blowup of `e = 1` whenever the pre-sieved sequence
    has `O(X / log X)` total mass. -/
theorem theorem14iii_finite_mass (X Y : ℕ) (W : ℕ → ℝ) (hW : ∀ m, 0 ≤ W m) :
    (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Y < X - n),
      vonMangoldt n * W (X - n) * ((moebius (X - n) : ℝ) ^ 2) * Real.log ((X - n : ℕ) : ℝ)) ≤
      Real.log X * ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) := by
  rw [mul_sum]
  refine (sum_le_sum fun n hn => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => mul_nonneg (Real.log_natCast_nonneg X)
        (mul_nonneg vonMangoldt_nonneg (hW (X - n)))))
  obtain ⟨hI, _⟩ := mem_filter.mp hn
  obtain ⟨_, hn2⟩ := mem_Icc.mp hI
  have hm1 : 1 ≤ X - n := by omega
  have hmX : X - n ≤ X := Nat.sub_le X n
  have hmu2 : (moebius (X - n) : ℝ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have h1 : |(moebius (X - n) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact pow_le_one₀ (abs_nonneg _) h1
  have hlog : Real.log ((X - n : ℕ) : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX)
  have hlog_nn : 0 ≤ Real.log ((X - n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hvW : 0 ≤ vonMangoldt n * W (X - n) := mul_nonneg vonMangoldt_nonneg (hW (X - n))
  calc vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) ^ 2 * Real.log ((X - n : ℕ) : ℝ)
      ≤ vonMangoldt n * W (X - n) * 1 * Real.log X :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmu2 hvW) hlog hlog_nn (mul_nonneg hvW zero_le_one)
    _ = Real.log X * (vonMangoldt n * W (X - n)) := by ring

def I1PresievedMinus (X Y : ℕ) (f W : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Y < X - n ∧ moebius (X - n) = 1),
    f n * W (X - n) * Real.log ((X - n : ℕ) : ℝ)

def I1PresievedPlus (X Y : ℕ) (f W : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Y < X - n ∧ moebius (X - n) = -1),
    f n * W (X - n) * Real.log ((X - n : ℕ) : ℝ)

/-- Exact zero-error invariance of the even-`ω` negative part `I_1^{W^+, -}` under
    replacing `Λ` by `g_zero` (`Paper 7`, Theorem 1.4(iii), line 358). -/
theorem even_omega_gzero_exact (X Y : ℕ) (W : ℕ → ℝ) :
    I1PresievedMinus X Y vonMangoldt W = I1PresievedMinus X Y (DeletedPowers.gzero X) W := by
  unfold I1PresievedMinus DeletedPowers.gzero
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hI, _, hmu1⟩ := mem_filter.mp hn
  obtain ⟨_, hn2⟩ := mem_Icc.mp hI
  have hm2 : 2 ≤ X - n := by omega
  have hlam0 : vonMangoldt (X - n) = 0 := by
    by_contra hne
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff (X - n)).mp (vonMangoldt_ne_zero_iff.mp hne)
    rw [← hpk] at hmu1
    by_cases hk1 : k = 1
    · subst hk1
      rw [pow_one, moebius_apply_prime hp] at hmu1
      norm_num at hmu1
    · have hnsf : ¬ Squarefree (p ^ k) := by
        intro hsf
        have hpp : p * p ∣ p ^ k := by
          simpa [sq] using Nat.pow_dvd_pow p (by omega : 2 ≤ k)
        exact hp.not_unit (hsf p hpp)
      rw [moebius_eq_zero_of_not_squarefree hnsf] at hmu1
      norm_num at hmu1
  rw [if_pos hlam0]

theorem cell_one_split (X Y : ℕ) (f W : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hW_nn : ∀ m, 0 ≤ W m) :
    (∑ n ∈ Icc 1 (X - 2), f n * W (X - n) * Paper7Cut.cell (X - n) 1 Y) =
      I1PresievedPlus X Y f W - I1PresievedMinus X Y f W ∧
    0 ≤ I1PresievedPlus X Y f W := by
  refine ⟨?_, sum_nonneg fun n hn => ?_⟩
  · unfold I1PresievedPlus I1PresievedMinus
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold Paper7Cut.cell Paper7Cut.weight
    rw [if_pos (one_dvd _), Nat.div_one]
    by_cases hy : Y < X - n
    · rw [if_pos hy]
      have htri : moebius (X - n) = 0 ∨ moebius (X - n) = 1 ∨ moebius (X - n) = -1 := by
        have hab := abs_le.mp (abs_moebius_le_one (n := X - n))
        omega
      rcases htri with h0 | h1 | hm1
      · simp [hy, h0]
      · simp [hy, h1]
      · simp [hy, hm1]
    · simp [hy]
  · obtain ⟨hI, _⟩ := mem_filter.mp hn
    obtain ⟨_, hn2⟩ := mem_Icc.mp hI
    exact mul_nonneg (mul_nonneg (hf_nn n) (hW_nn (X - n)))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - n by omega)))

theorem presieved_gzero_identity (X Y : ℕ) (W : ℕ → ℝ) :
    (∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
      DeletedPowers.gzero X n * W (X - n)) +
      movingSum X Y (fun n => DeletedPowers.gzero X n * W (X - n)) = 0 := by
  have h1 : DeletedPowers.gzero X 1 = 0 := by simp [DeletedPowers.gzero]
  rw [moving_rows X Y _ (by simp [h1])]
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨_, hn2⟩ := mem_Icc.mp hn
  have hlow : (∑ d ∈ Icc 2 Y, if Nat.ModEq d n X then
      weight d * (DeletedPowers.gzero X n * W (X - n)) else 0) =
      WeightedPan.low (X - n) Y * (DeletedPowers.gzero X n * W (X - n)) := by
    simp only [WeightedPan.low, sum_mul, ite_mul, zero_mul, Nat.modEq_iff_dvd' (by omega : n ≤ X)]
  rw [hlow]
  have hprod0 : DeletedPowers.gzero X n * vonMangoldt (X - n) = 0 := by
    unfold DeletedPowers.gzero
    split_ifs with hz
    · rw [hz, mul_zero]
    · rw [zero_mul]
  calc WeightedPan.low (X - n) Y * (DeletedPowers.gzero X n * W (X - n)) +
          DeletedPowers.gzero X n * W (X - n) * (vonMangoldt (X - n) - WeightedPan.low (X - n) Y)
      = (DeletedPowers.gzero X n * vonMangoldt (X - n)) * W (X - n) := by ring
    _ = 0 := by rw [hprod0, zero_mul]

/-- Unconditional ZFC `g_zero` parity lower bound (`Paper 7`, Theorem 1.4(iii)):
    `I_1^{W^+, -}(X; Y_δ) ≥ S(X) X + ∑_{2 ≤ e ≤ E_δ} S_{2, e}^{W^+, mov}(X; Y_δ) - O_A(X/(log X)^A)`. -/
theorem theorem14iii_gzero_lower {δ A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ρ : ℕ → ℕ → ℝ,
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        let W := boundedSqPresieve (presieveCut X δ) (ρ X)
        let Y := yDelta X δ A
        (X : ℝ) * singular X +
          (∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * cell (X - n) e Y) -
          K * scale X A ≤ I1PresievedMinus X Y vonMangoldt W := by
  obtain ⟨K₁, hK₁, hS1W⟩ := theorem14ii_S1_unconditional hδ0 hδ1 ha
  refine ⟨K₁ + 7, by positivity, ?_⟩
  have hT_ge1 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hY_hi : ∀ᶠ X : ℕ in atTop,
      ((yDelta X δ A : ℕ) : ℝ) * (Real.log X) ^ 3 ≤ scale X A := by
    have hexp : 0 < 1 / 2 + δ := by linarith
    filter_upwards [margin (5 * A + 123) (1 / 2 + δ) hexp, eventually_ge_atTop 3] with X hm hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    have hLA := Real.rpow_pos_of_pos hl A
    have hLB := Real.rpow_pos_of_pos hl (4 * A + 120)
    have hY_le : ((yDelta X δ A : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 120) :=
      Nat.floor_le (by positivity)
    calc ((yDelta X δ A : ℕ) : ℝ) * (Real.log X) ^ 3
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 120)) * (Real.log X) ^ 3 :=
          mul_le_mul_of_nonneg_right hY_le (by positivity)
      _ ≤ (X : ℝ) / (Real.log X) ^ A := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hLB hLA]
          have hpow : (Real.log X) ^ 3 * (Real.log X) ^ A = (Real.log X) ^ (A + 3) := by
            rw [← Real.rpow_natCast (Real.log X) 3, ← Real.rpow_add hl]; congr 1; push_cast; ring
          have h5 : (X : ℝ) ^ (1 / 2 - δ) * ((Real.log X) ^ 3 * (Real.log X) ^ A) ≤
              (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 123) := by
            rw [hpow]
            have hl1 : 1 ≤ Real.log X := by
              have h3 : (Real.exp 1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
              exact (Real.log_exp 1).symm.le.trans
                (Real.log_le_log (Real.exp_pos 1) (h3.trans (by exact_mod_cast hx)))
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)) (by positivity)
          have h6 : (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 123) ≤ (X : ℝ) := by
            calc (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 123)
                ≤ (X : ℝ) ^ (1 / 2 - δ) * (root X (1 / 2 + δ) / 2) :=
                  mul_le_mul_of_nonneg_left hm (by positivity)
              _ ≤ (X : ℝ) ^ (1 / 2 - δ) * root X (1 / 2 + δ) :=
                  mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two)
                    (by positivity)
              _ = (X : ℝ) := by
                  unfold root
                  rw [← Real.rpow_add hXp, show 1 / 2 - δ + (1 / 2 + δ) = 1 by ring, Real.rpow_one]
          have hl1 : 1 ≤ (Real.log X) ^ (4 * A + 120) := by
            have hl_ge1 : 1 ≤ Real.log X := by
              have h3 : (Real.exp 1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
              exact (Real.log_exp 1).symm.le.trans
                (Real.log_le_log (Real.exp_pos 1) (h3.trans (by exact_mod_cast hx)))
            exact Real.one_le_rpow hl_ge1 (by linarith)
          calc (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ 3 * (Real.log X) ^ A
              = (X : ℝ) ^ (1 / 2 - δ) * ((Real.log X) ^ 3 * (Real.log X) ^ A) := by ring
            _ ≤ (X : ℝ) := h5.trans h6
            _ = (X : ℝ) * 1 := (mul_one _).symm
            _ ≤ (X : ℝ) * (Real.log X) ^ (4 * A + 120) :=
                mul_le_mul_of_nonneg_left hl1 hXp.le
      _ = scale X A := rfl
  filter_upwards [hS1W, hT_ge1, hY_hi, absorb A] with X hS1 hT2 hY_sc hxA he ρ hρ
  obtain ⟨h9, hl, hcost⟩ := hxA
  obtain ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  let T := presieveCut X δ
  let Y := yDelta X δ A
  let W := boundedSqPresieve T (ρ X)
  have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; linarith)
  have hW_nn : ∀ m, 0 ≤ W m := fun _ => sq_nonneg _
  have hρ_pr : ∀ p : ℕ, p.Prime → p ≤ T → |ρ X p| ≤ 1 := fun p hp hpT =>
    hρ_bd p (mem_Icc.mpr ⟨hp.pos, hpT⟩)
  have hW_pp : ∀ m, IsPrimePow m → W m ≤ 4 := fun m hm =>
    (PresievedFormula.bounded hT1 (ρ X) hρ1 hρ_sf hρ_pr m hm).2
  -- Compare S1Presieved[g_zero] vs S1Presieved[Λ]: differs only when Λ(X - n) ≠ 0,
  -- where d ∣ X - n (d ≤ Y) and X - n = p^k (either k = 1, X - n ≤ Y, or k ≥ 2, ≤ 2√X candidates)
  have hS1_diff : |S1Presieved X Y W -
      ∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
        DeletedPowers.gzero X n * W (X - n)| ≤ 5 * scale X A := by
    have hrew : S1Presieved X Y W -
        (∑ d ∈ Icc 2 Y, weight d * ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
          DeletedPowers.gzero X n * W (X - n)) =
        ∑ n ∈ Icc 1 (X - 2), (vonMangoldt n - DeletedPowers.gzero X n) * W (X - n) * WeightedPan.low (X - n) Y := by
      unfold S1Presieved WeightedPan.low
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero, ← sum_sub_distrib]
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨_, hn2⟩ := mem_Icc.mp hn
      refine sum_congr rfl fun d _ => ?_
      simp only [Nat.modEq_iff_dvd' (by omega : n ≤ X)]
      by_cases hd : d ∣ X - n
      · simp [hd]; ring
      · simp [hd]
    rw [hrew]
    -- On Λ(n) - g_zero(n) ≠ 0, X - n is a prime power p^k, so low(X - n, Y) has at most 1 squarefree divisor d = p ≤ Y
    let Cand := ((Icc 1 (X - 2)).filter (fun n => X - n ≤ Y)) ∪ PrimePowerBudget.candidates X
    have hCand_card : (Cand.card : ℝ) ≤ (Y : ℝ) + 2 * (Nat.sqrt X : ℝ) := by
      have hc1 : ((Icc 1 (X - 2)).filter (fun n => X - n ≤ Y)).card ≤ Y := by
        have hinj : Set.InjOn (fun n => X - n) ((Icc 1 (X - 2)).filter (fun n => X - n ≤ Y)) := by
          intro a ha' b hb' h; dsimp at h
          have := (mem_Icc.mp (mem_filter.mp ha').1).2
          have := (mem_Icc.mp (mem_filter.mp hb').1).2
          omega
        have himg : ((Icc 1 (X - 2)).filter (fun n => X - n ≤ Y)).image (fun n => X - n) ⊆ Icc 1 Y := by
          intro m hm
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
          obtain ⟨hI, hle⟩ := mem_filter.mp hn
          obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
          exact mem_Icc.mpr ⟨by omega, hle⟩
        rw [← card_image_of_injOn hinj]
        exact (card_le_card himg).trans (by simp [Nat.card_Icc])
      have hc2 : (PrimePowerBudget.candidates X).card ≤ 2 * Nat.sqrt X := PrimePowerBudget.count X
      have hcu := (card_union_le _ _).trans (Nat.add_le_add hc1 hc2)
      exact_mod_cast hcu
    have hsub_supp : (∑ n ∈ Icc 1 (X - 2),
        (vonMangoldt n - DeletedPowers.gzero X n) * W (X - n) * WeightedPan.low (X - n) Y) =
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => n ∈ Cand ∧ IsPrimePow (X - n)),
          (vonMangoldt n - DeletedPowers.gzero X n) * W (X - n) * WeightedPan.low (X - n) Y := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnot
      rw [mem_filter] at hnot
      by_cases hlam : vonMangoldt (X - n) = 0
      · unfold DeletedPowers.gzero; rw [if_pos hlam, sub_self, zero_mul, zero_mul]
      · have hpp : IsPrimePow (X - n) := vonMangoldt_ne_zero_iff.mp hlam
        have hnX : n ≤ X := (mem_Icc.mp hn).2.trans (Nat.sub_le X 2)
        rcases PrimePowerBudget.prime_or_candidate hnX hlam with hp | hcand
        · by_cases hleY : X - n ≤ Y
          · exact False.elim (hnot ⟨hn, mem_union_left _ (mem_filter.mpr ⟨hn, hleY⟩), hpp⟩)
          · have hlow0 : WeightedPan.low (X - n) Y = 0 := by
              unfold WeightedPan.low
              refine sum_eq_zero fun d hd => ?_
              obtain ⟨hd2, hdY⟩ := mem_Icc.mp hd
              rw [if_neg]
              intro hdvd
              rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
            rw [hlow0, mul_zero]
        · exact False.elim (hnot ⟨hn, mem_union_right _ hcand, hpp⟩)
    rw [hsub_supp]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (4 * (Real.log X) ^ 2) fun n hn => ?_).trans ?_
    · obtain ⟨hI, _, hpp⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
      have hdiff_le : |vonMangoldt n - DeletedPowers.gzero X n| ≤ Real.log X := by
        unfold DeletedPowers.gzero
        split_ifs
        · rw [sub_self, abs_zero]; linarith only [hl]
        · rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]
          exact vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
      have hlow_pp : |WeightedPan.low (X - n) Y| ≤ Real.log X := by
        obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff (X - n)).mp hpp
        unfold WeightedPan.low
        have hsub_p : (Icc 2 Y).filter (fun d => d ∣ X - n ∧ Squarefree d) ⊆ {p} := by
          intro d hd
          obtain ⟨_, hdvd, hdsf⟩ := mem_filter.mp hd
          rw [← hpk] at hdvd
          obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
          by_cases hj : j = 0
          · subst hj; have := (mem_Icc.mp (mem_filter.mp hd).1).1; norm_num at this
          · have hpp_j : IsPrimePow (p ^ j) := (isPrimePow_nat_iff _).mpr ⟨p, j, hp, Nat.pos_of_ne_zero hj, rfl⟩
            have hpr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hdsf, hpp_j⟩
            exact mem_singleton.mpr ((hpr.eq_one_or_self_of_dvd p (dvd_pow_self _ hj)).resolve_left hp.ne_one).symm
        have hsum_eq : (∑ d ∈ Icc 2 Y, if d ∣ X - n then weight d else 0) =
            ∑ d ∈ (Icc 2 Y).filter (fun d => d ∣ X - n ∧ Squarefree d), weight d := by
          rw [sum_filter]
          refine sum_congr rfl fun d _ => ?_
          by_cases hdvd : d ∣ X - n
          · by_cases hsf : Squarefree d
            · simp [hdvd, hsf]
            · simp [hdvd, hsf, weight, moebius_eq_zero_of_not_squarefree hsf]
          · simp [hdvd]
        rw [hsum_eq]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ (Real.log X) fun d hd => ?_).trans ?_
        · have hd2 := (mem_Icc.mp (mem_filter.mp hd).1).1
          exact BadModulus.weight_bound (by omega)
            ((Nat.le_of_dvd (by omega : 0 < X - n) (mem_filter.mp hd).2.1).trans (Nat.sub_le X n))
        · rw [nsmul_eq_mul]
          have hc1 : ((Icc 2 Y).filter (fun d => d ∣ X - n ∧ Squarefree d)).card ≤ 1 :=
            (card_le_card hsub_p).trans (by simp)
          have hcr : (((Icc 2 Y).filter (fun d => d ∣ X - n ∧ Squarefree d)).card : ℝ) ≤ 1 := by
            exact_mod_cast hc1
          exact mul_le_of_le_one_left (by linarith only [hl]) hcr
      rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn _)]
      calc |vonMangoldt n - DeletedPowers.gzero X n| * W (X - n) * |WeightedPan.low (X - n) Y|
          ≤ Real.log X * 4 * Real.log X :=
            mul_le_mul (mul_le_mul hdiff_le (hW_pp _ hpp) (hW_nn _) (by linarith only [hl]))
              hlow_pp (abs_nonneg _) (by linarith only [hl])
        _ = 4 * (Real.log X) ^ 2 := by ring
    · rw [nsmul_eq_mul]
      have hcard_le : (((Icc 1 (X - 2)).filter (fun n => n ∈ Cand ∧ IsPrimePow (X - n))).card : ℝ) ≤
          (Cand.card : ℝ) := by
        have hsub : (Icc 1 (X - 2)).filter (fun n => n ∈ Cand ∧ IsPrimePow (X - n)) ⊆ Cand :=
          fun n hn => (mem_filter.mp hn).2.1
        exact_mod_cast card_le_card hsub
      calc (((Icc 1 (X - 2)).filter (fun n => n ∈ Cand ∧ IsPrimePow (X - n))).card : ℝ) *
              (4 * (Real.log X) ^ 2)
          ≤ ((Y : ℝ) + 2 * (Nat.sqrt X : ℝ)) * (4 * (Real.log X) ^ 2) :=
            mul_le_mul_of_nonneg_right (hcard_le.trans hCand_card) (by positivity)
        _ ≤ 4 * ((Y : ℝ) * (Real.log X) ^ 3) + minorCost X := by
            unfold minorCost
            have hL23 : (Real.log X) ^ 2 ≤ (Real.log X) ^ 3 := by
              calc (Real.log X) ^ 2 = (Real.log X) ^ 2 * 1 := (mul_one _).symm
                _ ≤ (Real.log X) ^ 2 * Real.log X := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
                _ = (Real.log X) ^ 3 := by ring
            have hY_L : (Y : ℝ) * (4 * (Real.log X) ^ 2) ≤ 4 * ((Y : ℝ) * (Real.log X) ^ 3) := by
              have := mul_le_mul_of_nonneg_left hL23 (Nat.cast_nonneg (α := ℝ) Y)
              linarith only [this]
            have hS_L : (2 * (Nat.sqrt X : ℝ)) * (4 * (Real.log X) ^ 2) ≤
                16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 := by
              have hnn : 0 ≤ (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 :=
                mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
              linarith only [hnn]
            linarith only [hY_L, hS_L]
        _ ≤ 5 * scale X A := by
            have h1 : 4 * ((Y : ℝ) * (Real.log X) ^ 3) ≤ 4 * scale X A :=
              mul_le_mul_of_nonneg_left hY_sc (by norm_num)
            linarith only [h1, hcost]
  -- Compare e ≥ 2 moving layers of Λ vs g_zero: vanishes on primes, ≤ 8√X(log X)^2 on prime powers
  have hS2_diff : |(∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * cell (X - n) e Y) -
      (∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2), DeletedPowers.gzero X n * W (X - n) * cell (X - n) e Y)| ≤
      scale X A := by
    have hrew : (∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * cell (X - n) e Y) -
        (∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2), DeletedPowers.gzero X n * W (X - n) * cell (X - n) e Y) =
        ∑ n ∈ Icc 1 (X - 2), (vonMangoldt n - DeletedPowers.gzero X n) * W (X - n) *
          ∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y := by
      rw [sum_comm, sum_comm (s := Icc 2 (dual X Y)), ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [← mul_sum, ← mul_sum, ← sub_mul, ← sub_mul]
    rw [hrew]
    let Cand2 := PrimePowerBudget.candidates X
    have hCand2_card : (Cand2.card : ℝ) ≤ 2 * (Nat.sqrt X : ℝ) := by
      exact_mod_cast PrimePowerBudget.count X
    have hsub2 : (∑ n ∈ Icc 1 (X - 2), (vonMangoldt n - DeletedPowers.gzero X n) * W (X - n) *
        ∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y) =
        ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => n ∈ Cand2 ∧ IsPrimePow (X - n)),
          (vonMangoldt n - DeletedPowers.gzero X n) * W (X - n) *
            ∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnot
      rw [mem_filter] at hnot
      by_cases hlam : vonMangoldt (X - n) = 0
      · unfold DeletedPowers.gzero; rw [if_pos hlam, sub_self, zero_mul, zero_mul]
      · have hpp : IsPrimePow (X - n) := vonMangoldt_ne_zero_iff.mp hlam
        have hnX : n ≤ X := (mem_Icc.mp hn).2.trans (Nat.sub_le X 2)
        rcases PrimePowerBudget.prime_or_candidate hnX hlam with hp | hcand
        · have hcell0 : ∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y = 0 :=
            sum_eq_zero fun e he' => Paper7Cut.higher_layers_vanish (X - n) e Y hp (mem_Icc.mp he').1
          rw [hcell0, mul_zero]
        · exact False.elim (hnot ⟨hn, hcand, hpp⟩)
    rw [hsub2]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (4 * (Real.log X) ^ 2) fun n hn => ?_).trans ?_
    · obtain ⟨hI, _, hpp⟩ := mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
      have hdiff_le : |vonMangoldt n - DeletedPowers.gzero X n| ≤ Real.log X := by
        unfold DeletedPowers.gzero
        split_ifs
        · rw [sub_self, abs_zero]; linarith only [hl]
        · rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]
          exact vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
      have hcell_pp : |∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y| ≤ Real.log X := by
        obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff (X - n)).mp hpp
        have hm_pos : 0 < X - n := by omega
        have hsub_e : (Icc 2 (dual X Y)).filter
            (fun e => e ∣ X - n ∧ Squarefree ((X - n) / e) ∧ 2 ≤ (X - n) / e) ⊆ {p ^ (k - 1)} := by
          intro e he_mem
          obtain ⟨_, hdvd, hsf_q, hge2_q⟩ := mem_filter.mp he_mem
          have hdvd_q : (X - n) / e ∣ p ^ k := by
            rw [hpk]; exact Nat.div_dvd_of_dvd hdvd
          obtain ⟨j, _, hqj⟩ := (Nat.dvd_prime_pow hp).mp hdvd_q
          have hj1 : j = 1 := by
            by_cases hj0 : j = 0
            · subst hj0; simp at hqj; omega
            · have hpp_j : IsPrimePow (p ^ j) :=
                (isPrimePow_nat_iff _).mpr ⟨p, j, hp, Nat.pos_of_ne_zero hj0, rfl⟩
              have hpr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hqj ▸ hsf_q, hpp_j⟩
              have heq_p := (hpr.eq_one_or_self_of_dvd p (dvd_pow_self _ hj0)).resolve_left hp.ne_one
              have : p ^ j = p ^ 1 := by simpa using heq_p.symm
              exact Nat.pow_right_injective hp.two_le this
          subst hj1; rw [pow_one] at hqj
          have hmul_e : e * p = p ^ k := by
            calc e * p = e * ((X - n) / e) := by rw [hqj]
              _ = X - n := Nat.mul_div_cancel' hdvd
              _ = p ^ k := hpk.symm
          have hpk_split : p ^ (k - 1) * p = p ^ k := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          exact mem_singleton.mpr (Nat.eq_of_mul_eq_mul_right hp.pos (hmul_e.trans hpk_split.symm))
        have hsum_eq : (∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y) =
            ∑ e ∈ (Icc 2 (dual X Y)).filter
              (fun e => e ∣ X - n ∧ Squarefree ((X - n) / e) ∧ 2 ≤ (X - n) / e), cell (X - n) e Y := by
          symm
          apply sum_subset (filter_subset _ _)
          intro e heI hnot
          rw [mem_filter] at hnot
          unfold cell
          by_cases hdvd : e ∣ X - n
          · rw [if_pos hdvd]
            by_cases hY_lt : Y < (X - n) / e
            · rw [if_pos hY_lt]
              by_cases hsf_q : Squarefree ((X - n) / e)
              · by_cases hge2 : 2 ≤ (X - n) / e
                · exact False.elim (hnot ⟨heI, hdvd, hsf_q, hge2⟩)
                · have hq01 : (X - n) / e = 0 ∨ (X - n) / e = 1 := by omega
                  rcases hq01 with h0 | h1'
                  · omega
                  · rw [h1', weight_one]
              · unfold weight; simp [moebius_eq_zero_of_not_squarefree hsf_q]
            · rw [if_neg hY_lt]
          · rw [if_neg hdvd]
        rw [hsum_eq]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ (Real.log X) fun e he_mem => ?_).trans ?_
        · obtain ⟨_, _, _, hge2⟩ := mem_filter.mp he_mem
          unfold cell
          split_ifs
          · exact BadModulus.weight_bound (by omega)
              ((Nat.div_le_self _ _).trans (Nat.sub_le X n))
          · rw [abs_zero]; linarith only [hl]
        · rw [nsmul_eq_mul]
          have hc1 : ((Icc 2 (dual X Y)).filter
              (fun e => e ∣ X - n ∧ Squarefree ((X - n) / e) ∧ 2 ≤ (X - n) / e)).card ≤ 1 :=
            (card_le_card hsub_e).trans (by simp)
          have hcr : (((Icc 2 (dual X Y)).filter
              (fun e => e ∣ X - n ∧ Squarefree ((X - n) / e) ∧ 2 ≤ (X - n) / e)).card : ℝ) ≤ 1 := by
            exact_mod_cast hc1
          exact mul_le_of_le_one_left (by linarith only [hl]) hcr
      rw [abs_mul, abs_mul, abs_of_nonneg (hW_nn _)]
      calc |vonMangoldt n - DeletedPowers.gzero X n| * W (X - n) *
              |∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y|
          ≤ Real.log X * 4 * Real.log X :=
            mul_le_mul (mul_le_mul hdiff_le (hW_pp _ hpp) (hW_nn _) (by linarith only [hl]))
              hcell_pp (abs_nonneg _) (by linarith only [hl])
        _ = 4 * (Real.log X) ^ 2 := by ring
    · rw [nsmul_eq_mul]
      have hcard_le : (((Icc 1 (X - 2)).filter (fun n => n ∈ Cand2 ∧ IsPrimePow (X - n))).card : ℝ) ≤
          2 * (Nat.sqrt X : ℝ) := by
        have hsub : (Icc 1 (X - 2)).filter (fun n => n ∈ Cand2 ∧ IsPrimePow (X - n)) ⊆ Cand2 :=
          fun n hn => (mem_filter.mp hn).2.1
        exact (show _ ≤ (Cand2.card : ℝ) by exact_mod_cast card_le_card hsub).trans hCand2_card
      calc (((Icc 1 (X - 2)).filter (fun n => n ∈ Cand2 ∧ IsPrimePow (X - n))).card : ℝ) *
              (4 * (Real.log X) ^ 2)
          ≤ (2 * (Nat.sqrt X : ℝ)) * (4 * (Real.log X) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ ≤ minorCost X := by
            unfold minorCost
            have hnn : 0 ≤ (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 :=
              mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
            linarith only [hnn]
        _ ≤ scale X A := hcost
  -- Combine presieved_gzero_identity + cell_one_split + even_omega_gzero_exact
  have hg_id := presieved_gzero_identity X Y W
  have hD1 : 1 ≤ dual X Y := by
    unfold dual
    have hY_lt : Y + 1 ≤ X - 2 := by
      have hY_sqrt : Y ≤ Nat.sqrt X := by
        rw [Nat.le_sqrt]
        have h1 : (Y : ℝ) ≤ Real.sqrt X := by
          refine (Nat.floor_le (by positivity)).trans ?_
          refine (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith))).trans ?_
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
        have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
        exact_mod_cast hsq
      have hsq_lt : Nat.sqrt X + 1 ≤ X - 2 := by
        have hsq2 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
        by_cases hs3 : 3 ≤ Nat.sqrt X
        · have h3s : 3 * Nat.sqrt X ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul_right _ hs3
          omega
        · omega
      omega
    exact Nat.div_pos hY_lt (by omega)
  have hmov_split : movingSum X Y (fun n => DeletedPowers.gzero X n * W (X - n)) =
      (I1PresievedPlus X Y (DeletedPowers.gzero X) W -
        I1PresievedMinus X Y (DeletedPowers.gzero X) W) +
      ∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2),
        DeletedPowers.gzero X n * W (X - n) * cell (X - n) e Y := by
    unfold movingSum
    have hI : Icc 1 (dual X Y) = insert 1 (Icc 2 (dual X Y)) := by
      ext e; simp only [mem_Icc, mem_insert]; omega
    rw [hI, sum_insert (by simp),
      (cell_one_split X Y (DeletedPowers.gzero X) W (fun n => by
        unfold DeletedPowers.gzero; split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]) hW_nn).1]
  have hplus_nn : 0 ≤ I1PresievedPlus X Y (DeletedPowers.gzero X) W :=
    (cell_one_split X Y (DeletedPowers.gzero X) W (fun n => by
      unfold DeletedPowers.gzero; split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]) hW_nn).2
  rw [hmov_split, ← even_omega_gzero_exact] at hg_id
  have hS1_main := hS1 he ρ ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  linarith [abs_le.mp hS1_main, abs_le.mp hS1_diff, abs_le.mp hS2_diff, hg_id, hplus_nn, hs_nn]

/- ### 6. Theorem 1.4(iv): Composite-Only Goldbach Kernel `K_{U, V, Y}` and Asymmetric Healing -/

/-- The composite-only Goldbach kernel `K_{U, V}(m)` (`Paper 7`, Theorem 1.4(iv), `eq:composite-only-RX`). -/
def K_UVY (U V Y m : ℕ) : ℝ :=
  -muTypeII U V m * Real.log (m : ℝ) + ∑ e ∈ Icc 2 m, Paper7Cut.cell m e Y

theorem K_UVY_zero (U V Y : ℕ) : K_UVY U V Y 0 = 0 := by
  simp [K_UVY]

theorem K_UVY_one (U V Y : ℕ) : K_UVY U V Y 1 = 0 := by
  simp [K_UVY]

/-- Paper 7, Theorem 1.4(iv)(a): `K_{U, V}(p) = 0` for every prime `p`. -/
theorem K_UVY_prime {U V Y p : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hp : p.Prime) :
    K_UVY U V Y p = 0 := by
  unfold K_UVY
  have hcell : (∑ e ∈ Icc 2 p, Paper7Cut.cell p e Y) = 0 :=
    sum_eq_zero fun e he => Paper7Cut.higher_layers_vanish p e Y hp (mem_Icc.mp he).1
  have hmuII : muTypeII U V p = 0 := by
    unfold muTypeII
    change (∑ z ∈ p.divisorsAntidiagonal,
      VaughanIdentity.high U (μ : AF) z.1 * longMu V z.2) = 0
    refine sum_eq_zero fun z hz => ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rcases hp.eq_one_or_self_of_dvd z.1 ⟨z.2, hmul.symm⟩ with h1 | hp1
    · rw [h1, VaughanIdentity.high_apply, if_neg (by omega), zero_mul]
    · have hz2 : z.2 = 1 := Nat.eq_of_mul_eq_mul_left hp.pos
        (calc p * z.2 = z.1 * z.2 := by rw [hp1]
          _ = p * 1 := by rw [hmul, mul_one])
      rw [hz2, longMu, coe_mul_zeta_apply]
      simp [VaughanIdentity.high_apply, show ¬ V < 1 by omega]
  rw [hcell, hmuII, neg_zero, zero_mul, add_zero]

/-- Paper 7, Theorem 1.4(iv)(c): Exact closed-form evaluation of `K_{U, V}(q₁ q₂)`
    on distinct primes `q₁ < q₂`. -/
theorem K_UVY_semiprime {U V Y q₁ q₂ : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂) :
    K_UVY U V Y (q₁ * q₂) =
      -((if U < q₁ ∧ V < q₂ then (1 : ℝ) else 0) + (if U < q₂ ∧ V < q₁ then (1 : ℝ) else 0)) *
        Real.log ((q₁ * q₂ : ℕ) : ℝ) +
      (if Y < q₁ then Real.log (q₁ : ℝ) else 0) +
      (if Y < q₂ then Real.log (q₂ : ℝ) else 0) := by
  have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hlt.ne
  have hne1 : q₁ ≠ 1 := hq₁.ne_one
  have hne2 : q₂ ≠ 1 := hq₂.ne_one
  have hdiv_prod : (q₁ * q₂).divisors = ({1, q₁, q₂, q₁ * q₂} : Finset ℕ) := by
    have hprod_ne : q₁ * q₂ ≠ 0 := (Nat.mul_pos hq₁.pos hq₂.pos).ne'
    ext d
    simp only [Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hq₁_dvd : q₁ ∣ d
      · obtain ⟨k, rfl⟩ := hq₁_dvd
        have hk_dvd : k ∣ q₂ := (Nat.mul_dvd_mul_iff_left hq₁.pos).mp hdvd
        rcases hq₂.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
        · exact Or.inr (Or.inl (mul_one q₁))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · have hcop_dq : Nat.Coprime d q₁ :=
          (hq₁.coprime_iff_not_dvd.mpr hq₁_dvd).symm
        have hd_dvd2 : d ∣ q₂ := hcop_dq.dvd_of_dvd_mul_left hdvd
        rcases hq₂.eq_one_or_self_of_dvd d hd_dvd2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (hd | hd | hd | hd) <;> subst hd
      · exact ⟨one_dvd _, hprod_ne⟩
      · exact ⟨dvd_mul_right _ _, hprod_ne⟩
      · exact ⟨dvd_mul_left _ _, hprod_ne⟩
      · exact ⟨dvd_refl _, hprod_ne⟩
  have h_distinct : (1 : ℕ) ∉ ({q₁, q₂, q₁ * q₂} : Finset ℕ) ∧
      q₁ ∉ ({q₂, q₁ * q₂} : Finset ℕ) ∧ q₂ ∉ ({q₁ * q₂} : Finset ℕ) := by
    have hq1_lt : q₁ < q₁ * q₂ := lt_mul_of_one_lt_right hq₁.pos hq₂.one_lt
    have hq2_lt : q₂ < q₁ * q₂ := lt_mul_of_one_lt_left hq₂.pos hq₁.one_lt
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
  have hmuII : muTypeII U V (q₁ * q₂) =
      (if U < q₁ ∧ V < q₂ then (1 : ℝ) else 0) + (if U < q₂ ∧ V < q₁ then (1 : ℝ) else 0) := by
    unfold muTypeII
    change (∑ z ∈ (q₁ * q₂).divisorsAntidiagonal,
      VaughanIdentity.high U (μ : AF) z.1 * longMu V z.2) = _
    rw [Nat.sum_divisorsAntidiagonal' (fun u w => VaughanIdentity.high U (μ : AF) u * longMu V w),
      hdiv_prod, sum_insert h_distinct.1, sum_insert h_distinct.2.1,
      sum_insert h_distinct.2.2, sum_singleton]
    have h_u1 : VaughanIdentity.high U (μ : AF) 1 = 0 := by
      rw [VaughanIdentity.high_apply, if_neg (by omega)]
    have h_w1 : longMu V 1 = 0 := by
      rw [longMu, coe_mul_zeta_apply]
      simp [VaughanIdentity.high_apply, show ¬ V < 1 by omega]
    have h_wq : ∀ q : ℕ, q.Prime → longMu V q = if V < q then -1 else 0 := by
      intro q hq
      rw [longMu, coe_mul_zeta_apply, hq.divisors, sum_insert (by simp [hq.ne_one.symm]),
        sum_singleton, VaughanIdentity.high_apply, if_neg (by omega), zero_add,
        VaughanIdentity.high_apply, intCoe_apply, moebius_apply_prime hq]
      push_cast; rfl
    rw [Nat.div_self (Nat.mul_pos hq₁.pos hq₂.pos), h_u1, zero_mul, h_w1, mul_zero,
      Nat.mul_div_cancel_left q₂ hq₁.pos, mul_comm q₁ q₂, Nat.mul_div_cancel_left q₁ hq₂.pos,
      h_wq q₂ hq₂, h_wq q₁ hq₁, VaughanIdentity.high_apply, VaughanIdentity.high_apply,
      intCoe_apply, intCoe_apply, moebius_apply_prime hq₁, moebius_apply_prime hq₂]
    push_cast
    by_cases hu1 : U < q₁ <;> by_cases hv2 : V < q₂ <;>
      by_cases hu2 : U < q₂ <;> by_cases hv1 : V < q₁ <;> simp [hu1, hv2, hu2, hv1]
  have hcells : (∑ e ∈ Icc 2 (q₁ * q₂), Paper7Cut.cell (q₁ * q₂) e Y) =
      (if Y < q₁ then Real.log (q₁ : ℝ) else 0) + (if Y < q₂ then Real.log (q₂ : ℝ) else 0) := by
    have hfilt : (∑ e ∈ Icc 2 (q₁ * q₂), Paper7Cut.cell (q₁ * q₂) e Y) =
        ∑ e ∈ ({q₁, q₂, q₁ * q₂} : Finset ℕ), Paper7Cut.cell (q₁ * q₂) e Y := by
      have heq_set : (Icc 2 (q₁ * q₂)).filter (fun e => e ∣ q₁ * q₂) =
          ({q₁, q₂, q₁ * q₂} : Finset ℕ) := by
        ext e
        have hpos : q₁ * q₂ ≠ 0 := (Nat.mul_pos hq₁.pos hq₂.pos).ne'
        have hmem_div : e ∣ q₁ * q₂ ↔ e ∈ ({1, q₁, q₂, q₁ * q₂} : Finset ℕ) := by
          rw [← hdiv_prod, Nat.mem_divisors]; exact ⟨fun h => ⟨h, hpos⟩, fun h => h.1⟩
        simp only [mem_filter, mem_Icc, hmem_div, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨he2, _⟩, (rfl | rfl | rfl | rfl)⟩
          · omega
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨hq₁.two_le, le_mul_of_one_le_right hq₁.pos.le hq₂.pos⟩, Or.inr (Or.inl rfl)⟩
          · exact ⟨⟨hq₂.two_le, le_mul_of_one_le_left hq₂.pos.le hq₁.pos⟩, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨⟨by nlinarith [hq₁.two_le, hq₂.two_le], le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [← heq_set, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases hd : e ∣ q₁ * q₂
      · rw [if_pos hd]
      · rw [if_neg hd]; simp [Paper7Cut.cell, hd]
    rw [hfilt, sum_insert h_distinct.2.1, sum_insert h_distinct.2.2, sum_singleton]
    unfold Paper7Cut.cell
    rw [if_pos (dvd_mul_right q₁ q₂), if_pos (dvd_mul_left q₂ q₁), if_pos (dvd_refl _),
      Nat.mul_div_cancel_left q₂ hq₁.pos, mul_comm q₁ q₂, Nat.mul_div_cancel_left q₁ hq₂.pos,
      Nat.div_self (Nat.mul_pos hq₂.pos hq₁.pos), weight_one, ite_self, add_zero]
    unfold weight
    rw [moebius_apply_prime hq₁, moebius_apply_prime hq₂]
    push_cast
    by_cases hy1 : Y < q₁ <;> by_cases hy2 : Y < q₂
    · simp [hy1, hy2]; ring
    · simp [hy1, hy2]
    · simp [hy1, hy2]
    · simp [hy1, hy2]
  unfold K_UVY
  rw [hmuII, hcells]
  ring

def T_I_presieved (X U V : ℕ) (W : ℕ → ℝ) : ℝ :=
  -∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ)

theorem lcm_mul_divisors_squarefree {r r₁ r₂ : ℕ} (hsf : Squarefree r)
    (hr₁ : r₁ ∣ r) (hr₂ : r₂ ∣ r) :
    Nat.lcm (r₁ * r₂) r = r * Nat.gcd r₁ r₂ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hr₁_pos : 0 < r₁ := Nat.pos_of_dvd_of_pos hr₁ hr_pos
  have hr₂_pos : 0 < r₂ := Nat.pos_of_dvd_of_pos hr₂ hr_pos
  let L := Nat.lcm r₁ r₂
  let G := Nat.gcd r₁ r₂
  have hL_pos : 0 < L := Nat.lcm_pos hr₁_pos hr₂_pos
  have hL_dvd : L ∣ r := Nat.lcm_dvd hr₁ hr₂
  obtain ⟨k, hk⟩ := hL_dvd
  have hsf_Lk : Squarefree (L * k) := hk ▸ hsf
  have hcop_Lk : Nat.Coprime L k := Nat.coprime_of_squarefree_mul hsf_Lk
  have hG_dvd_L : G ∣ L := dvd_trans (Nat.gcd_dvd_left r₁ r₂) (Nat.dvd_lcm_left r₁ r₂)
  have hcop_Gk : Nat.Coprime G k := hcop_Lk.of_dvd_left hG_dvd_L
  have hGL : G * L = r₁ * r₂ := Nat.gcd_mul_lcm r₁ r₂
  have hgcd_eq : Nat.gcd (r₁ * r₂) r = L := by
    rw [← hGL, hk, mul_comm G L, Nat.gcd_mul_left, hcop_Gk.gcd_eq_one, mul_one]
  apply Nat.eq_of_mul_eq_mul_left hL_pos
  have hm := Nat.gcd_mul_lcm (r₁ * r₂) r
  rw [hgcd_eq] at hm
  rw [hm, ← hGL]
  ring

theorem lcm_quad_squarefree {r r₁ r₂ a' b' : ℕ} (hsf : Squarefree r)
    (hr₁ : r₁ ∈ r.divisors) (hr₂ : r₂ ∈ r.divisors)
    (ha' : a'.Coprime r) (hb' : b'.Coprime r) :
    Nat.lcm ((a' * r₁) * (b' * r₂)) r = r * Nat.gcd r₁ r₂ * (a' * b') := by
  have hd₁ : r₁ ∣ r := (Nat.mem_divisors.mp hr₁).1
  have hd₂ : r₂ ∣ r := (Nat.mem_divisors.mp hr₂).1
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr₁).2
  have hr₁_pos : 0 < r₁ := Nat.pos_of_mem_divisors hr₁
  have hr₂_pos : 0 < r₂ := Nat.pos_of_mem_divisors hr₂
  have hL_pos : 0 < Nat.lcm r₁ r₂ := Nat.lcm_pos hr₁_pos hr₂_pos
  have hab_cop : (a' * b').Coprime r := Nat.coprime_mul_iff_left.mpr ⟨ha', hb'⟩
  have hrew : (a' * r₁) * (b' * r₂) = (a' * b') * (r₁ * r₂) := by ring
  rw [hrew]
  have hgcd1 : Nat.gcd ((a' * b') * (r₁ * r₂)) r = Nat.gcd (r₁ * r₂) r :=
    hab_cop.gcd_mul_left_cancel (r₁ * r₂)
  have hgcd2 : Nat.gcd (r₁ * r₂) r = Nat.lcm r₁ r₂ := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hr_pos (Nat.gcd_pos_of_pos_left r₂ hr₁_pos))
    have hm := Nat.gcd_mul_lcm (r₁ * r₂) r
    rw [lcm_mul_divisors_squarefree hsf hd₁ hd₂] at hm
    rw [hm, ← Nat.gcd_mul_lcm r₁ r₂]; ring
  apply Nat.eq_of_mul_eq_mul_left hL_pos
  have hm := Nat.gcd_mul_lcm ((a' * b') * (r₁ * r₂)) r
  rw [hgcd1, hgcd2] at hm
  rw [hm, ← Nat.gcd_mul_lcm r₁ r₂]; ring

theorem localFactor_quad_squarefree {X r r₁ r₂ a' b' : ℕ}
    (hr₁ : r₁ ∈ r.divisors) (_hr₂ : r₂ ∈ r.divisors)
    (ha' : a'.Coprime r) (hb' : b'.Coprime r) :
    localFactor X (r * Nat.gcd r₁ r₂ * (a' * b')) =
      localFactor X r * (Nat.gcd r₁ r₂ : ℝ)⁻¹ * localFactor (r * X) (a' * b') := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr₁).2
  have hr₁_pos : 0 < r₁ := Nat.pos_of_mem_divisors hr₁
  let g := Nat.gcd r₁ r₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r₂ hr₁_pos
  have hg_dvd : g ∣ r := dvd_trans (Nat.gcd_dvd_left r₁ r₂) (Nat.mem_divisors.mp hr₁).1
  have hab_cop_r : (a' * b').Coprime r := Nat.coprime_mul_iff_left.mpr ⟨ha', hb'⟩
  have hab_cop_rg : (a' * b').Coprime (r * g) :=
    Nat.Coprime.mul_right hab_cop_r (hab_cop_r.of_dvd_right hg_dvd)
  have htot_rg : ((r * g).totient : ℝ) = (r.totient : ℝ) * (g : ℝ) := by
    have hrel := Paper7VaughanMu.totient_mul_gcd_eq hr_pos hg_pos
    have hgcd_rg : Nat.gcd r g = g := Nat.gcd_eq_right hg_dvd
    rw [hgcd_rg] at hrel
    have hgt_pos : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg_pos
    exact mul_right_cancel₀ hgt_pos.ne' (by linarith)
  unfold localFactor
  by_cases hc : Nat.Coprime (r * g * (a' * b')) X
  · obtain ⟨hc_rg, hc_ab⟩ := Nat.coprime_mul_iff_left.mp hc
    have hc_r : Nat.Coprime r X := (Nat.coprime_mul_iff_left.mp hc_rg).1
    have hc_ab_rX : Nat.Coprime (a' * b') (r * X) :=
      Nat.coprime_mul_iff_right.mpr ⟨hab_cop_r, hc_ab⟩
    rw [if_pos hc, if_pos hc_r, if_pos hc_ab_rX,
      Nat.totient_mul hab_cop_rg.symm, Nat.cast_mul, htot_rg]
    field_simp
  · rw [if_neg hc]
    by_cases hc_r : Nat.Coprime r X
    · have hc_g : Nat.Coprime g X := hc_r.of_dvd_left hg_dvd
      have hnc_ab : ¬ Nat.Coprime (a' * b') (r * X) := by
        intro h
        exact hc (Nat.coprime_mul_iff_left.mpr
          ⟨Nat.coprime_mul_iff_left.mpr ⟨hc_r, hc_g⟩, (Nat.coprime_mul_iff_right.mp h).2⟩)
      rw [if_neg hnc_ab, mul_zero]
    · rw [if_neg hc_r, zero_mul, zero_mul]

theorem inv_sq_tail_le {G X : ℕ} (hG : 1 ≤ G) :
    (∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹) ≤ (G : ℝ)⁻¹ := by
  by_cases hGX : X ≤ G
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  have hlt : G < X := not_le.mp hGX
  have hstep : ∀ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹ ≤ ((g - 1 : ℕ) : ℝ)⁻¹ - (g : ℝ)⁻¹ := by
    intro g hg
    obtain ⟨hgG, _⟩ := mem_Ioc.mp hg
    have hg2 : 2 ≤ g := by omega
    have hg1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < g - 1 by omega)
    have hg_pos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one] at hg1_pos ⊢
    rw [inv_sub_inv hg1_pos.ne' hg_pos.ne', show (g : ℝ) - ((g : ℝ) - 1) = 1 by ring, one_div]
    refine inv_anti₀ (mul_pos hg1_pos hg_pos) ?_
    nlinarith
  refine (sum_le_sum hstep).trans ?_
  have htel : ∀ M : ℕ, G ≤ M →
      (∑ g ∈ Ioc G M, (((g - 1 : ℕ) : ℝ)⁻¹ - (g : ℝ)⁻¹)) = (G : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
    intro M hGM
    induction M, hGM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ioc_succ_top hm, ih, show m + 1 - 1 = m by omega]
      ring
  rw [htel X hlt.le]
  have : (0 : ℝ) ≤ (X : ℝ)⁻¹ := by positivity
  linarith

theorem quad_lcm_sum_le {T U V : ℕ} (g : ℕ → ℝ)
    (hg : ∀ q ∈ Icc 1 (U * V * (T * T)), 0 ≤ g q) :
    (∑ r ∈ Icc 1 (T * T), ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
      ∑ d ∈ Icc 1 (U * V), (tau d) * g (Nat.lcm d r)) ≤
      ∑ q ∈ Icc 1 (U * V * (T * T)), (tau q) ^ 4 * g q := by
  let Q := U * V * (T * T)
  have hstep1 : (∑ r ∈ Icc 1 (T * T),
      ∑ _p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
        ∑ d ∈ Icc 1 (U * V), (tau d) * g (Nat.lcm d r)) ≤
      ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ d ∈ Icc 1 (U * V),
        (tau d) * g (Nat.lcm d (Nat.lcm p.1 p.2)) := by
    calc (∑ r ∈ Icc 1 (T * T),
            ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
              ∑ d ∈ Icc 1 (U * V), (tau d) * g (Nat.lcm d r))
        = ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ r ∈ Icc 1 (T * T),
            if Nat.lcm p.1 p.2 = r then
              ∑ d ∈ Icc 1 (U * V), (tau d) * g (Nat.lcm d (Nat.lcm p.1 p.2))
            else 0 := by
          conv_lhs =>
            arg 2; ext r
            rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
          by_cases h : Nat.lcm p.1 p.2 = r
          · rw [if_pos h, if_pos h, h]
          · rw [if_neg h, if_neg h]
      _ ≤ ∑ p ∈ Icc 1 T ×ˢ Icc 1 T, ∑ d ∈ Icc 1 (U * V),
            (tau d) * g (Nat.lcm d (Nat.lcm p.1 p.2)) := by
          refine sum_le_sum fun p hp => ?_
          rw [sum_ite_eq]
          split
          · exact le_rfl
          · refine sum_nonneg fun d hd => mul_nonneg (tau_nonneg d) (hg _ ?_)
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            have hu1 := mem_Icc.mp h1
            have hu2 := mem_Icc.mp h2
            have hdI := mem_Icc.mp hd
            exact mem_Icc.mpr ⟨Nat.lcm_pos hdI.1 (Nat.lcm_pos hu1.1 hu2.1),
              (Nat.div_le_self _ _).trans
                (Nat.mul_le_mul hdI.2 ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hu1.2 hu2.2)))⟩
  refine hstep1.trans ?_
  rw [← sum_product']
  calc (∑ z ∈ (Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 1 (U * V),
          tau z.2 * g (Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2)))
      = ∑ z ∈ (Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 1 (U * V),
          ∑ q ∈ Icc 1 Q, if Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q then tau z.2 * g q else 0 := by
        refine sum_congr rfl fun z hz => ?_
        obtain ⟨hp, hd⟩ := mem_product.mp hz
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hu1 := mem_Icc.mp h1
        have hu2 := mem_Icc.mp h2
        have hdI := mem_Icc.mp hd
        have hmem : Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) ∈ Icc 1 Q :=
          mem_Icc.mpr ⟨Nat.lcm_pos hdI.1 (Nat.lcm_pos hu1.1 hu2.1),
            (Nat.div_le_self _ _).trans
              (Nat.mul_le_mul hdI.2 ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hu1.2 hu2.2)))⟩
        rw [sum_ite_eq, if_pos hmem]
    _ = ∑ q ∈ Icc 1 Q, ∑ z ∈ ((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 1 (U * V)).filter
          (fun z => Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q), tau z.2 * g q := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => (sum_filter _ _).symm
    _ ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 4 * g q := by
        refine sum_le_sum fun q hq => ?_
        have hq0 : 0 < q := (mem_Icc.mp hq).1
        let Fq := ((Icc 1 T ×ˢ Icc 1 T) ×ˢ Icc 1 (U * V)).filter
          (fun z => Nat.lcm z.2 (Nat.lcm z.1.1 z.1.2) = q)
        refine (sum_le_card_nsmul Fq _ (tau q * g q) fun z hz => ?_).trans ?_
        · obtain ⟨_, hl⟩ := mem_filter.mp hz
          have htau_le : tau z.2 ≤ tau q := by
            unfold tau
            have hsub_d : z.2.divisors ⊆ q.divisors := by
              intro a ha
              rw [Nat.mem_divisors] at ha ⊢
              exact ⟨dvd_trans ha.1 (hl ▸ Nat.dvd_lcm_left _ _), hq0.ne'⟩
            exact_mod_cast card_le_card hsub_d
          exact mul_le_mul_of_nonneg_right htau_le (hg q hq)
        · rw [nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hg q hq)
          have hsub : Fq ⊆ (q.divisors ×ˢ q.divisors) ×ˢ q.divisors := by
            intro z hz
            obtain ⟨_, hl⟩ := mem_filter.mp hz
            rw [← hl] at hq0 ⊢
            exact mem_product.mpr ⟨mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), hq0.ne'⟩,
               Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _), hq0.ne'⟩⟩,
               Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _, hq0.ne'⟩⟩
          have hc : Fq.card ≤ q.divisors.card ^ 3 :=
            (card_le_card hsub).trans_eq (by simp [card_product, pow_three, mul_assoc])
          have hcr : (Fq.card : ℝ) ≤ (tau q) ^ 3 := by rw [tau]; exact_mod_cast hc
          calc (Fq.card : ℝ) * tau q ≤ (tau q) ^ 3 * tau q :=
                mul_le_mul_of_nonneg_right hcr (tau_nonneg q)
            _ = (tau q) ^ 4 := by ring

theorem T_I_presieved_fubini {X U V T : ℕ} (ρ : ℕ → ℝ) :
    T_I_presieved X U V (boundedSqPresieve T ρ) =
      ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ d ∈ Icc 1 (U * V), gammaUV U V d * weightedProg X (Nat.lcm d r) := by
  unfold T_I_presieved muTypeI weightedProg
  simp only [mul_neg, neg_mul, sum_neg_distrib, neg_neg]
  calc (∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * boundedSqPresieve T ρ (X - n) *
            (∑ d ∈ (X - n).divisors.filter (fun d => d ≤ U * V), gammaUV U V d) *
              Real.log ((X - n : ℕ) : ℝ))
      = ∑ n ∈ Icc 1 (X - 2), ∑ r ∈ Icc 1 (T * T), ∑ d ∈ Icc 1 (U * V),
          if d ∣ X - n ∧ r ∣ X - n then
            selbergLambda T ρ r * (gammaUV U V d * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ)))
          else 0 := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨_, hn2⟩ := mem_Icc.mp hn
        have hm : 0 < X - n := by omega
        rw [presieve_divisor_expansion hm ρ]
        have hset_r : (X - n).divisors.filter (fun r => r ≤ T * T) =
            (Icc 1 (T * T)).filter (fun r => r ∣ X - n) := by
          ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, hm.ne'⟩, h.1.2⟩⟩
        have hset_d : (X - n).divisors.filter (fun d => d ≤ U * V) =
            (Icc 1 (U * V)).filter (fun d => d ∣ X - n) := by
          ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, hm.ne'⟩, h.1.2⟩⟩
        rw [hset_r, hset_d, sum_filter, sum_filter]
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
        by_cases hr : r ∣ X - n <;> by_cases hd : d ∣ X - n
        · simp [hr, hd]; ring
        · simp [hr, hd]
        · simp [hr, hd]
        · simp [hr, hd]
    _ = ∑ r ∈ Icc 1 (T * T), ∑ d ∈ Icc 1 (U * V), ∑ n ∈ Icc 1 (X - 2),
          if d ∣ X - n ∧ r ∣ X - n then
            selbergLambda T ρ r * (gammaUV U V d * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ)))
          else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => sum_comm
    _ = ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
            ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (Nat.lcm d r) n X),
              vonMangoldt n * Real.log ((X - n : ℕ) : ℝ) := by
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [sum_filter, mul_sum, mul_sum]
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨_, hn2⟩ := mem_Icc.mp hn
        have hiff : (d ∣ X - n ∧ r ∣ X - n) ↔ Nat.ModEq (Nat.lcm d r) n X := by
          rw [Nat.modEq_iff_dvd' (by omega : n ≤ X), Nat.lcm_dvd_iff]
        by_cases h : d ∣ X - n ∧ r ∣ X - n
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), mul_zero, mul_zero]

/-- Exact double-reindexing identity for the pre-sieved Vaughan Type-I local factor sum
    (`Paper 7`, Theorem 1.4(iv), line 360), reducing to `Paper7VaughanMu.gammaUV_main_identity`. -/
theorem presieved_gammaUV_local_identity {X U V r : ℕ} (hr1 : 1 ≤ r)
    (hsf : Squarefree r) (_hcop : Nat.Coprime r X) :
    (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)) =
      localFactor X r * ∑ r₁ ∈ r.divisors, ∑ r₂ ∈ r.divisors,
        (moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
          ∑ g ∈ (Icc 1 (min (U / r₁) (V / r₂))).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
            ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
              plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g) := by
  have hstep1 : (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)) =
      ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V,
        smallMu U a * smallMu V b * localFactor X (Nat.lcm (a * b) r) := by
    calc (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r))
        = ∑ z ∈ (Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal,
            smallMu U z.2.1 * smallMu V z.2.2 * localFactor X (Nat.lcm z.1 r) := by
          simp_rw [gammaUV_apply, sum_mul]
          exact (sum_sigma (s := Icc 1 (U * V)) (t := Nat.divisorsAntidiagonal)
            (f := fun z => smallMu U z.2.1 * smallMu V z.2.2 * localFactor X (Nat.lcm z.1 r))).symm
      _ = ∑ z ∈ ((Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal).filter
            (fun z => z.2.1 ≤ U ∧ z.2.2 ≤ V),
            smallMu U z.2.1 * smallMu V z.2.2 * localFactor X (Nat.lcm z.1 r) := by
          symm
          apply sum_subset (filter_subset _ _)
          intro z _ hnot
          rw [mem_filter] at hnot
          unfold smallMu
          rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply]
          by_cases h1 : z.2.1 ≤ U
          · have h2 : ¬ z.2.2 ≤ V := fun h2 => hnot ⟨by assumption, h1, h2⟩
            simp [h1, h2]
          · simp [h1]
      _ = ∑ p ∈ Icc 1 U ×ˢ Icc 1 V,
            smallMu U p.1 * smallMu V p.2 * localFactor X (Nat.lcm (p.1 * p.2) r) := by
          refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
          · intro z hz
            obtain ⟨hzD, h1, h2⟩ := mem_filter.mp hz
            obtain ⟨_, hanti⟩ := mem_sigma.mp hzD
            obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
            exact mem_product.mpr
              ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.pos_of_ne_zero hne), h1⟩,
               mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ Nat.pos_of_ne_zero hne), h2⟩⟩
          · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ (h : p₁ = p₂)
            have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
            have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₂).1).2).1
            dsimp at hm₁ hm₂; subst p₂; rw [← hm₁, ← hm₂]
          · intro p hp
            obtain ⟨haI, hbI⟩ := mem_product.mp hp
            obtain ⟨ha1, haU⟩ := mem_Icc.mp haI
            obtain ⟨hb1, hbV⟩ := mem_Icc.mp hbI
            have hpos := Nat.mul_pos ha1 hb1
            exact ⟨⟨p.1 * p.2, p⟩, mem_filter.mpr ⟨mem_sigma.mpr
              ⟨mem_Icc.mpr ⟨hpos, Nat.mul_le_mul haU hbV⟩,
               Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, haU, hbV⟩, rfl⟩
          · intro z hz
            have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp hz).1).2).1
            rw [hmul]
      _ = ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V,
            smallMu U a * smallMu V b * localFactor X (Nat.lcm (a * b) r) := by rw [sum_product]
  -- Reindex a ∈ Icc 1 U via indexes r U and b ∈ Icc 1 V via indexes r V
  have hre_one : ∀ (W₀ : ℕ) (g : ℕ → ℝ),
      (∑ x ∈ Icc 1 W₀, smallMu W₀ x * g x) =
        ∑ r₀ ∈ r.divisors, (moebius r₀ : ℝ) *
          ∑ x' ∈ (Icc 1 (W₀ / r₀)).filter (fun x' => x'.Coprime r),
            smallMu (W₀ / r₀) x' * g (x' * r₀) := by
    intro W₀ g
    have h1 : (∑ x ∈ Icc 1 W₀, smallMu W₀ x * g x) =
        ∑ x ∈ (Icc 1 W₀).filter Squarefree, (moebius x : ℝ) * g x := by
      rw [sum_filter]
      refine sum_congr rfl fun x hx => ?_
      have hxW := (mem_Icc.mp hx).2
      unfold smallMu; rw [VaughanIdentity.low_apply, if_pos hxW, intCoe_apply]
      by_cases hs : Squarefree x
      · rw [if_pos hs]
      · rw [if_neg hs, moebius_eq_zero_of_not_squarefree hs, Int.cast_zero, zero_mul]
    have h2 : (∑ x ∈ (Icc 1 W₀).filter Squarefree, (moebius x : ℝ) * g x) =
        ∑ z ∈ (indexes r W₀).filter (fun z => Squarefree (z.2 * z.1)),
          (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
      refine sum_bij' (fun x _ => splitD r x) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hm, hs⟩ := mem_filter.mp hx
        obtain ⟨hi, he⟩ := split_mem hr1 hm hs
        exact mem_filter.mpr ⟨hi, by rw [he]; exact hs⟩
      · intro z hz
        obtain ⟨hi, hs⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(merge hi).1, hs⟩
      · exact fun x hx => (split_mem hr1 (mem_filter.mp hx).1 (mem_filter.mp hx).2).2
      · exact fun _ h => (merge (mem_filter.mp h).1).2.1
      · intro x hx
        rw [(split_mem hr1 (mem_filter.mp hx).1 (mem_filter.mp hx).2).2]
    have h3 : (∑ z ∈ (indexes r W₀).filter (fun z => Squarefree (z.2 * z.1)),
        (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1)) =
        ∑ z ∈ indexes r W₀, (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
      apply sum_subset (filter_subset _ _)
      intro z _ hn
      have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hn (mem_filter.mpr ⟨by assumption, hs⟩)
      simp [moebius_eq_zero_of_not_squarefree hns]
    rw [h1, h2, h3, sum_rows r W₀ (fun r₀ x' => (moebius (x' * r₀) : ℝ) * g (x' * r₀))]
    refine sum_congr rfl fun r₀ hr₀ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x' hx' => ?_
    obtain ⟨hx'I, hx'cop⟩ := mem_filter.mp hx'
    have hx'W := (mem_Icc.mp hx'I).2
    have hcop₀ : x'.Coprime r₀ := hx'cop.of_dvd_right (Nat.mem_divisors.mp hr₀).1
    unfold smallMu
    rw [VaughanIdentity.low_apply, if_pos hx'W, intCoe_apply,
      isMultiplicative_moebius.map_mul_of_coprime hcop₀, Int.cast_mul]
    ring
  rw [hstep1]
  have hre_a := hre_one U (fun a => ∑ b ∈ Icc 1 V, smallMu V b * localFactor X (Nat.lcm (a * b) r))
  -- Apply hre_one without needing hgz since smallMu already kills non-squarefree.
  -- Check that hre_one does not use hgz:
  calc (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V, smallMu U a * smallMu V b * localFactor X (Nat.lcm (a * b) r))
      = ∑ a ∈ Icc 1 U, smallMu U a * (∑ b ∈ Icc 1 V, smallMu V b * localFactor X (Nat.lcm (a * b) r)) := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ = ∑ r₁ ∈ r.divisors, (moebius r₁ : ℝ) *
          ∑ a' ∈ (Icc 1 (U / r₁)).filter (fun a' => a'.Coprime r),
            smallMu (U / r₁) a' *
              (∑ b ∈ Icc 1 V, smallMu V b * localFactor X (Nat.lcm ((a' * r₁) * b) r)) := hre_a
    _ = localFactor X r * ∑ r₁ ∈ r.divisors, ∑ r₂ ∈ r.divisors,
          (moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
            ∑ d ∈ Icc 1 ((U / r₁) * (V / r₂)),
              gammaUV (U / r₁) (V / r₂) d * localFactor (r * X) d := by
        rw [mul_sum]
        refine sum_congr rfl fun r₁ hr₁ => ?_
        have hinner_b : ∀ a' ∈ (Icc 1 (U / r₁)).filter (fun a' => a'.Coprime r),
            (∑ b ∈ Icc 1 V, smallMu V b * localFactor X (Nat.lcm ((a' * r₁) * b) r)) =
              ∑ r₂ ∈ r.divisors, (moebius r₂ : ℝ) *
                ∑ b' ∈ (Icc 1 (V / r₂)).filter (fun b' => b'.Coprime r),
                  smallMu (V / r₂) b' *
                    (localFactor X r * (Nat.gcd r₁ r₂ : ℝ)⁻¹ * localFactor (r * X) (a' * b')) := by
          intro a' ha'
          have ha'cop := (mem_filter.mp ha').2
          rw [hre_one V (fun b => localFactor X (Nat.lcm ((a' * r₁) * b) r))]
          refine sum_congr rfl fun r₂ hr₂ => ?_
          congr 1; refine sum_congr rfl fun b' hb' => ?_
          have hb'cop := (mem_filter.mp hb').2
          rw [lcm_quad_squarefree hsf hr₁ hr₂ ha'cop hb'cop,
            localFactor_quad_squarefree hr₁ hr₂ ha'cop hb'cop]
        calc (moebius r₁ : ℝ) * ∑ a' ∈ (Icc 1 (U / r₁)).filter (fun a' => a'.Coprime r),
                smallMu (U / r₁) a' *
                  (∑ b ∈ Icc 1 V, smallMu V b * localFactor X (Nat.lcm ((a' * r₁) * b) r))
            = (moebius r₁ : ℝ) * ∑ a' ∈ (Icc 1 (U / r₁)).filter (fun a' => a'.Coprime r),
                ∑ r₂ ∈ r.divisors,
                  (moebius r₂ : ℝ) * localFactor X r * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
                    ∑ b' ∈ (Icc 1 (V / r₂)).filter (fun b' => b'.Coprime r),
                      smallMu (U / r₁) a' * smallMu (V / r₂) b' * localFactor (r * X) (a' * b') := by
              congr 1; refine sum_congr rfl fun a' ha' => ?_
              rw [hinner_b a' ha', mul_sum]
              refine sum_congr rfl fun r₂ _ => ?_
              simp only [mul_sum]
              exact sum_congr rfl fun b' _ => by ring
          _ = localFactor X r * ∑ r₂ ∈ r.divisors,
                (moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
                  ∑ a' ∈ (Icc 1 (U / r₁)).filter (fun a' => a'.Coprime r),
                    ∑ b' ∈ (Icc 1 (V / r₂)).filter (fun b' => b'.Coprime r),
                      smallMu (U / r₁) a' * smallMu (V / r₂) b' * localFactor (r * X) (a' * b') := by
              rw [sum_comm, mul_sum, mul_sum]
              refine sum_congr rfl fun r₂ _ => ?_
              simp only [← mul_sum]; ring
          _ = localFactor X r * ∑ r₂ ∈ r.divisors,
                (moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
                  ∑ d ∈ Icc 1 ((U / r₁) * (V / r₂)),
                    gammaUV (U / r₁) (V / r₂) d * localFactor (r * X) d := by
              congr 1; refine sum_congr rfl fun r₂ _ => ?_
              congr 1
              -- Removing the `.Coprime r` filter leaves sum unchanged since `localFactor (r * X) (a' * b') = 0` otherwise
              have hdrop : (∑ a' ∈ (Icc 1 (U / r₁)).filter (fun a' => a'.Coprime r),
                  ∑ b' ∈ (Icc 1 (V / r₂)).filter (fun b' => b'.Coprime r),
                    smallMu (U / r₁) a' * smallMu (V / r₂) b' * localFactor (r * X) (a' * b')) =
                  ∑ a' ∈ Icc 1 (U / r₁), ∑ b' ∈ Icc 1 (V / r₂),
                    smallMu (U / r₁) a' * smallMu (V / r₂) b' * localFactor (r * X) (a' * b') := by
                simp only [sum_filter]
                refine sum_congr rfl fun a' _ => ?_
                by_cases ha'c : a'.Coprime r
                · rw [if_pos ha'c]
                  refine sum_congr rfl fun b' _ => ?_
                  by_cases hb'c : b'.Coprime r
                  · rw [if_pos hb'c]
                  · rw [if_neg hb'c]
                    unfold localFactor
                    rw [if_neg (fun h => hb'c ((Nat.coprime_mul_iff_left.mp
                      (Nat.coprime_mul_iff_right.mp h).1).2)), mul_zero]
                · rw [if_neg ha'c]
                  symm; refine sum_eq_zero fun b' _ => ?_
                  unfold localFactor
                  rw [if_neg (fun h => ha'c ((Nat.coprime_mul_iff_left.mp
                    (Nat.coprime_mul_iff_right.mp h).1).1)), mul_zero]
              rw [hdrop, ← sum_product']
              symm
              calc (∑ d ∈ Icc 1 ((U / r₁) * (V / r₂)),
                      gammaUV (U / r₁) (V / r₂) d * localFactor (r * X) d)
                  = ∑ z ∈ (Icc 1 ((U / r₁) * (V / r₂))).sigma Nat.divisorsAntidiagonal,
                      smallMu (U / r₁) z.2.1 * smallMu (V / r₂) z.2.2 * localFactor (r * X) z.1 := by
                    simp_rw [gammaUV_apply, sum_mul]
                    exact (sum_sigma (s := Icc 1 ((U / r₁) * (V / r₂))) (t := Nat.divisorsAntidiagonal)
                      (f := fun z => smallMu (U / r₁) z.2.1 * smallMu (V / r₂) z.2.2 * localFactor (r * X) z.1)).symm
                _ = ∑ z ∈ ((Icc 1 ((U / r₁) * (V / r₂))).sigma Nat.divisorsAntidiagonal).filter
                      (fun z => z.2.1 ≤ U / r₁ ∧ z.2.2 ≤ V / r₂),
                      smallMu (U / r₁) z.2.1 * smallMu (V / r₂) z.2.2 * localFactor (r * X) z.1 := by
                    symm
                    apply sum_subset (filter_subset _ _)
                    intro z _ hnot; rw [mem_filter] at hnot
                    unfold smallMu; rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply]
                    by_cases h1 : z.2.1 ≤ U / r₁
                    · have h2 : ¬ z.2.2 ≤ V / r₂ := fun h2 => hnot ⟨by assumption, h1, h2⟩
                      simp [h1, h2]
                    · simp [h1]
                _ = ∑ p ∈ Icc 1 (U / r₁) ×ˢ Icc 1 (V / r₂),
                      smallMu (U / r₁) p.1 * smallMu (V / r₂) p.2 * localFactor (r * X) (p.1 * p.2) := by
                    refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
                    · intro z hz
                      obtain ⟨hzD, h1, h2⟩ := mem_filter.mp hz
                      obtain ⟨_, hanti⟩ := mem_sigma.mp hzD
                      obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
                      exact mem_product.mpr
                        ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.pos_of_ne_zero hne), h1⟩,
                         mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ Nat.pos_of_ne_zero hne), h2⟩⟩
                    · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ (h : p₁ = p₂)
                      have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
                      have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₂).1).2).1
                      dsimp at hm₁ hm₂; subst p₂; rw [← hm₁, ← hm₂]
                    · intro p hp
                      obtain ⟨haI, hbI⟩ := mem_product.mp hp
                      obtain ⟨ha1, haU⟩ := mem_Icc.mp haI
                      obtain ⟨hb1, hbV⟩ := mem_Icc.mp hbI
                      have hpos := Nat.mul_pos ha1 hb1
                      exact ⟨⟨p.1 * p.2, p⟩, mem_filter.mpr ⟨mem_sigma.mpr
                        ⟨mem_Icc.mpr ⟨hpos, Nat.mul_le_mul haU hbV⟩,
                         Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, haU, hbV⟩, rfl⟩
                    · intro z hz
                      have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp hz).1).2).1
                      rw [hmul]
    _ = _ := by
        congr 1; refine sum_congr rfl fun r₁ _ => sum_congr rfl fun r₂ _ => ?_
        rw [Paper7VaughanMu.gammaUV_main_identity (r * X) (U / r₁) (V / r₂)]

/-- Unconditional ZFC proof of asymmetric Vaughan Type-I healing on pre-sieved
    Goldbach sums (`Paper 7`, Theorem 1.4(iv)):
    `|T_I^{W^+}(X; U, V)| ≤ K * X / (log X)^A` whenever `V / T^2 ≥ X^η` (`η > 0`)
    and `U * V * T^2 ≤ √X / (log X)^(2A + 267)`. -/
theorem presieved_typeI_annihilation {η A : ℝ} (hη : 0 < η) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ (T U V : ℕ) (ρ : ℕ → ℝ),
        1 ≤ T → 1 ≤ U → 1 ≤ V →
        root X η ≤ ((V / (T * T) : ℕ) : ℝ) →
        ((U * V * (T * T) : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 267) →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u, ¬ Nat.Coprime u X → ρ u = 0) →
        (∀ u ∈ Icc 1 T, |ρ u| ≤ 1) →
        |T_I_presieved X U V (boundedSqPresieve T ρ)| ≤ K * scale X A := by
  obtain ⟨M, hM, hplain⟩ := plain_uniform_any_eta (η := η / 2) (A := A + 22)
    (by positivity) (by linarith)
  obtain ⟨B_bv, hB_bv, hbv⟩ := odd_family_bv (b := 2 * A + 259) (by linarith)
  let C_cs : ℝ := √(5 * (2 : ℝ) ^ 256 * B_bv)
  let C_main : ℝ := 3 * (2 : ℝ) ^ 16 * (108 * M + 324)
  refine ⟨C_main + C_cs + (2 : ℝ) ^ 16 + 1, by positivity, ?_⟩
  have hG_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 4 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hplain, hbv, hG_ge4, margin (A + 26) (η / 4) (by positivity),
    absorb (A + 18), absorb A]
    with X hp_unif hbv_X hG4 hmarg hxA18 hxA he T U V ρ hT1 hU1 hV1 hVT_lo hQ_hi hρ_sf hρ_cop hρ_bd
  obtain ⟨h9, hl, _⟩ := hxA
  obtain ⟨_, _, hcost18⟩ := hxA18
  have hlog_pos : 0 < Real.log X := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let Q := U * V * (T * T)
  have hQ_nsqrt : Q ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Q : ℝ) ≤ Real.sqrt X :=
      hQ_hi.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hQX : Q ≤ X := hQ_nsqrt.trans (Nat.sqrt_le_self X)
  have hTT_pos : 0 < T * T := Nat.mul_pos hT1 hT1
  have hUV_X : U * V ≤ X := (Nat.le_mul_of_pos_right (U * V) hTT_pos).trans hQX
  have hUX : U ≤ X := (Nat.le_mul_of_pos_right U hV1).trans hUV_X
  have hVX : V ≤ X := (Nat.le_mul_of_pos_left V hU1).trans hUV_X
  have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_left (T * T) (Nat.mul_pos hU1 hV1)).trans hQX
  have htriv_plain : ∀ (m₀ w : ℕ), w ≤ X → |plain m₀ w| ≤ 6 * (Real.log X) ^ 2 := by
    intro m₀ w hw
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ b ∈ (Icc 1 w).filter (fun b => Nat.Coprime b m₀),
            |(moebius b : ℝ) / (b.totient : ℝ)|)
        ≤ ∑ b ∈ Icc 1 X, (3 * Real.log X * (b : ℝ)⁻¹) := by
          refine (sum_le_sum fun b hb => ?_).trans
            (sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (Icc_subset_Icc le_rfl hw))
              (fun b _ _ => by positivity))
          obtain ⟨hb1, hbw⟩ := mem_Icc.mp (mem_filter.mp hb).1
          have hm : |(moebius b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          have hbt : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb1
          rw [abs_div, abs_of_pos hbt, div_eq_mul_inv]
          calc |(moebius b : ℝ)| * (b.totient : ℝ)⁻¹
              ≤ 1 * (3 * Real.log X * (b : ℝ)⁻¹) :=
                mul_le_mul hm (BVArithmetic.reciprocal hl hb1 (hbw.trans hw))
                  (by positivity) zero_le_one
            _ = 3 * Real.log X * (b : ℝ)⁻¹ := one_mul _
      _ = 3 * Real.log X * ∑ b ∈ Icc 1 X, (b : ℝ)⁻¹ := by rw [← mul_sum]
      _ ≤ 3 * Real.log X * H X :=
          mul_le_mul_of_nonneg_left (DivisorTail.harmonic X) (by positivity)
      _ ≤ 3 * Real.log X * (2 * Real.log X) :=
          mul_le_mul_of_nonneg_left (by unfold H; linarith) (by positivity)
      _ = 6 * (Real.log X) ^ 2 := by ring
  rw [T_I_presieved_fubini]
  have hsplit : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
      ∑ d ∈ Icc 1 (U * V), gammaUV U V d * weightedProg X (Nat.lcm d r)) =
      (logMainTerm X * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)) +
      (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
          (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  have hmain_bound : |logMainTerm X * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
      ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)| ≤
      C_main * scale X A := by
    let G₀ := ⌊root X (η / 4)⌋₊
    have hG₀_ge4 : 4 ≤ G₀ := Nat.le_floor hG4
    have hG₀_ge1 : 1 ≤ G₀ := by omega
    have hG₀_le : (G₀ : ℝ) ≤ root X (η / 4) := Nat.floor_le (by unfold root; positivity)
    have hG₀_lo : root X (η / 4) / 2 ≤ (G₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (root X (η / 4))
      have hr4 : 4 ≤ root X (η / 4) := hG4
      linarith
    have hterm_r : ∀ r ∈ Icc 1 (T * T),
        |selbergLambda T ρ r * ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)| ≤
          ((108 * M + 324) / (Real.log X) ^ (A + 20)) * ((tau r) ^ 4 * (r.totient : ℝ)⁻¹) := by
      intro r hr
      obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
      have hrX : r ≤ X := hrTT.trans hTT_X
      by_cases hsf : Squarefree r
      · by_cases hcop : Nat.Coprime r X
        · rw [presieved_gammaUV_local_identity hr1 hsf hcop]
          have hlam := selbergLambda_abs_le_tau_sq T ρ zero_le_one hρ_bd hr1
          rw [one_pow, one_mul] at hlam
          have hpair : ∀ r₁ ∈ r.divisors, ∀ r₂ ∈ r.divisors,
              |(moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
                ∑ g ∈ (Icc 1 (min (U / r₁) (V / r₂))).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                  ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                    plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g)| ≤
                (108 * M + 324) / (Real.log X) ^ (A + 20) := by
            intro r₁ hr₁ r₂ hr₂
            have hr₂_le : r₂ ≤ T * T := (Nat.le_of_dvd hr1 (Nat.mem_divisors.mp hr₂).1).trans hrTT
            have hr₁_pos : 0 < r₁ := Nat.pos_of_mem_divisors hr₁
            have hr₂_pos : 0 < r₂ := Nat.pos_of_mem_divisors hr₂
            have hcoeff1 : |(moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹| ≤ 1 := by
              have hm1 : |(moebius r₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hm2 : |(moebius r₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hginv : (Nat.gcd r₁ r₂ : ℝ)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (by exact_mod_cast Nat.gcd_pos_of_pos_left r₂ hr₁_pos)
              rw [abs_mul, abs_mul, abs_inv, Nat.abs_cast]
              exact mul_le_one₀ (mul_le_one₀ hm1 (abs_nonneg _) hm2)
                (inv_nonneg.mpr (Nat.cast_nonneg _)) hginv
            let M_lim := min (U / r₁) (V / r₂)
            have hM_X : M_lim ≤ X := (min_le_left _ _).trans ((Nat.div_le_self _ _).trans hUX)
            have hg_sum : |∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                  plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g)| ≤
                (108 * M + 324) / (Real.log X) ^ (A + 20) := by
              refine (abs_sum_le_sum_abs _ _).trans ?_
              have hpt_g : ∀ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                  |((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                    plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g)| ≤
                  (if g ≤ G₀ then (54 * M / (Real.log X) ^ (A + 21)) * (g : ℝ)⁻¹ else 0) +
                  (if G₀ < g then 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ else 0) := by
                intro g hg_mem
                obtain ⟨hgI, _⟩ := mem_filter.mp hg_mem
                obtain ⟨hg1, hgM⟩ := mem_Icc.mp hgI
                have hgX : g ≤ X := hgM.trans hM_X
                have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg1
                have hgt_pos : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.mpr hg1
                have hrec := BVArithmetic.reciprocal hl hg1 hgX
                have hgt_inv_sq : ((g.totient : ℝ) ^ 2)⁻¹ ≤ 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 2 := by
                  rw [← inv_pow]
                  calc ((g.totient : ℝ)⁻¹) ^ 2 ≤ (3 * Real.log X * (g : ℝ)⁻¹) ^ 2 :=
                        pow_le_pow_left₀ (by positivity) hrec 2
                    _ = 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 2 := by field_simp [hg_pos.ne']; ring
                have hpre : |(moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))| ≤
                    9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 := by
                  have hm : |(moebius g : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                  rw [abs_div, abs_of_pos (mul_pos hg_pos (sq_pos_of_pos hgt_pos)),
                    div_eq_mul_inv, mul_inv]
                  calc |(moebius g : ℝ)| * ((g : ℝ)⁻¹ * ((g.totient : ℝ) ^ 2)⁻¹)
                      ≤ 1 * ((g : ℝ)⁻¹ * (9 * (Real.log X) ^ 2 / (g : ℝ) ^ 2)) :=
                        mul_le_mul hm (mul_le_mul_of_nonneg_left hgt_inv_sq (by positivity))
                          (by positivity) zero_le_one
                    _ = 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 := by field_simp [hg_pos.ne']; ring
                have hU_triv : |plain (g * (r * X)) ((U / r₁) / g)| ≤ 6 * (Real.log X) ^ 2 :=
                  htriv_plain _ _ ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hUX))
                by_cases hgG : g ≤ G₀
                · rw [if_pos hgG, if_neg (not_lt.mpr hgG), add_zero]
                  have hVr₂_lo : root X η ≤ ((V / r₂ : ℕ) : ℝ) :=
                    hVT_lo.trans (by exact_mod_cast Nat.div_le_div_left hr₂_le hr₂_pos)
                  have hquot_lo : root X (η / 2) ≤ (((V / r₂) / g : ℕ) : ℝ) :=
                    quotient_any_eta hη (by omega : 1 ≤ X) (by dsimp [root] at hG4 ⊢; linarith) hVr₂_lo hg1
                      ((show (g : ℝ) ≤ G₀ by exact_mod_cast hgG).trans hG₀_le)
                  have hgrX_pos : 0 < g * (r * X) := Nat.mul_pos hg1 (Nat.mul_pos hr1 (by omega))
                  have hgrX_cube : g * (r * X) ≤ X ^ 3 := by
                    calc g * (r * X) ≤ X * (X * X) :=
                          Nat.mul_le_mul hgX (Nat.mul_le_mul_right X hrX)
                      _ = X ^ 3 := by ring
                  have hV_unif : |plain (g * (r * X)) ((V / r₂) / g)| ≤ M / (Real.log X) ^ (A + 25) := by
                    simpa [show A + 22 + 3 = A + 25 by ring] using
                      hp_unif (g * (r * X)) ((V / r₂) / g) hgrX_pos hgrX_cube hquot_lo
                        ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hVX))
                  have hg3_ge : (g : ℝ) ≤ (g : ℝ) ^ 3 := by
                    have hg1r : (1 : ℝ) ≤ g := by exact_mod_cast hg1
                    calc (g : ℝ) = (g : ℝ) * 1 := (mul_one _).symm
                      _ ≤ (g : ℝ) * (g : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hg1r) hg_pos.le
                      _ = (g : ℝ) ^ 3 := by ring
                  have hpre1 : 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 ≤ 9 * (Real.log X) ^ 2 * (g : ℝ)⁻¹ := by
                    rw [div_eq_mul_inv]
                    exact mul_le_mul_of_nonneg_left (inv_anti₀ hg_pos hg3_ge) (by positivity)
                  have hLA21 := Real.rpow_pos_of_pos hlog_pos (A + 21)
                  have hpow25 : (Real.log X) ^ (A + 25) = (Real.log X) ^ (A + 21) * (Real.log X) ^ 4 := by
                    rw [show A + 25 = (A + 21) + ((4 : ℕ) : ℝ) by push_cast; ring,
                      Real.rpow_add hlog_pos, Real.rpow_natCast]
                  rw [abs_mul, abs_mul]
                  calc |((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2)))| *
                          |plain (g * (r * X)) ((U / r₁) / g)| * |plain (g * (r * X)) ((V / r₂) / g)|
                      ≤ (9 * (Real.log X) ^ 2 * (g : ℝ)⁻¹) * (6 * (Real.log X) ^ 2) *
                          (M / (Real.log X) ^ (A + 25)) :=
                        mul_le_mul (mul_le_mul (hpre.trans hpre1) hU_triv (abs_nonneg _) (by positivity))
                          hV_unif (abs_nonneg _) (by positivity)
                    _ = (54 * M / (Real.log X) ^ (A + 21)) * (g : ℝ)⁻¹ := by
                        rw [hpow25]; field_simp [hlog_pos.ne', hLA21.ne', hg_pos.ne']; ring
                · have hgt : G₀ < g := not_le.mp hgG
                  rw [if_neg hgG, if_pos hgt, zero_add]
                  have hV_triv : |plain (g * (r * X)) ((V / r₂) / g)| ≤ 6 * (Real.log X) ^ 2 :=
                    htriv_plain _ _ ((Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hVX))
                  have hg2_3 : (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 3 := by
                    have hg1r : (1 : ℝ) ≤ g := by exact_mod_cast hg1
                    calc (g : ℝ) ^ 2 = (g : ℝ) ^ 2 * 1 := (mul_one _).symm
                      _ ≤ (g : ℝ) ^ 2 * (g : ℝ) := mul_le_mul_of_nonneg_left hg1r (sq_nonneg _)
                      _ = (g : ℝ) ^ 3 := by ring
                  have hpre2 : 9 * (Real.log X) ^ 2 / (g : ℝ) ^ 3 ≤
                      9 * (Real.log X) ^ 2 * ((g : ℝ) ^ 2)⁻¹ := by
                    rw [div_eq_mul_inv]
                    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hg_pos) hg2_3) (by positivity)
                  rw [abs_mul, abs_mul]
                  calc |((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2)))| *
                          |plain (g * (r * X)) ((U / r₁) / g)| * |plain (g * (r * X)) ((V / r₂) / g)|
                      ≤ (9 * (Real.log X) ^ 2 * ((g : ℝ) ^ 2)⁻¹) * (6 * (Real.log X) ^ 2) *
                          (6 * (Real.log X) ^ 2) :=
                        mul_le_mul (mul_le_mul (hpre.trans hpre2) hU_triv (abs_nonneg _) (by positivity))
                          hV_triv (abs_nonneg _) (by positivity)
                    _ = 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ := by ring
              apply (sum_le_sum hpt_g).trans
              rw [sum_add_distrib]
              have hlow_g : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                  if g ≤ G₀ then (54 * M / (Real.log X) ^ (A + 21)) * (g : ℝ)⁻¹ else 0) ≤
                  108 * M / (Real.log X) ^ (A + 20) := by
                have hsub1 : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                    if g ≤ G₀ then (54 * M / (Real.log X) ^ (A + 21)) * (g : ℝ)⁻¹ else 0) ≤
                    (54 * M / (Real.log X) ^ (A + 21)) * ∑ g ∈ Icc 1 X, (g : ℝ)⁻¹ := by
                  rw [mul_sum]
                  refine (sum_le_sum fun g _ => ?_).trans
                    (sum_le_sum_of_subset_of_nonneg
                      ((filter_subset _ _).trans (Icc_subset_Icc le_rfl hM_X))
                      (fun g _ _ => by positivity))
                  split_ifs
                  · exact le_rfl
                  · positivity
                have hLA20 := Real.rpow_pos_of_pos hlog_pos (A + 20)
                have hpow21 : (Real.log X) ^ (A + 21) = (Real.log X) ^ (A + 20) * Real.log X := by
                  rw [← Real.rpow_add_one hlog_pos.ne' (A + 20)]; congr 1; ring
                calc _ ≤ (54 * M / (Real.log X) ^ (A + 21)) * H X :=
                      hsub1.trans (mul_le_mul_of_nonneg_left (DivisorTail.harmonic X) (by positivity))
                  _ ≤ (54 * M / (Real.log X) ^ (A + 21)) * (2 * Real.log X) :=
                      mul_le_mul_of_nonneg_left (by unfold H; linarith) (by positivity)
                  _ = 108 * M / (Real.log X) ^ (A + 20) := by
                      rw [hpow21]; field_simp [hlog_pos.ne', hLA20.ne']; ring
              have hhigh_g : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                  if G₀ < g then 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ else 0) ≤
                  324 / (Real.log X) ^ (A + 20) := by
                have hsub2 : (∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                    if G₀ < g then 324 * (Real.log X) ^ 6 * ((g : ℝ) ^ 2)⁻¹ else 0) ≤
                    324 * (Real.log X) ^ 6 * ∑ g ∈ Ioc G₀ X, ((g : ℝ) ^ 2)⁻¹ := by
                  rw [← sum_filter, mul_sum]
                  refine sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => by positivity)
                  intro g hg
                  obtain ⟨hgf, hgt⟩ := mem_filter.mp hg
                  exact mem_Ioc.mpr ⟨hgt, (mem_Icc.mp (mem_filter.mp hgf).1).2.trans hM_X⟩
                have hG₀_pos : (0 : ℝ) < G₀ := by exact_mod_cast hG₀_ge1
                have hr_pos : 0 < root X (η / 4) := by unfold root; positivity
                have hLA20 := Real.rpow_pos_of_pos hlog_pos (A + 20)
                have hpow26 : (Real.log X) ^ (A + 26) = (Real.log X) ^ (A + 20) * (Real.log X) ^ 6 := by
                  rw [show A + 26 = (A + 20) + ((6 : ℕ) : ℝ) by push_cast; ring,
                    Real.rpow_add hlog_pos, Real.rpow_natCast]
                have hG_inv : (G₀ : ℝ)⁻¹ ≤ 1 / ((Real.log X) ^ (A + 20) * (Real.log X) ^ 6) := by
                  rw [one_div]
                  refine inv_anti₀ (mul_pos hLA20 (by positivity)) ?_
                  rw [← hpow26]
                  exact hmarg.trans hG₀_lo
                calc _ ≤ 324 * (Real.log X) ^ 6 * (G₀ : ℝ)⁻¹ :=
                      hsub2.trans (mul_le_mul_of_nonneg_left (inv_sq_tail_le hG₀_ge1) (by positivity))
                  _ ≤ 324 * (Real.log X) ^ 6 * (1 / ((Real.log X) ^ (A + 20) * (Real.log X) ^ 6)) :=
                      mul_le_mul_of_nonneg_left hG_inv (by positivity)
                  _ = 324 / (Real.log X) ^ (A + 20) := by
                      field_simp [hlog_pos.ne', hLA20.ne']; ring
              exact (add_le_add hlow_g hhigh_g).trans_eq (by ring)
            rw [abs_mul]
            calc |(moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹| *
                    |∑ g ∈ (Icc 1 M_lim).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                      ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                        plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g)|
                ≤ 1 * ((108 * M + 324) / (Real.log X) ^ (A + 20)) :=
                  mul_le_mul hcoeff1 hg_sum (abs_nonneg _) zero_le_one
              _ = (108 * M + 324) / (Real.log X) ^ (A + 20) := one_mul _
          have hr12_sum : |∑ r₁ ∈ r.divisors, ∑ r₂ ∈ r.divisors,
              (moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
                ∑ g ∈ (Icc 1 (min (U / r₁) (V / r₂))).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                  ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                    plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g)| ≤
              (tau r) ^ 2 * ((108 * M + 324) / (Real.log X) ^ (A + 20)) := by
            rw [← sum_product']
            refine (abs_sum_le_sum_abs _ _).trans ?_
            refine (sum_le_card_nsmul _ _ ((108 * M + 324) / (Real.log X) ^ (A + 20))
              fun p hp => hpair p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).trans ?_
            rw [card_product, nsmul_eq_mul, tau, sq]
            push_cast; exact le_rfl
          rw [abs_mul, abs_mul, abs_of_nonneg (ProgressionBridge.local_unit hr1).1]
          calc |selbergLambda T ρ r| *
                  (localFactor X r * |∑ r₁ ∈ r.divisors, ∑ r₂ ∈ r.divisors,
                    (moebius r₁ : ℝ) * (moebius r₂ : ℝ) * (Nat.gcd r₁ r₂ : ℝ)⁻¹ *
                      ∑ g ∈ (Icc 1 (min (U / r₁) (V / r₂))).filter (fun g => Squarefree g ∧ Nat.Coprime g (r * X)),
                        ((moebius g : ℝ) / ((g : ℝ) * ((g.totient : ℝ) ^ 2))) *
                          plain (g * (r * X)) ((U / r₁) / g) * plain (g * (r * X)) ((V / r₂) / g)|)
              ≤ (tau r) ^ 2 * (localFactor X r *
                  ((tau r) ^ 2 * ((108 * M + 324) / (Real.log X) ^ (A + 20)))) :=
                mul_le_mul hlam
                  (mul_le_mul_of_nonneg_left hr12_sum (ProgressionBridge.local_unit hr1).1)
                  (mul_nonneg (ProgressionBridge.local_unit hr1).1 (abs_nonneg _)) (sq_nonneg _)
            _ = ((108 * M + 324) / (Real.log X) ^ (A + 20)) * ((tau r) ^ 4 * (r.totient : ℝ)⁻¹) := by
                unfold localFactor; rw [if_pos hcop]; ring
        · rw [selbergLambda_zero_of_not_coprime T X ρ hρ_cop hcop, zero_mul, abs_zero]
          have htr := tau_nonneg r; positivity
      · rw [selbergLambda_zero_of_not_squarefree T ρ hρ_sf hsf, zero_mul, abs_zero]
        have htr := tau_nonneg r; positivity
    have hlogM := logMainTerm_bounds X
    rw [abs_mul, abs_of_nonneg hlogM.1]
    have hr_tot : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹) ≤
        3 * (2 : ℝ) ^ 16 * (Real.log X) ^ 17 := by
      calc (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹)
          ≤ ∑ r ∈ Icc 1 X, (tau r) ^ 4 * (3 * Real.log X * (r : ℝ)⁻¹) := by
            refine (sum_le_sum fun r hr => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
                (fun r _ _ => mul_nonneg (pow_nonneg (tau_nonneg r) 4) (by positivity)))
            obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
            exact mul_le_mul_of_nonneg_left (BVArithmetic.reciprocal hl hr1 (hrTT.trans hTT_X))
              (pow_nonneg (tau_nonneg r) 4)
        _ = 3 * Real.log X * ∑ r ∈ Icc 1 X, (tau r) ^ 4 * (r : ℝ)⁻¹ := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ 3 * Real.log X * (H X) ^ (2 ^ 4) :=
            mul_le_mul_of_nonneg_left (tau_pow_inv_sum 4 X) (by positivity)
        _ ≤ 3 * Real.log X * (2 * Real.log X) ^ 16 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hpos X) (by unfold H; linarith) 16) (by positivity)
        _ = 3 * (2 : ℝ) ^ 16 * (Real.log X) ^ 17 := by ring
    have hsum_r : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)| ≤
        C_main / ((Real.log X) ^ A * (Real.log X) ^ 3) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm_r).trans ?_)
      rw [← mul_sum]
      have hLA := Real.rpow_pos_of_pos hlog_pos A
      have hpow20 : (Real.log X) ^ (A + 20) =
          (Real.log X) ^ A * (Real.log X) ^ 3 * (Real.log X) ^ 17 := by
        rw [show A + 20 = A + ((3 : ℕ) : ℝ) + ((17 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hlog_pos, Real.rpow_add hlog_pos, Real.rpow_natCast, Real.rpow_natCast]
      calc ((108 * M + 324) / (Real.log X) ^ (A + 20)) *
              (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r.totient : ℝ)⁻¹)
          ≤ ((108 * M + 324) / (Real.log X) ^ (A + 20)) * (3 * (2 : ℝ) ^ 16 * (Real.log X) ^ 17) :=
            mul_le_mul_of_nonneg_left hr_tot (by positivity)
        _ = C_main / ((Real.log X) ^ A * (Real.log X) ^ 3) := by
            dsimp [C_main]; rw [hpow20]; field_simp [hlog_pos.ne', hLA.ne']; ring
    have hLA := Real.rpow_pos_of_pos hlog_pos A
    calc logMainTerm X * |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)|
        ≤ ((X : ℝ) * Real.log X) * (C_main / ((Real.log X) ^ A * (Real.log X) ^ 3)) :=
          mul_le_mul hlogM.2 hsum_r (abs_nonneg _) (by positivity)
      _ = (C_main * scale X A) / (Real.log X) ^ 2 := by
          unfold scale; field_simp [hlog_pos.ne', hLA.ne']; ring
      _ ≤ C_main * scale X A :=
          div_le_self (by dsimp [C_main]; unfold scale; positivity) (one_le_pow₀ hl)
  -- 2. Progression error via quad_lcm_sum_le + tau_pow_minProgErr_cauchy (k := 4)
  have herr_bound : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
      ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
        (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r))| ≤
      (C_cs + (2 : ℝ) ^ 16) * scale X A := by
    let g (q : ℕ) : ℝ := Real.log X * minProgErr X q + (Real.log X) ^ 2
    have hg_nn : ∀ q ∈ Icc 1 Q, 0 ≤ g q := fun q _ =>
      add_nonneg (mul_nonneg hlog_pos.le (minProgErr_nonneg hl q)) (sq_nonneg _)
    have hstep1 : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
          (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r))| ≤
        ∑ q ∈ Icc 1 Q, (tau q) ^ 4 * g q := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun r hr => ?_).trans (quad_lcm_sum_le g hg_nn)
      rw [abs_mul]
      have hlam_le : |selbergLambda T ρ r| ≤
          ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ) := by
        unfold selbergLambda
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
        obtain ⟨hpI, _⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpI
        rw [abs_mul]
        exact mul_le_one₀ (hρ_bd p.1 h1) (abs_nonneg _) (hρ_bd p.2 h2)
      have hd_le : |∑ d ∈ Icc 1 (U * V), gammaUV U V d *
          (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r))| ≤
          ∑ d ∈ Icc 1 (U * V), tau d * g (Nat.lcm d r) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
        obtain ⟨hd1, hdUV⟩ := mem_Icc.mp hd
        obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
        have hq1 : 1 ≤ Nat.lcm d r := Nat.lcm_pos hd1 hr1
        have hqX : Nat.lcm d r ≤ X :=
          ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hdUV hrTT)).trans hQX
        rw [abs_mul]
        exact mul_le_mul (gammaUV_abs_le_tau U V d)
          (weightedProg_approx he hl hq1 hqX) (abs_nonneg _) (tau_nonneg d)
      calc |selbergLambda T ρ r| *
              |∑ d ∈ Icc 1 (U * V), gammaUV U V d *
                (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r))|
          ≤ (∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r), (1 : ℝ)) *
              (∑ d ∈ Icc 1 (U * V), tau d * g (Nat.lcm d r)) :=
            mul_le_mul hlam_le hd_le (abs_nonneg _) (sum_nonneg fun _ _ => zero_le_one)
        _ = ∑ p ∈ (Icc 1 T ×ˢ Icc 1 T).filter (fun p => Nat.lcm p.1 p.2 = r),
              ∑ d ∈ Icc 1 (U * V), tau d * g (Nat.lcm d r) := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => one_mul _
    refine hstep1.trans ?_
    have hsplit_g : (∑ q ∈ Icc 1 Q, (tau q) ^ 4 * g q) =
        Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 4 * minProgErr X q) +
          (Real.log X) ^ 2 * ∑ q ∈ Icc 1 Q, (tau q) ^ 4 := by
      simp only [g, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [hsplit_g]
    have herr1 : Real.log X * (∑ q ∈ Icc 1 Q, (tau q) ^ 4 * minProgErr X q) ≤
        C_cs * scale X A := by
      have hQ_bv : (Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 259 + 8) := by
        dsimp only [Q]
        rwa [show 2 * A + 259 + 8 = 2 * A + 267 by ring]
      have hbv_Q : (∑ q ∈ Icc 1 Q, oddFamily X q) ≤ B_bv * scale X (2 * A + 259) :=
        hbv_X Q hQ_bv
      have hcs := tau_pow_minProgErr_cauchy (k := 4) hl hQX
      have hsum_nn : 0 ≤ ∑ q ∈ Icc 1 Q, (tau q) ^ 4 * minProgErr X q :=
        sum_nonneg fun q _ => mul_nonneg (pow_nonneg (tau_nonneg q) 4) (minProgErr_nonneg hl q)
      have hsq_le : (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 4 * minProgErr X q) ^ 2 ≤
          (C_cs * scale X A) ^ 2 := by
        calc (Real.log X * ∑ q ∈ Icc 1 Q, (tau q) ^ 4 * minProgErr X q) ^ 2
            = (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 4 * minProgErr X q) ^ 2 := by ring
          _ ≤ (Real.log X) ^ 2 * (5 * (2 : ℝ) ^ 256 * (X : ℝ) * (Real.log X) ^ 257 *
                ∑ q ∈ Icc 1 Q, oddFamily X q) := by
              simpa [show 2 ^ (2 * 4) = 256 by norm_num] using
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ (Real.log X) ^ 2 * (5 * (2 : ℝ) ^ 256 * (X : ℝ) * (Real.log X) ^ 257 *
                (B_bv * scale X (2 * A + 259))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbv_Q (by positivity)) (sq_nonneg _)
          _ = (C_cs * scale X A) ^ 2 := by
              dsimp [C_cs]
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              unfold scale
              have hLA := Real.rpow_pos_of_pos hlog_pos A
              have hpow : (Real.log X) ^ (2 * A + 259) =
                  ((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 259 := by
                rw [← Real.rpow_two, ← Real.rpow_mul hlog_pos.le, mul_comm A 2,
                  show 2 * A + 259 = 2 * A + ((259 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_add hlog_pos, Real.rpow_natCast]
              rw [hpow, div_pow]
              field_simp [hlog_pos.ne', hLA.ne']; ring
      have hrhs_nn : 0 ≤ C_cs * scale X A := by dsimp [C_cs]; unfold scale; positivity
      rw [← Real.sqrt_sq (mul_nonneg hlog_pos.le hsum_nn), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_le
    have herr2 : (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 4) ≤
        (2 : ℝ) ^ 16 * scale X A := by
      have hHQ : H Q ≤ 2 * Real.log X :=
        (hmono hQX).trans (by unfold H; linarith)
      calc (Real.log X) ^ 2 * (∑ q ∈ Icc 1 Q, (tau q) ^ 4)
          ≤ (Real.log X) ^ 2 * ((Q : ℝ) * (H Q) ^ 16) :=
            mul_le_mul_of_nonneg_left (tau_pow_sum 4 Q) (sq_nonneg _)
        _ ≤ (Real.log X) ^ 2 * ((Nat.sqrt X : ℝ) * (2 * Real.log X) ^ 16) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by exact_mod_cast hQ_nsqrt) (pow_le_pow_left₀ (hpos Q) hHQ 16)
                (pow_nonneg (hpos Q) 16) (Nat.cast_nonneg _)) (sq_nonneg _)
        _ ≤ (2 : ℝ) ^ 16 * (minorCost X * (Real.log X) ^ 18) := by
            unfold minorCost
            have h16_18 : (Real.log X) ^ 16 ≤ 16 * (Real.log X) ^ 18 := by
              have h1 : (Real.log X) ^ 16 ≤ (Real.log X) ^ 18 := by
                calc (Real.log X) ^ 16 = (Real.log X) ^ 16 * 1 := (mul_one _).symm
                  _ ≤ (Real.log X) ^ 16 * (Real.log X) ^ 2 :=
                      mul_le_mul_of_nonneg_left (one_le_pow₀ hl) (by positivity)
                  _ = (Real.log X) ^ 18 := by ring
              linarith [show (0 : ℝ) ≤ (Real.log X) ^ 18 by positivity]
            have hrew : (Real.log X) ^ 2 * ((Nat.sqrt X : ℝ) * (2 * Real.log X) ^ 16) =
                (2 : ℝ) ^ 16 * ((Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 16) := by ring
            rw [hrew]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (Real.log X) ^ 16
                ≤ (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * (16 * (Real.log X) ^ 18) :=
                  mul_le_mul_of_nonneg_left h16_18 (by positivity)
              _ = (16 * (Nat.sqrt X : ℝ) * (Real.log X) ^ 2) * (Real.log X) ^ 18 := by ring
        _ ≤ (2 : ℝ) ^ 16 * (scale X (A + 18) * (Real.log X) ^ 18) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcost18 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ 16 * scale X A := by
            unfold scale
            have hLA := Real.rpow_pos_of_pos hlog_pos A
            rw [show A + 18 = A + ((18 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_add hlog_pos, Real.rpow_natCast]
            field_simp [hlog_pos.ne', hLA.ne']; ring
    exact (add_le_add herr1 herr2).trans_eq (by ring)
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  calc |(logMainTerm X * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)) +
        (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
            (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r)))|
      ≤ |logMainTerm X * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X (Nat.lcm d r)| +
          |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
              (weightedProg X (Nat.lcm d r) - logMainTerm X * localFactor X (Nat.lcm d r))| :=
        abs_add_le _ _
    _ ≤ C_main * scale X A + (C_cs + (2 : ℝ) ^ 16) * scale X A :=
        add_le_add hmain_bound herr_bound
    _ ≤ (C_main + C_cs + (2 : ℝ) ^ 16 + 1) * scale X A := by linarith only [hs_nn]

/-- Exact algebraic reduction of the pre-sieved moving layers (`e ≥ 1`) into
    short `e = 1` terms, `T_I^{W^+}(X; U, V)`, and the strictly composite-only
    (`2 ≤ m ∧ ¬ m.Prime`) Goldbach kernel `K_{U, V, Y}(m)`. -/
theorem presieved_moving_to_composite_kernel {X Y U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hD1 : 1 ≤ dual X Y) (W : ℕ → ℝ) :
    movingSum X Y (fun n => vonMangoldt n * W (X - n)) =
      (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y),
        vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ)) +
      (-∑ n ∈ Icc 1 (X - 2),
        vonMangoldt n * W (X - n) * muSmall U V (X - n) * Real.log ((X - n : ℕ) : ℝ)) +
      T_I_presieved X U V W +
      ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => 2 ≤ X - n ∧ ¬ (X - n).Prime),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n) := by
  unfold movingSum
  have hI : Icc 1 (dual X Y) = insert 1 (Icc 2 (dual X Y)) := by
    ext e; simp only [mem_Icc, mem_insert]; omega
  rw [hI, sum_insert (by simp)]
  -- Rewrite e = 1 layer as full static e = 1 minus X - n ≤ Y
  have he1 : (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * cell (X - n) 1 Y) =
      (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y),
        vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ)) +
      (-∑ n ∈ Icc 1 (X - 2),
        vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ)) := by
    rw [sum_filter, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold cell weight
    rw [if_pos (one_dvd _), Nat.div_one]
    by_cases hy : Y < X - n
    · rw [if_pos hy, if_neg (not_le.mpr hy)]; ring
    · rw [if_neg hy, if_pos (not_lt.mp hy)]; ring
  -- Rewrite e ≥ 2 sum to range up to X - n for each n
  have he2 : (∑ e ∈ Icc 2 (dual X Y), ∑ n ∈ Icc 1 (X - 2),
      vonMangoldt n * W (X - n) * cell (X - n) e Y) =
      ∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) *
        ∑ e ∈ Icc 2 (X - n), cell (X - n) e Y := by
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    by_cases hn_eq1 : n = 1
    · subst hn_eq1; simp [vonMangoldt_apply_one]
    have hn_ge2 : 2 ≤ n := by omega
    rw [← mul_sum]
    congr 1
    have hcell_zero : ∀ e, ¬ (e ≤ dual X Y ∧ e ≤ X - n) → cell (X - n) e Y = 0 := by
      intro e hnot
      unfold cell
      by_cases hdvd : e ∣ X - n
      · rw [if_pos hdvd]
        by_cases hy : Y < (X - n) / e
        · exfalso; apply hnot
          have hm_pos : 0 < X - n := by omega
          have he_le_m : e ≤ X - n := Nat.le_of_dvd hm_pos hdvd
          have he_le_D : e ≤ dual X Y := by
            unfold dual
            rw [Nat.le_div_iff_mul_le (by omega : 0 < Y + 1)]
            calc e * (Y + 1) ≤ e * ((X - n) / e) := Nat.mul_le_mul_left e hy
              _ = X - n := Nat.mul_div_cancel' hdvd
              _ ≤ X - 2 := by omega
          exact ⟨he_le_D, he_le_m⟩
        · rw [if_neg hy]
      · rw [if_neg hdvd]
    calc (∑ e ∈ Icc 2 (dual X Y), cell (X - n) e Y)
        = ∑ e ∈ Icc 2 (min (dual X Y) (X - n)), cell (X - n) e Y := by
          symm
          apply sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _))
          intro e heI hnot
          simp only [mem_Icc, le_min_iff] at heI hnot
          exact hcell_zero e fun h => hnot ⟨heI.1, h⟩
      _ = ∑ e ∈ Icc 2 (X - n), cell (X - n) e Y := by
          apply sum_subset (Icc_subset_Icc le_rfl (min_le_right _ _))
          intro e heI hnot
          simp only [mem_Icc, le_min_iff] at heI hnot
          exact hcell_zero e fun h => hnot ⟨heI.1, h⟩
  -- Restrict K_UVY sum to composite X - n since K_UVY vanishes on 0, 1, and primes
  have hcomp_eq : (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * K_UVY U V Y (X - n)) =
      ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => 2 ≤ X - n ∧ ¬ (X - n).Prime),
        vonMangoldt n * W (X - n) * K_UVY U V Y (X - n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    rw [mem_filter] at hnot
    obtain ⟨_, hn2⟩ := mem_Icc.mp hn
    by_cases hm2 : 2 ≤ X - n
    · have hpr : (X - n).Prime := by
        by_contra hnp; exact hnot ⟨hn, hm2, hnp⟩
      rw [K_UVY_prime hU hV hpr, mul_zero]
    · have hm01 : X - n = 0 ∨ X - n = 1 := by omega
      rcases hm01 with h0 | h1
      · rw [h0, K_UVY_zero, mul_zero]
      · rw [h1, K_UVY_one, mul_zero]
  rw [he1, he2, ← hcomp_eq]
  unfold T_I_presieved K_UVY
  rw [add_assoc, add_assoc, add_assoc]
  congr 1
  simp only [← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [vaughan_mu_identity U V (X - n)]
  ring

theorem presieved_short_bound {X T M₀ : ℕ} (hl : 1 ≤ Real.log X) (hMX : M₀ ≤ X)
    (ρ : ℕ → ℝ) (hρ : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1) :
    (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ M₀),
      vonMangoldt n * boundedSqPresieve T ρ (X - n) * Real.log ((X - n : ℕ) : ℝ)) ≤
      8 * (M₀ : ℝ) * (Real.log X) ^ 5 := by
  have hW_tau : ∀ m : ℕ, boundedSqPresieve T ρ m ≤ (tau m) ^ 2 := by
    intro m
    unfold boundedSqPresieve
    have h1 : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ u| ≤ tau m := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu => ?_).trans ?_
      · obtain ⟨hd, huT⟩ := mem_filter.mp hu
        exact hρ u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, huT⟩)
      · rw [nsmul_eq_mul, mul_one, tau]
        exact_mod_cast card_le_card (filter_subset _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hpt : ∀ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ M₀),
      vonMangoldt n * boundedSqPresieve T ρ (X - n) * Real.log ((X - n : ℕ) : ℝ) ≤
      (Real.log X) ^ 2 * (tau (X - n)) ^ 2 := by
    intro n hn
    obtain ⟨hI, _⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
    have hm1 : 1 ≤ X - n := by omega
    have hL1 : vonMangoldt n ≤ Real.log X :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
    have hL2 : Real.log ((X - n : ℕ) : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast Nat.sub_le X n)
    have hL2_nn : 0 ≤ Real.log ((X - n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    calc vonMangoldt n * boundedSqPresieve T ρ (X - n) * Real.log ((X - n : ℕ) : ℝ)
        ≤ Real.log X * (tau (X - n)) ^ 2 * Real.log X :=
          mul_le_mul (mul_le_mul hL1 (hW_tau (X - n)) (sq_nonneg _) (by linarith))
            hL2 hL2_nn (by positivity)
      _ = (Real.log X) ^ 2 * (tau (X - n)) ^ 2 := by ring
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  have himg_le : (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ M₀), (tau (X - n)) ^ 2) ≤
      ∑ m ∈ Icc 1 M₀, (tau m) ^ 2 := by
    let S := (Icc 1 (X - 2)).filter (fun n => X - n ≤ M₀)
    have hinj : Set.InjOn (fun n => X - n) S := by
      intro a ha b hb h; dsimp at h
      have := (mem_Icc.mp (mem_filter.mp ha).1).2
      have := (mem_Icc.mp (mem_filter.mp hb).1).2
      omega
    calc (∑ n ∈ S, (tau (X - n)) ^ 2)
        = ∑ m ∈ S.image (fun n => X - n), (tau m) ^ 2 :=
          (sum_image (f := fun m => (tau m) ^ 2) hinj).symm
      _ ≤ ∑ m ∈ Icc 1 M₀, (tau m) ^ 2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro m hm
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
          obtain ⟨hI, hle⟩ := mem_filter.mp hn
          obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
          exact mem_Icc.mpr ⟨by omega, hle⟩
  have hHM : H M₀ ≤ 2 * Real.log X := (hmono hMX).trans (by unfold H; linarith)
  calc (Real.log X) ^ 2 * (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ M₀), (tau (X - n)) ^ 2)
      ≤ (Real.log X) ^ 2 * ((M₀ : ℝ) * (H M₀) ^ 3) :=
        mul_le_mul_of_nonneg_left (himg_le.trans (VaughanDivisors.square M₀)) (sq_nonneg _)
    _ ≤ (Real.log X) ^ 2 * ((M₀ : ℝ) * (2 * Real.log X) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos M₀) hHM 3) (Nat.cast_nonneg _))
          (sq_nonneg _)
    _ = 8 * (M₀ : ℝ) * (Real.log X) ^ 5 := by ring

def asymCutU (X : ℕ) (α_U : ℝ) : ℕ := ⌊(X : ℝ) ^ α_U⌋₊

def asymYDelta (X : ℕ) (δ A : ℝ) : ℕ := yDeltaGen X δ (4 * A + 270)

def asymCutV (X : ℕ) (δ α_U A : ℝ) : ℕ := asymYDelta X δ A / max 1 (asymCutU X α_U)

/-- Complete unconditional ZFC proof of the bounded-mass composite-only Goldbach
    representation (`Paper 7`, Theorem 1.4(iv), `eq:composite-only-RX`) across the
    ENTIRE range `0 < δ < 1/4` and `0 < α_U < 1/2 - 2δ`. -/
theorem composite_only_RX_unconditional {δ α_U A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ ρ : ℕ → ℕ → ℝ,
        (let T := presieveCut X δ
         ρ X 1 = 1 ∧
         (∀ u, ¬ Squarefree u → ρ X u = 0) ∧
         (∀ u, ¬ Nat.Coprime u X → ρ X u = 0) ∧
         (∀ u ∈ Icc 1 T, |ρ X u| ≤ 1)) →
        let W := boundedSqPresieve (presieveCut X δ) (ρ X)
        let Y := asymYDelta X δ A
        let U := asymCutU X α_U
        let V := asymCutV X δ α_U A
        |R X - ((X : ℝ) * singular X +
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => 2 ≤ X - n ∧ ¬ (X - n).Prime),
            vonMangoldt n * W (X - n) * K_UVY U V Y (X - n))| ≤ K * scale X A := by
  let η : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨K₁, hK₁, hS1⟩ := S1Presieved_unconditional_gen hδ0 hδ1 ha (B₁ := 4 * A + 270) (by linarith)
  obtain ⟨K₂, hK₂, hTI⟩ := presieved_typeI_annihilation hη ha
  refine ⟨K₁ + K₂ + 28, by positivity, ?_⟩
  have hT_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hVT_lo : ∀ᶠ X : ℕ in atTop,
      root X η ≤ (((asymCutV X δ α_U A / (presieveCut X δ * presieveCut X δ)) : ℕ) : ℝ) := by
    have hr_big := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [margin (4 * A + 270) (η / 2) (by positivity), hr_big, hT_ge2, hU_ge2,
      eventually_ge_atTop 2] with X hm hr4 hT2 hU2 hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    let T := presieveCut X δ
    let U := asymCutU X α_U
    let Y := asymYDelta X δ A
    have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
    have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    have hmaxU : max 1 U = U := max_eq_right hU1
    have hdiv_eq : asymCutV X δ α_U A / (T * T) = Y / (U * (T * T)) := by
      unfold asymCutV; rw [hmaxU, Nat.div_div_eq_div_mul]
    rw [hdiv_eq]
    have hUTT_pos : 0 < U * (T * T) := Nat.mul_pos hU1 (Nat.mul_pos hT1 hT1)
    have hUTT_le : ((U * (T * T) : ℕ) : ℝ) ≤ (X : ℝ) ^ (α_U + δ) := by
      push_cast
      have hTT : (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ δ := by
        calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
              mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
                (by positivity) (by positivity)
          _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
      calc (U : ℝ) * ((T : ℝ) * (T : ℝ))
          ≤ (X : ℝ) ^ α_U * (X : ℝ) ^ δ :=
            mul_le_mul (Nat.floor_le (by positivity)) hTT (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + δ) := (Real.rpow_add hXp α_U δ).symm
    have hr_ge1 : 1 ≤ root X η := Real.one_le_rpow h1.le hη.le
    have hY_ge : 2 * ((root X η + 1) * ((U * (T * T) : ℕ) : ℝ)) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
      have h2r : 2 * (root X η + 1) ≤ 4 * root X η := by linarith
      calc 2 * ((root X η + 1) * ((U * (T * T) : ℕ) : ℝ)) * (Real.log X) ^ (4 * A + 270)
          = (2 * (root X η + 1)) * ((U * (T * T) : ℕ) : ℝ) * (Real.log X) ^ (4 * A + 270) := by ring
        _ ≤ (4 * root X η) * (X : ℝ) ^ (α_U + δ) * (root X (η / 2) / 2) := by
            refine mul_le_mul (mul_le_mul h2r hUTT_le (Nat.cast_nonneg _) (by unfold root; positivity))
              hm (by positivity) (by unfold root; positivity)
        _ = 2 * (root X η * (X : ℝ) ^ (α_U + δ) * root X (η / 2)) := by ring
        _ ≤ root X (η / 2) * (root X η * (X : ℝ) ^ (α_U + δ) * root X (η / 2)) :=
            mul_le_mul_of_nonneg_right (by dsimp [root] at hr4 ⊢; linarith) (by unfold root; positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            have heq : (X : ℝ) ^ (η / 2) * ((X : ℝ) ^ η * (X : ℝ) ^ (α_U + δ) * (X : ℝ) ^ (η / 2)) =
                (X : ℝ) ^ (η / 2 + η + (α_U + δ) + η / 2) := by
              rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]; ring_nf
            rw [heq]; congr 1; unfold η; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 270))
    have hUTT_ge1 : (1 : ℝ) ≤ ((U * (T * T) : ℕ) : ℝ) := by exact_mod_cast hUTT_pos
    have hY_mul : (⌊root X η⌋₊ + 1 : ℕ) * (U * (T * T)) ≤ Y := by
      have hcast : (((⌊root X η⌋₊ + 1) * (U * (T * T)) : ℕ) : ℝ) ≤ (Y : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hfl_r : (⌊root X η⌋₊ : ℝ) ≤ root X η := Nat.floor_le (by unfold root; positivity)
        have hprod1 : ((⌊root X η⌋₊ : ℝ) + 1) * ((U * (T * T) : ℕ) : ℝ) ≤
            (root X η + 1) * ((U * (T * T) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hfl_r]) (by positivity)
        have hprod2 : 2 * ((root X η + 1) * ((U * (T * T) : ℕ) : ℝ)) ≤ (Y : ℝ) + 1 := by
          change _ ≤ (⌊(X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 270)⌋₊ : ℝ) + 1
          linarith only [hY_ge, hfl]
        have hge2 : (1 : ℝ) ≤ (root X η + 1) * ((U * (T * T) : ℕ) : ℝ) := by
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ (root X η + 1) * ((U * (T * T) : ℕ) : ℝ) :=
                mul_le_mul (by linarith only [hr_ge1]) hUTT_ge1 zero_le_one (by linarith only [hr_ge1])
        linarith only [hprod1, hprod2, hge2]
      exact_mod_cast hcast
    have hdiv_nat : ⌊root X η⌋₊ + 1 ≤ Y / (U * (T * T)) :=
      (Nat.le_div_iff_mul_le hUTT_pos).mpr hY_mul
    calc root X η ≤ (⌊root X η⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      _ ≤ ((Y / (U * (T * T)) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
  have hY_short_sc : ∀ᶠ X : ℕ in atTop,
      ((asymYDelta X δ A : ℕ) : ℝ) * (Real.log X) ^ 5 ≤ scale X A := by
    have hexp : 0 < 1 / 2 + δ := by linarith
    filter_upwards [margin (5 * A + 275) (1 / 2 + δ) hexp, eventually_ge_atTop 3] with X hm hx
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
    have hl := Real.log_pos h1
    have hLA := Real.rpow_pos_of_pos hl A
    have hLB := Real.rpow_pos_of_pos hl (4 * A + 270)
    have hl1 : 1 ≤ Real.log X := by
      have h3 : (Real.exp 1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact (Real.log_exp 1).symm.le.trans
        (Real.log_le_log (Real.exp_pos 1) (h3.trans (by exact_mod_cast hx)))
    have hY_le : ((asymYDelta X δ A : ℕ) : ℝ) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 270) := Nat.floor_le (by positivity)
    calc ((asymYDelta X δ A : ℕ) : ℝ) * (Real.log X) ^ 5
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 270)) * (Real.log X) ^ 5 :=
          mul_le_mul_of_nonneg_right hY_le (by positivity)
      _ ≤ (X : ℝ) / (Real.log X) ^ A := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hLB hLA]
          have hpow : (Real.log X) ^ 5 * (Real.log X) ^ A = (Real.log X) ^ (A + 5) := by
            rw [← Real.rpow_natCast (Real.log X) 5, ← Real.rpow_add hl]; congr 1; push_cast; ring
          have h5 : (X : ℝ) ^ (1 / 2 - δ) * ((Real.log X) ^ 5 * (Real.log X) ^ A) ≤
              (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 275) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)) (by positivity)
          have h6 : (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 275) ≤ (X : ℝ) := by
            calc (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ (5 * A + 275)
                ≤ (X : ℝ) ^ (1 / 2 - δ) * (root X (1 / 2 + δ) / 2) :=
                  mul_le_mul_of_nonneg_left hm (by positivity)
              _ ≤ (X : ℝ) ^ (1 / 2 - δ) * root X (1 / 2 + δ) :=
                  mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two)
                    (by positivity)
              _ = (X : ℝ) := by
                  unfold root
                  rw [← Real.rpow_add hXp, show 1 / 2 - δ + (1 / 2 + δ) = 1 by ring, Real.rpow_one]
          calc (X : ℝ) ^ (1 / 2 - δ) * (Real.log X) ^ 5 * (Real.log X) ^ A
              = (X : ℝ) ^ (1 / 2 - δ) * ((Real.log X) ^ 5 * (Real.log X) ^ A) := by ring
            _ ≤ (X : ℝ) * 1 := (h5.trans h6).trans_eq (mul_one _).symm
            _ ≤ (X : ℝ) * (Real.log X) ^ (4 * A + 270) :=
                mul_le_mul_of_nonneg_left (Real.one_le_rpow hl1 (by linarith)) hXp.le
      _ = scale X A := rfl
  filter_upwards [hS1, hTI, hT_ge2, hU_ge2, hVT_lo, hY_short_sc, absorb A]
    with X hS1_X hTI_X hT2 hU2 hVT hY_sc hxA he ρ hρ
  obtain ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩ := hρ
  obtain ⟨h9, hl, hcost⟩ := hxA
  have hlog_pos : 0 < Real.log X := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let T := presieveCut X δ
  let Y := asymYDelta X δ A
  let U := asymCutU X α_U
  let V := asymCutV X δ α_U A
  let W := boundedSqPresieve T (ρ X)
  have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hmaxU : max 1 U = U := max_eq_right hU1
  have hVT_ge1 : 1 ≤ V / (T * T) := by
    have : (1 : ℝ) ≤ ((V / (T * T) : ℕ) : ℝ) :=
      (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) hη.le).trans hVT
    exact_mod_cast this
  have hV1 : 1 ≤ V := hVT_ge1.trans (Nat.div_le_self V (T * T))
  have hUV_le_Y : U * V ≤ Y := by
    unfold V asymCutV; rw [hmaxU]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_le_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_le_Y
  have hT_sq_X : T ^ 2 ≤ X := by
    rw [sq]
    have hTT_r : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast
      calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
        _ ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hTT_r
  have hY_sqrt : Y ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have h1 : (Y : ℝ) ≤ Real.sqrt X := by
      refine (Nat.floor_le (by positivity)).trans ?_
      refine (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith))).trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
    have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hYX : Y ≤ X := hY_sqrt.trans (Nat.sqrt_le_self X)
  have hD1 : 1 ≤ dual X Y := by
    unfold dual
    have hsq_lt : Nat.sqrt X + 1 ≤ X - 2 := by
      have hsq2 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      by_cases hs3 : 3 ≤ Nat.sqrt X
      · have h3s : 3 * Nat.sqrt X ≤ Nat.sqrt X * Nat.sqrt X := Nat.mul_le_mul_right _ hs3
        omega
      · omega
    exact Nat.div_pos (by omega) (by omega)
  have hQ_hi : ((U * V * (T * T) : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 267) := by
    have hTT_r : ((T * T : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
      push_cast
      calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
    have hle_Y : ((U * V * (T * T) : ℕ) : ℝ) ≤ (Y : ℝ) * ((T * T : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hUV_le_Y) (by positivity)
    refine hle_Y.trans ?_
    calc (Y : ℝ) * ((T * T : ℕ) : ℝ)
        ≤ ((X : ℝ) ^ (1 / 2 - δ) / (Real.log X) ^ (4 * A + 270)) * (X : ℝ) ^ δ :=
          mul_le_mul (Nat.floor_le (by positivity)) hTT_r (Nat.cast_nonneg _) (by positivity)
      _ = Real.sqrt X / (Real.log X) ^ (4 * A + 270) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hXp, show 1 / 2 - δ + δ = 1 / 2 by ring,
            ← Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 267) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hlog_pos _)
            (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  -- 1. PresievedFormula.formula: |S1Presieved + movingSum - R X| ≤ 9√X(log X)^2 ≤ scale X A
  have hρ_pr : ∀ p : ℕ, p.Prime → p ≤ T → |ρ X p| ≤ 1 := fun p hp hpT =>
    hρ_bd p (mem_Icc.mpr ⟨hp.pos, hpT⟩)
  have hform : |(S1Presieved X Y W + movingSum X Y (fun n => vonMangoldt n * W (X - n))) - R X| ≤
      scale X A := by
    refine (PresievedFormula.formula X T Y hT1 hT_sq_X (ρ X) hρ1 hρ_sf hρ_pr).trans ?_
    refine le_trans ?_ hcost
    unfold minorCost
    have hnn : 0 ≤ (Nat.sqrt X : ℝ) * (Real.log X) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith only [hnn]
  -- 2. Short e = 1 cut discrepancy (X - n ≤ Y) ≤ 8 * scale X A
  have hshort_Y : |∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y),
      vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ)| ≤
      8 * scale X A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ Y),
        |vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ)| ≤
        vonMangoldt n * W (X - n) * Real.log ((X - n : ℕ) : ℝ) := by
      intro n hn
      obtain ⟨hI, _⟩ := mem_filter.mp hn
      have hm1 : 1 ≤ X - n := by have := (mem_Icc.mp hI).2; omega
      have hlog_nn := Real.log_nonneg (show (1 : ℝ) ≤ ((X - n : ℕ) : ℝ) by exact_mod_cast hm1)
      have hmu : |(moebius (X - n) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hW_nn : 0 ≤ W (X - n) := sq_nonneg _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg hW_nn, abs_of_nonneg hlog_nn]
      calc vonMangoldt n * W (X - n) * |(moebius (X - n) : ℝ)| * Real.log ((X - n : ℕ) : ℝ)
          ≤ vonMangoldt n * W (X - n) * 1 * Real.log ((X - n : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmu (mul_nonneg vonMangoldt_nonneg hW_nn)) hlog_nn
        _ = _ := by ring
    refine (sum_le_sum hpt).trans ?_
    refine (presieved_short_bound hl hYX (ρ X) hρ_bd).trans ?_
    calc 8 * (Y : ℝ) * (Real.log X) ^ 5 = 8 * ((Y : ℝ) * (Real.log X) ^ 5) := by ring
      _ ≤ 8 * scale X A := mul_le_mul_of_nonneg_left hY_sc (by norm_num)
  -- 3. muSmall U V (X - n) piece ≤ 16 * scale X A
  have hshort_UV : |-∑ n ∈ Icc 1 (X - 2),
      vonMangoldt n * W (X - n) * muSmall U V (X - n) * Real.log ((X - n : ℕ) : ℝ)| ≤
      16 * scale X A := by
    rw [abs_neg]
    have hone : ∀ W₀ : ℕ, W₀ ≤ Y →
        |∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * W (X - n) * smallMu W₀ (X - n) * Real.log ((X - n : ℕ) : ℝ)| ≤
          8 * scale X A := by
      intro W₀ hWY
      have heq_f : (∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * W (X - n) * smallMu W₀ (X - n) * Real.log ((X - n : ℕ) : ℝ)) =
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ W₀),
            vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ => ?_
        unfold smallMu; rw [VaughanIdentity.low_apply]
        split_ifs <;> simp [intCoe_apply]
      rw [heq_f]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ n ∈ (Icc 1 (X - 2)).filter (fun n => X - n ≤ W₀),
          |vonMangoldt n * W (X - n) * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ)| ≤
          vonMangoldt n * W (X - n) * Real.log ((X - n : ℕ) : ℝ) := by
        intro n hn
        obtain ⟨hI, _⟩ := mem_filter.mp hn
        have hm1 : 1 ≤ X - n := by have := (mem_Icc.mp hI).2; omega
        have hlog_nn := Real.log_nonneg (show (1 : ℝ) ≤ ((X - n : ℕ) : ℝ) by exact_mod_cast hm1)
        have hmu : |(moebius (X - n) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        have hW_nn : 0 ≤ W (X - n) := sq_nonneg _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
          abs_of_nonneg hW_nn, abs_of_nonneg hlog_nn]
        calc vonMangoldt n * W (X - n) * |(moebius (X - n) : ℝ)| * Real.log ((X - n : ℕ) : ℝ)
            ≤ vonMangoldt n * W (X - n) * 1 * Real.log ((X - n : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmu (mul_nonneg vonMangoldt_nonneg hW_nn)) hlog_nn
          _ = _ := by ring
      refine (sum_le_sum hpt).trans ?_
      refine (presieved_short_bound hl (hWY.trans hYX) (ρ X) hρ_bd).trans ?_
      have hW_r : (W₀ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hWY
      calc 8 * (W₀ : ℝ) * (Real.log X) ^ 5 ≤ 8 * ((Y : ℝ) * (Real.log X) ^ 5) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hW_r (pow_nonneg hlog_pos.le 5)) (by norm_num)
        _ ≤ 8 * scale X A := mul_le_mul_of_nonneg_left hY_sc (by norm_num)
    unfold muSmall
    have hsplit_sm : (∑ n ∈ Icc 1 (X - 2),
        vonMangoldt n * W (X - n) * (smallMu U (X - n) + smallMu V (X - n)) *
          Real.log ((X - n : ℕ) : ℝ)) =
        (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * smallMu U (X - n) *
          Real.log ((X - n : ℕ) : ℝ)) +
        (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * W (X - n) * smallMu V (X - n) *
          Real.log ((X - n : ℕ) : ℝ)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [hsplit_sm]
    exact (abs_add_le _ _).trans ((add_le_add (hone U hU_le_Y) (hone V hV_le_Y)).trans_eq (by ring))
  -- 4. Assemble S1 + T_I + short bounds + presieved_moving_to_composite_kernel
  have hS1_call : |S1Presieved X Y W - (X : ℝ) * singular X| ≤ K₁ * scale X A :=
    hS1_X he ρ ⟨hρ1, hρ_sf, hρ_cop, hρ_bd⟩
  have hTI_call : |T_I_presieved X U V W| ≤ K₂ * scale X A :=
    hTI_X he T U V (ρ X) hT1 hU1 hV1 hVT hQ_hi hρ_sf hρ_cop hρ_bd
  have hmov_eq := presieved_moving_to_composite_kernel hU1 hV1 hD1 W
  rw [hmov_eq] at hform
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  change |R X - ((X : ℝ) * singular X +
    ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => 2 ≤ X - n ∧ ¬ (X - n).Prime),
      vonMangoldt n * W (X - n) * K_UVY U V Y (X - n))| ≤ (K₁ + K₂ + 28) * scale X A
  rw [abs_le]
  obtain ⟨hf1, hf2⟩ := abs_le.mp hform
  obtain ⟨hs1, hs2⟩ := abs_le.mp hS1_call
  obtain ⟨ht1, ht2⟩ := abs_le.mp hTI_call
  obtain ⟨hy1, hy2⟩ := abs_le.mp hshort_Y
  obtain ⟨huv1, huv2⟩ := abs_le.mp hshort_UV
  constructor <;> linarith

end

#print axioms tau_nonneg
#print axioms tau_pow_inv_sum
#print axioms tau_pow_sum
#print axioms tau_pow_minProgErr_cauchy
#print axioms quotient_any_eta
#print axioms at_scale_any_eta
#print axioms exceptional_scaled_any_eta
#print axioms plain_uniform_any_eta
#print axioms presieve_divisor_expansion
#print axioms selbergLambda_one
#print axioms squarefree_lcm_of_squarefree
#print axioms selbergLambda_zero_of_not_squarefree
#print axioms selbergLambda_zero_of_not_coprime
#print axioms selbergLambda_abs_le_tau_sq
#print axioms presieve_rough_eq_one
#print axioms lcm_linear_value
#print axioms localFactor_linear
#print axioms higher_zero_annihilation
#print axioms S1Presieved_fubini
#print axioms prog_one_approx
#print axioms triple_lcm_sum_le
#print axioms S1Presieved_unconditional_gen
#print axioms theorem14ii_S1_unconditional
#print axioms theorem14iii_finite_mass
#print axioms even_omega_gzero_exact
#print axioms cell_one_split
#print axioms presieved_gzero_identity
#print axioms theorem14iii_gzero_lower
#print axioms K_UVY_zero
#print axioms K_UVY_one
#print axioms K_UVY_prime
#print axioms K_UVY_semiprime
#print axioms lcm_mul_divisors_squarefree
#print axioms lcm_quad_squarefree
#print axioms localFactor_quad_squarefree
#print axioms inv_sq_tail_le
#print axioms quad_lcm_sum_le
#print axioms T_I_presieved_fubini
#print axioms presieved_gammaUV_local_identity
#print axioms presieved_typeI_annihilation
#print axioms presieved_moving_to_composite_kernel
#print axioms presieved_short_bound
#print axioms composite_only_RX_unconditional
end GoldbachZfcReduction.Paper7PresievedKernel

