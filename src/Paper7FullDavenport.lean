import Paper7FullSiegelWalfisz
import Paper7VaughanMu
import MobiusInputs
import ShiftDavenport

/- Paper 7 Tail Clearance, Module 2 (`Paper7FullDavenport.lean`):
   Complete unconditional ZFC proof of Davenport's 1937 Moebius exponential-sum theorem:
   `sup_{α ∈ ℝ} |∑_{n ≤ x} μ(n) e(n α)| ≪_A x / (log x)^A` (`unconditional_mobius_logarithmic`
   and `unconditional_davenport : Paper7Joint.Davenport`), together with its immediate
   unconditional ZFC corollaries in Paper 7:
   - `unconditional_prefix_mobius : Paper7Davenport.PrefixBound`
   - `unconditional_dyadic_S21_variance` (`Paper 7`, Theorem 1.5(i) global dyadic `L^2` bound)
   - `unconditional_power_collar_almost_all` (`Paper 7`, Theorem 1.1(ii) almost-all asymptotic)
   - `unconditional_shift_spectrum` (`ShiftDavenport.spectrum` unconditionally). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace GoldbachZfcReduction.Paper7FullDavenport
noncomputable section
open Finset Filter Real ArithmeticFunction DirichletCharacter
open UniformTransfer ReflectionWave Paper7Davenport Paper7Joint
open Paper7FullSiegelWalfisz Paper7VaughanMu VaughanIdentity VaughanDivisors DivisorTail
open scoped Classical ComplexConjugate ArithmeticFunction

/- ### 1. Distance to Nearest Integer, Trigonometric Phase Bounds & Geometric Sums -/

def nearInt (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

def distInt (x : ℝ) : ℝ := |x - (nearInt x : ℝ)|

def geomBound (L₀ θ : ℝ) : ℝ :=
  if 0 < distInt θ then min L₀ (1 / (2 * distInt θ)) else L₀

theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  unfold distInt nearInt
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

theorem distInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| := by
  by_cases hz : z = nearInt x
  · subst hz; rfl
  · have hdiff1 : (1 : ℤ) ≤ |nearInt x - z| :=
      Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hz))
    have hdiffR : (1 : ℝ) ≤ |(nearInt x : ℝ) - (z : ℝ)| := by
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|nearInt x - z| : ℤ) : ℝ) := by exact_mod_cast hdiff1
      simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using hcast
    have htri : |(nearInt x : ℝ) - (z : ℝ)| ≤ distInt x + |x - (z : ℝ)| := by
      unfold distInt
      rw [abs_sub_comm x (nearInt x : ℝ)]
      exact abs_sub_le (nearInt x : ℝ) x (z : ℝ)
    have hhalf := distInt_le_half x
    linarith

theorem distInt_reverse_triangle (r δ : ℝ) : distInt r - |δ| ≤ distInt (r + δ) := by
  have hmin := distInt_le_abs_sub_int r (nearInt (r + δ))
  have htri : |r - (nearInt (r + δ) : ℝ)| ≤ |(r + δ) - (nearInt (r + δ) : ℝ)| + |δ| := by
    have h1 := abs_sub_le r (r + δ) (nearInt (r + δ) : ℝ)
    have h2 : |r - (r + δ)| = |δ| := by rw [show r - (r + δ) = -δ by ring, abs_neg]
    rw [h2] at h1
    linarith
  unfold distInt at *
  linarith

theorem geomBound_nonneg {L₀ : ℝ} (hL : 0 ≤ L₀) (θ : ℝ) : 0 ≤ geomBound L₀ θ := by
  unfold geomBound
  split_ifs with h
  · exact le_min hL (by positivity)
  · exact hL

theorem geomBound_le_left {L₀ : ℝ} (θ : ℝ) : geomBound L₀ θ ≤ L₀ := by
  unfold geomBound
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem phase_zero : phase 0 = 1 := by
  simp [phase]

theorem phase_int (z : ℤ) : phase (z : ℝ) = 1 := by
  unfold phase
  rw [show ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I =
    (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

theorem phase_add_int (x : ℝ) (z : ℤ) : phase (x + (z : ℝ)) = phase x := by
  rw [← ReflectionWave.add, phase_int, mul_one]

theorem phase_sub_int (x : ℝ) (z : ℤ) : phase (x - (z : ℝ)) = phase x := by
  have h := phase_add_int x (-z)
  simpa [sub_eq_add_neg] using h

theorem norm_phase_sub_one_eq (x : ℝ) :
    ‖phase x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  let u : ℝ := Real.pi * x
  let z : ℂ := Complex.exp ((u : ℂ) * Complex.I)
  have hu : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I u
  have hzz : phase x = z * z := by
    unfold phase z u
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hzc : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hdiff : z - conj z = ((2 * Real.sin u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.conj_re, sub_self, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add,
        show z.im = Real.sin u from Complex.exp_ofReal_mul_I_im u,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  calc ‖phase x - 1‖
      = ‖z * z - z * conj z‖ := by rw [hzz, hzc]
    _ = ‖z * (z - conj z)‖ := by rw [mul_sub]
    _ = ‖z‖ * ‖z - conj z‖ := norm_mul _ _
    _ = ‖((2 * Real.sin u : ℝ) : ℂ) * Complex.I‖ := by rw [hu, one_mul, hdiff]
    _ = 2 * |Real.sin (Real.pi * x)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem norm_phase_sub_one_le (x : ℝ) : ‖phase x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_phase_sub_one_eq]
  have hs : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  linarith

theorem four_distInt_le_norm_phase_sub_one (θ : ℝ) :
    4 * distInt θ ≤ ‖phase θ - 1‖ := by
  let δ : ℝ := θ - (nearInt θ : ℝ)
  have hph : phase θ = phase δ := by
    unfold δ
    rw [phase_sub_int]
  have hd : |δ| = distInt θ := rfl
  have hle : |δ| ≤ 1 / 2 := by rw [hd]; exact distInt_le_half θ
  rw [hph, norm_phase_sub_one_eq]
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    rcases le_or_lt 0 δ with h0 | h0
    · rw [abs_of_nonneg h0]
      have hδ : δ ≤ 1 / 2 := by rwa [abs_of_nonneg h0] at hle
      have hsin_nn : 0 ≤ Real.sin (Real.pi * δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
          (mul_le_of_le_one_right Real.pi_pos.le (hδ.trans (by norm_num)))
      exact abs_of_nonneg hsin_nn
    · have hnd : -δ ≤ 1 / 2 := by rwa [abs_of_neg h0] at hle
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-δ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith only [h0]))
          (mul_le_of_le_one_right Real.pi_pos.le (hnd.trans (by norm_num)))
      have hneg_sin : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hneg_sin, abs_neg, abs_of_nonneg hsin_nn, abs_of_neg h0]
  rw [hsin_abs, hd]
  have hchord : 2 * |δ| ≤ Real.sin ((Real.pi / 2) * (2 * |δ|)) :=
    Real.le_sin_mul (by positivity) (by linarith)
  rw [show (Real.pi / 2) * (2 * |δ|) = Real.pi * |δ| by ring, hd] at hchord
  linarith

theorem phase_nsmul (k : ℕ) (θ : ℝ) : phase ((k : ℝ) * θ) = (phase θ) ^ k := by
  induction k with
  | zero => simp [phase_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← ReflectionWave.add, ih, pow_succ]

theorem geom_phase_Icc_bound {A B : ℕ} {L₀ : ℝ} (hL : ((B + 1 - A : ℕ) : ℝ) ≤ L₀) (θ : ℝ) :
    ‖∑ m ∈ Icc A B, phase ((m : ℝ) * θ)‖ ≤ geomBound L₀ θ := by
  have hcard : ((Icc A B).card : ℝ) ≤ L₀ := by
    simpa [Nat.card_Icc] using hL
  have htriv : ‖∑ m ∈ Icc A B, phase ((m : ℝ) * θ)‖ ≤ L₀ := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ m ∈ Icc A B, ‖phase ((m : ℝ) * θ)‖)
        = ∑ _m ∈ Icc A B, (1 : ℝ) := sum_congr rfl fun m _ => ReflectionWave.modulus _
      _ = ((Icc A B).card : ℝ) := by simp
      _ ≤ L₀ := hcard
  unfold geomBound
  split_ifs with hpos
  · refine le_min htriv ?_
    by_cases hAB : A ≤ B
    · let K : ℕ := B - A + 1
      have hbij : (∑ m ∈ Icc A B, phase ((m : ℝ) * θ)) =
          phase ((A : ℝ) * θ) * ∑ j ∈ range K, (phase θ) ^ j := by
        rw [mul_sum]
        refine sum_bij' (fun m _ => m - A) (fun j _ => A + j) ?_ ?_ ?_ ?_ ?_
        · intro m hm; dsimp only
          obtain ⟨h1, h2⟩ := mem_Icc.mp hm
          exact mem_range.mpr (by unfold K; omega)
        · intro j hj; dsimp only
          have hjK := mem_range.mp hj
          exact mem_Icc.mpr ⟨by omega, by unfold K at hjK; omega⟩
        · intro m hm; dsimp only
          have h1 := (mem_Icc.mp hm).1; omega
        · intro j _; dsimp only; omega
        · intro m hm
          dsimp only
          have h1 := (mem_Icc.mp hm).1
          rw [← phase_nsmul (m - A) θ, ReflectionWave.add]
          congr 1
          have hmA : (A : ℝ) + ((m - A : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.add_sub_of_le h1
          rw [← hmA]; ring
      rw [hbij, norm_mul, ReflectionWave.modulus, one_mul]
      have hgeom : ‖∑ j ∈ range K, (phase θ) ^ j‖ * ‖phase θ - 1‖ ≤ 2 := by
        rw [← norm_mul, geom_sum_mul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, ReflectionWave.modulus, one_pow, norm_one]
        norm_num
      have h4 := four_distInt_le_norm_phase_sub_one θ
      have hmul := (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans hgeom
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [Icc_eq_empty hAB, sum_empty, norm_zero]
      positivity
  · exact htriv

/- ### 2. Dirichlet Rational Approximation & Linear Vinogradov Sum -/

theorem dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → ℕ := fun j => ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α)⌋₊
  have hmaps : ∀ j ∈ range (Q + 1), f j ∈ range Q := by
    intro j _
    rw [mem_range]
    have hf0 : 0 ≤ Int.fract ((j : ℝ) * α) := Int.fract_nonneg _
    have hf1 : Int.fract ((j : ℝ) * α) < 1 := Int.fract_lt_one _
    have hmul_lt : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (Q : ℝ) := by nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hmul_lt
  have hcard_lt : (range Q).card < (range (Q + 1)).card := by simp
  obtain ⟨j₁, hj₁, j₂, hj₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hwlog : ∃ u v : ℕ, u < v ∧ v ≤ Q ∧ f u = f v := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j₁, j₂, hlt, Nat.le_of_lt_succ (mem_range.mp hj₂), hfeq⟩
    · exact ⟨j₂, j₁, hgt, Nat.le_of_lt_succ (mem_range.mp hj₁), hfeq.symm⟩
  obtain ⟨u, v, huv, hvQ, hfv⟩ := hwlog
  let q₀ : ℕ := v - u
  have hq₀1 : 1 ≤ q₀ := by unfold q₀; omega
  have hq₀Q : q₀ ≤ Q := by unfold q₀; omega
  have hq₀_pos : (0 : ℝ) < q₀ := by exact_mod_cast hq₀1
  let p₀ : ℤ := ⌊(v : ℝ) * α⌋ - ⌊(u : ℝ) * α⌋
  have hfract_diff : |(q₀ : ℝ) * α - (p₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hu_nn : 0 ≤ (Q : ℝ) * Int.fract ((u : ℝ) * α) :=
      mul_nonneg hQ_pos.le (Int.fract_nonneg _)
    have hv_nn : 0 ≤ (Q : ℝ) * Int.fract ((v : ℝ) * α) :=
      mul_nonneg hQ_pos.le (Int.fract_nonneg _)
    have hu_lo : (f u : ℝ) ≤ (Q : ℝ) * Int.fract ((u : ℝ) * α) := Nat.floor_le hu_nn
    have hu_hi : (Q : ℝ) * Int.fract ((u : ℝ) * α) < (f u : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv_lo : (f v : ℝ) ≤ (Q : ℝ) * Int.fract ((v : ℝ) * α) := Nat.floor_le hv_nn
    have hv_hi : (Q : ℝ) * Int.fract ((v : ℝ) * α) < (f v : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfv] at hu_lo hu_hi
    have hmul_abs : |(Q : ℝ) * (Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hid : (q₀ : ℝ) * α - (p₀ : ℝ) =
        Int.fract ((v : ℝ) * α) - Int.fract ((u : ℝ) * α) := by
      have hv_cast : (q₀ : ℝ) = (v : ℝ) - (u : ℝ) := by
        unfold q₀; exact Nat.cast_sub huv.le
      unfold p₀ Int.fract
      rw [hv_cast]
      push_cast
      ring
    rw [hid, le_div_iff₀ hQ_pos, mul_comm]
    rwa [abs_mul, abs_of_pos hQ_pos] at hmul_abs
  let g : ℕ := Nat.gcd p₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p₀.natAbs hq₀1
  have hg_dvd_q₀ : g ∣ q₀ := Nat.gcd_dvd_right p₀.natAbs q₀
  have hg_dvd_p₀ : (g : ℤ) ∣ p₀ := by
    rw [← Int.dvd_natAbs]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left p₀.natAbs q₀)
  let q : ℕ := q₀ / g
  let a : ℤ := p₀ / (g : ℤ)
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q₀
  have ha_mul : a * (g : ℤ) = p₀ := Int.ediv_mul_cancel hg_dvd_p₀
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀1 hg_dvd_q₀) hg_pos
  have hqQ : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀Q
  have ha_abs : a.natAbs = p₀.natAbs / g := by
    have h1 : (a * (g : ℤ)).natAbs = p₀.natAbs := congrArg Int.natAbs ha_mul
    rw [Int.natAbs_mul, Int.natAbs_ofNat] at h1
    rw [← h1, Nat.mul_div_cancel _ hg_pos]
  have hcop : Nat.Coprime a.natAbs q := by
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨q, a, hq1, hqQ, hcop, ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hg_Rpos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hrat_eq : (a : ℝ) / q = (p₀ : ℝ) / q₀ := by
    have hpR : (p₀ : ℝ) = (a : ℝ) * g := by exact_mod_cast ha_mul.symm
    have hqR : (q₀ : ℝ) = (q : ℝ) * g := by exact_mod_cast hq_mul.symm
    rw [hpR, hqR, mul_div_mul_right _ _ hg_Rpos.ne']
  rw [hrat_eq]
  have hdiv : |α - (p₀ : ℝ) / q₀| ≤ 1 / ((q₀ : ℝ) * Q) := by
    have h1 : |α - (p₀ : ℝ) / q₀| = |(q₀ : ℝ) * α - (p₀ : ℝ)| / (q₀ : ℝ) := by
      rw [show α - (p₀ : ℝ) / q₀ = ((q₀ : ℝ) * α - (p₀ : ℝ)) / q₀ by field_simp; ring,
        abs_div, abs_of_pos hq₀_pos]
    rw [h1, div_le_iff₀ hq₀_pos]
    refine hfract_diff.trans (le_of_eq ?_)
    field_simp
  refine hdiv.trans ?_
  have hqq₀ : (q : ℝ) ≤ q₀ := by exact_mod_cast Nat.div_le_self q₀ g
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right hqq₀ hQ_pos.le)

theorem distInt_rat_lower {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    let r : ℕ := (n % (q : ℤ)).toNat
    (((min r (q - r) : ℕ) : ℝ) / q) ≤ distInt ((n : ℝ) / q) := by
  intro r
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr_nn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ.ne'
  have hr_lt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hqZ
  have hr_cast : (r : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hr_nn
  have hr_lt_nat : r < q := by omega
  have hn_decomp : n = (q : ℤ) * (n / (q : ℤ)) + (r : ℤ) := by
    rw [hr_cast]
    exact (Int.ediv_add_emod n (q : ℤ)).symm
  let z : ℤ := nearInt ((n : ℝ) / q)
  let t : ℤ := z - n / (q : ℤ)
  have hnum_eq : (n : ℝ) / q - (z : ℝ) = (((r : ℤ) - (q : ℤ) * t : ℤ) : ℝ) / q := by
    have h1 : (n : ℝ) - (q : ℝ) * (z : ℝ) = (((r : ℤ) - (q : ℤ) * t : ℤ) : ℝ) := by
      have hnR : (n : ℝ) = (q : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
        exact_mod_cast hn_decomp
      unfold t
      rw [hnR]
      push_cast
      ring
    have hsub_eq : (n : ℝ) / q - (z : ℝ) = ((n : ℝ) - (q : ℝ) * (z : ℝ)) / q := by
      field_simp [hqR.ne']
    rw [hsub_eq, h1]
  unfold distInt
  change _ ≤ |(n : ℝ) / q - (z : ℝ)|
  rw [hnum_eq, abs_div, abs_of_pos hqR]
  apply div_le_div_of_nonneg_right _ hqR.le
  have hint_le : ((min r (q - r) : ℕ) : ℤ) ≤ |(r : ℤ) - (q : ℤ) * t| := by
    rcases le_or_lt t 0 with ht0 | ht1
    · have hnn : 0 ≤ -(q : ℤ) * t := by nlinarith
      have hge : (r : ℤ) ≤ (r : ℤ) - (q : ℤ) * t := by linarith
      rw [abs_of_nonneg (by omega)]
      exact le_trans (by exact_mod_cast Nat.min_le_left r (q - r)) hge
    · have ht_ge1 : 1 ≤ t := by omega
      have hge : (q : ℤ) - (r : ℤ) ≤ (q : ℤ) * t - (r : ℤ) := by nlinarith
      have hneg : (r : ℤ) - (q : ℤ) * t ≤ 0 := by omega
      rw [abs_of_nonpos hneg]
      have hmin_le : ((min r (q - r) : ℕ) : ℤ) ≤ (q : ℤ) - (r : ℤ) := by
        have h1 : min r (q - r) ≤ q - r := Nat.min_le_right r (q - r)
        omega
      omega
  rw [← Int.cast_natCast, ← Int.cast_abs]
  exact Int.cast_le.mpr hint_le

/-- Linear Vinogradov reciprocal-distance sum across `1 ≤ d ≤ D'` when `2 * D' ≤ Q`,
    `Nat.Coprime a.natAbs q`, and `|α - a / q| ≤ 1 / (q * Q)`. -/
theorem vinogradov_linear {q Q D' : ℕ} {a : ℤ} {α L₀ : ℝ}
    (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hDQ : 2 * D' ≤ Q) (hL : 0 ≤ L₀)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    (∑ d ∈ Icc 1 D', geomBound L₀ ((d : ℝ) * α)) ≤
      (D' : ℝ) * L₀ / q + 2 * ((D' : ℝ) + q) * (1 + Real.log q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let S_div := (Icc 1 D').filter (fun d => q ∣ d)
  let S_ndiv := (Icc 1 D').filter (fun d => ¬ (q ∣ d))
  have hsplit : (∑ d ∈ Icc 1 D', geomBound L₀ ((d : ℝ) * α)) =
      (∑ d ∈ S_div, geomBound L₀ ((d : ℝ) * α)) +
      (∑ d ∈ S_ndiv, geomBound L₀ ((d : ℝ) * α)) := by
    simp only [S_div, S_ndiv, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : q ∣ d <;> simp [hd]
  have hdiv_part : (∑ d ∈ S_div, geomBound L₀ ((d : ℝ) * α)) ≤ (D' : ℝ) * L₀ / q := by
    have h1 : (∑ d ∈ S_div, geomBound L₀ ((d : ℝ) * α)) ≤ (S_div.card : ℝ) * L₀ := by
      refine (sum_le_card_nsmul _ _ L₀ fun d _ => geomBound_le_left _).trans ?_
      rw [nsmul_eq_mul]
    have hcard : S_div.card = D' / q := by
      have hm := DivisorTail.multiples 0 D' hq (fun _ => (1 : ℝ))
      simp only [Nat.zero_div, zero_add, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
        Nat.add_sub_cancel] at hm
      exact_mod_cast hm
    rw [hcard] at h1
    refine h1.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le hL
  -- Bound each `d ∈ S_ndiv` via `r_fn d = (((d : ℤ) * a) % q).toNat ∈ Icc 1 (q - 1)`
  let r_fn : ℕ → ℕ := fun d => (((d : ℤ) * a) % (q : ℤ)).toNat
  have hr_mem : ∀ d ∈ S_ndiv, r_fn d ∈ Icc 1 (q - 1) := by
    intro d hd
    obtain ⟨_, hnd⟩ := mem_filter.mp hd
    have hnn : 0 ≤ ((d : ℤ) * a) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
    have hlt : ((d : ℤ) * a) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
    have hcast : (r_fn d : ℤ) = ((d : ℤ) * a) % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hne0 : r_fn d ≠ 0 := by
      intro h0
      have hdvdZ : (q : ℤ) ∣ (d : ℤ) * a := by
        apply Int.dvd_of_emod_eq_zero
        omega
      have hdvdN : q ∣ d * a.natAbs := by
        have h2 := Int.natAbs_dvd_natAbs.mpr hdvdZ
        rwa [Int.natAbs_ofNat, Int.natAbs_mul, Int.natAbs_ofNat] at h2
      exact hnd (hcop.symm.dvd_of_dvd_mul_right hdvdN)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hpt_ndiv : ∀ d ∈ S_ndiv,
      geomBound L₀ ((d : ℝ) * α) ≤ (q : ℝ) / ((r_fn d : ℝ)) + (q : ℝ) / ((q - r_fn d : ℕ) : ℝ) := by
    intro d hd
    obtain ⟨hdI, _⟩ := mem_filter.mp hd
    obtain ⟨_, hdD⟩ := mem_Icc.mp hdI
    obtain ⟨hr1, hrq⟩ := mem_Icc.mp (hr_mem d hd)
    let k : ℕ := min (r_fn d) (q - r_fn d)
    have hk1 : 1 ≤ k := le_min hr1 (by omega)
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hrat_lo : (k : ℝ) / q ≤ distInt (((d : ℤ) * a : ℤ) / (q : ℝ)) :=
      distInt_rat_lower hq ((d : ℤ) * a)
    have hδ_le : |(d : ℝ) * (α - (a : ℝ) / q)| ≤ 1 / (2 * (q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      calc (d : ℝ) * |α - (a : ℝ) / q|
          ≤ (D' : ℝ) * (1 / ((q : ℝ) * Q)) :=
            mul_le_mul (by exact_mod_cast hdD) happrox (abs_nonneg _) (Nat.cast_nonneg D')
        _ ≤ ((Q : ℝ) / 2) * (1 / ((q : ℝ) * Q)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : (2 : ℝ) * D' ≤ Q := by exact_mod_cast hDQ
            linarith
        _ = 1 / (2 * (q : ℝ)) := by field_simp; ring
    have hsplit_d : (d : ℝ) * α = (((d : ℤ) * a : ℤ) : ℝ) / q + (d : ℝ) * (α - (a : ℝ) / q) := by
      push_cast; ring
    have hdist_lo : (k : ℝ) / (2 * (q : ℝ)) ≤ distInt ((d : ℝ) * α) := by
      rw [hsplit_d]
      have hrev := distInt_reverse_triangle ((((d : ℤ) * a : ℤ) : ℝ) / q) ((d : ℝ) * (α - (a : ℝ) / q))
      have h1 : (k : ℝ) / q - 1 / (2 * (q : ℝ)) ≤ distInt ((((d : ℤ) * a : ℤ) : ℝ) / q) -
          |(d : ℝ) * (α - (a : ℝ) / q)| := sub_le_sub hrat_lo hδ_le
      have h2 : (k : ℝ) / (2 * (q : ℝ)) ≤ (k : ℝ) / q - 1 / (2 * (q : ℝ)) := by
        rw [show (k : ℝ) / q - 1 / (2 * (q : ℝ)) = (2 * (k : ℝ) - 1) / (2 * (q : ℝ)) by field_simp; ring]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      linarith
    have hdist_pos : 0 < distInt ((d : ℝ) * α) :=
      lt_of_lt_of_le (by positivity) hdist_lo
    have hgeom_k : geomBound L₀ ((d : ℝ) * α) ≤ (q : ℝ) / k := by
      unfold geomBound
      rw [if_pos hdist_pos]
      refine (min_le_right _ _).trans ?_
      calc 1 / (2 * distInt ((d : ℝ) * α))
          ≤ 1 / (2 * ((k : ℝ) / (2 * (q : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hdist_lo zero_le_two)
        _ = (q : ℝ) / k := by field_simp; ring
    refine hgeom_k.trans ?_
    rcases min_cases (r_fn d) (q - r_fn d) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · change k = r_fn d at hmin_eq
      rw [hmin_eq]
      exact le_add_of_nonneg_right (by positivity)
    · change k = q - r_fn d at hmin_eq
      rw [hmin_eq]
      exact le_add_of_nonneg_left (by positivity)
  -- Partition `S_ndiv` into blocks `(d - 1) / q ∈ range (D' / q + 1)`
  have hmaps_blk : ∀ d ∈ S_ndiv, (d - 1) / q ∈ range (D' / q + 1) := by
    intro d hd
    have hdD := (mem_Icc.mp (mem_filter.mp hd).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hblk_bound : ∀ m ∈ range (D' / q + 1),
      (∑ d ∈ S_ndiv.filter (fun d => (d - 1) / q = m),
        ((q : ℝ) / (r_fn d : ℝ) + (q : ℝ) / ((q - r_fn d : ℕ) : ℝ))) ≤
      2 * (q : ℝ) * (1 + Real.log q) := by
    intro m _
    let B_m := S_ndiv.filter (fun d => (d - 1) / q = m)
    have hinj : Set.InjOn r_fn B_m := by
      intro d₁ h₁ d₂ h₂ hreq
      dsimp only [r_fn] at hreq
      obtain ⟨hs₁, hm₁⟩ := mem_filter.mp h₁
      obtain ⟨hs₂, hm₂⟩ := mem_filter.mp h₂
      have hd₁_pos := (mem_Icc.mp (mem_filter.mp hs₁).1).1
      have hd₂_pos := (mem_Icc.mp (mem_filter.mp hs₂).1).1
      have hnn₁ : 0 ≤ ((d₁ : ℤ) * a) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have hnn₂ : 0 ≤ ((d₂ : ℤ) * a) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have hmod_eq : ((d₁ : ℤ) * a) % (q : ℤ) = ((d₂ : ℤ) * a) % (q : ℤ) := by
        have hce := congrArg (fun n : ℕ => (n : ℤ)) hreq
        dsimp only at hce
        rwa [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] at hce
      have hdvdZ : (q : ℤ) ∣ ((d₁ : ℤ) - (d₂ : ℤ)) * a := by
        rw [sub_mul]
        exact Int.ModEq.dvd hmod_eq.symm
      have hdvd_abs : q ∣ ((d₁ : ℤ) - (d₂ : ℤ)).natAbs * a.natAbs := by
        have h2 := Int.natAbs_dvd_natAbs.mpr hdvdZ
        rwa [Int.natAbs_ofNat, Int.natAbs_mul] at h2
      have hq_dvd_diff : q ∣ ((d₁ : ℤ) - (d₂ : ℤ)).natAbs :=
        hcop.symm.dvd_of_dvd_mul_right hdvd_abs
      have hlt_q : ((d₁ : ℤ) - (d₂ : ℤ)).natAbs < q := by
        have h1 := (Nat.div_add_mod (d₁ - 1) q).symm
        rw [hm₁] at h1
        have h2 := (Nat.div_add_mod (d₂ - 1) q).symm
        rw [hm₂] at h2
        have hr1 : (d₁ - 1) % q < q := Nat.mod_lt _ hq
        have hr2 : (d₂ - 1) % q < q := Nat.mod_lt _ hq
        omega
      have hzero : ((d₁ : ℤ) - (d₂ : ℤ)).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hq_dvd_diff hlt_q
      omega
    have himg_sub : B_m.image r_fn ⊆ Icc 1 (q - 1) := by
      intro r hr
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hr
      exact hr_mem d (mem_filter.mp hd).1
    let g_r : ℕ → ℝ := fun r => (q : ℝ) / (r : ℝ) + (q : ℝ) / ((q - r : ℕ) : ℝ)
    have heq_img : (∑ d ∈ B_m, g_r (r_fn d)) = ∑ r ∈ B_m.image r_fn, g_r r :=
      (sum_image hinj).symm
    change (∑ d ∈ B_m, g_r (r_fn d)) ≤ _
    rw [heq_img]
    have hsub_le : (∑ r ∈ B_m.image r_fn, g_r r) ≤ ∑ r ∈ Icc 1 (q - 1), g_r r :=
      sum_le_sum_of_subset_of_nonneg himg_sub fun r _ _ => by unfold g_r; positivity
    refine hsub_le.trans ?_
    have hflip : (∑ r ∈ Icc 1 (q - 1), (q : ℝ) / ((q - r : ℕ) : ℝ)) =
        ∑ r ∈ Icc 1 (q - 1), (q : ℝ) / (r : ℝ) := by
      refine sum_bij' (fun r _ => q - r) (fun r _ => q - r) ?_ ?_ ?_ ?_ ?_
      · intro r hr; dsimp only; obtain ⟨h1, h2⟩ := mem_Icc.mp hr; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r hr; dsimp only; obtain ⟨h1, h2⟩ := mem_Icc.mp hr; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r hr; dsimp only; obtain ⟨h1, h2⟩ := mem_Icc.mp hr; omega
      · intro r hr; dsimp only; obtain ⟨h1, h2⟩ := mem_Icc.mp hr; omega
      · intro r _; rfl
    unfold g_r
    rw [sum_add_distrib, hflip, ← two_mul]
    have hdiv_sum : (∑ r ∈ Icc 1 (q - 1), (q : ℝ) / (r : ℝ)) ≤ (q : ℝ) * (1 + Real.log q) := by
      have hsub_q : Icc 1 (q - 1) ⊆ Icc 1 q := Icc_subset_Icc_right (Nat.sub_le q 1)
      calc (∑ r ∈ Icc 1 (q - 1), (q : ℝ) / (r : ℝ))
          ≤ ∑ r ∈ Icc 1 q, (q : ℝ) * (r : ℝ)⁻¹ := by
            simp_rw [← div_eq_mul_inv]
            exact sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ => by positivity
        _ = (q : ℝ) * ∑ r ∈ Icc 1 q, (r : ℝ)⁻¹ := (mul_sum ..).symm
        _ ≤ (q : ℝ) * (1 + Real.log q) :=
            mul_le_mul_of_nonneg_left (DivisorTail.harmonic q) hqR.le
    nlinarith
  have hndiv_part : (∑ d ∈ S_ndiv, geomBound L₀ ((d : ℝ) * α)) ≤
      2 * ((D' : ℝ) + q) * (1 + Real.log q) := by
    refine (sum_le_sum hpt_ndiv).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_blk]
    refine (sum_le_card_nsmul _ _ (2 * (q : ℝ) * (1 + Real.log q)) hblk_bound).trans ?_
    rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (((D' / q : ℕ) : ℝ) + 1) * (2 * (q : ℝ)) ≤ 2 * ((D' : ℝ) + q) := by
      have hdiv : ((D' / q : ℕ) : ℝ) * q ≤ (D' : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self D' q
      linarith
    exact (mul_assoc (((D' / q : ℕ) : ℝ) + 1) (2 * (q : ℝ)) (1 + Real.log q)).symm.le.trans
      (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [hsplit]
  exact add_le_add hdiv_part hndiv_part

theorem vinogradov_sq {q Q D' : ℕ} {a : ℤ} {α L₀ : ℝ}
    (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hDQ : 2 * D' ≤ Q) (hL : 0 ≤ L₀)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    (∑ d ∈ Icc 1 D', (geomBound L₀ ((d : ℝ) * α)) ^ 2) ≤
      (D' : ℝ) * L₀ ^ 2 / q + 2 * L₀ * ((D' : ℝ) + q) * (1 + Real.log q) := by
  have hpt : ∀ d ∈ Icc 1 D', (geomBound L₀ ((d : ℝ) * α)) ^ 2 ≤ L₀ * geomBound L₀ ((d : ℝ) * α) := by
    intro d _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (geomBound_le_left _) (geomBound_nonneg hL _)
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (vinogradov_linear hq hQ hDQ hL hcop happrox) hL).trans ?_
  exact le_of_eq (by ring)

/- ### 3. Major-Arc Moebius Bound via All-Character Siegel-Walfisz & Abel Summation -/

theorem abel_phase_sum (c : ℕ → ℂ) (M : ℕ) (β : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ t ≤ M, ‖∑ n ∈ Icc 1 t, c n‖ ≤ K) :
    ‖∑ n ∈ Icc 1 M, c n * phase ((n : ℝ) * β)‖ ≤ K * (1 + 2 * Real.pi * (M : ℝ) * |β|) := by
  let A : ℕ → ℂ := fun t => ∑ n ∈ Icc 1 t, c n
  have hident : ∀ m : ℕ, (∑ n ∈ Icc 1 m, c n * phase ((n : ℝ) * β)) =
      A m * phase ((m : ℝ) * β) -
        ∑ t ∈ range m, A t * (phase (((t + 1 : ℕ) : ℝ) * β) - phase ((t : ℝ) * β)) := by
    intro m
    induction m with
    | zero => simp [A]
    | succ m ih =>
      have hc_succ : c (m + 1) = A (m + 1) - A m := by
        unfold A
        rw [sum_Icc_succ_top (by omega)]
        ring
      rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, hc_succ]
      ring
  rw [hident M]
  have hA0 : A 0 = 0 := by simp [A]
  have hdiff_le : ∀ t : ℕ,
      ‖phase (((t + 1 : ℕ) : ℝ) * β) - phase ((t : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
    intro t
    have h1 : phase (((t + 1 : ℕ) : ℝ) * β) - phase ((t : ℝ) * β) =
        phase ((t : ℝ) * β) * (phase β - 1) := by
      rw [mul_sub, mul_one, ReflectionWave.add]
      push_cast; ring_nf
    rw [h1, norm_mul, ReflectionWave.modulus, one_mul]
    exact norm_phase_sub_one_le β
  refine (norm_sub_le _ _).trans ?_
  have hfirst : ‖A M * phase ((M : ℝ) * β)‖ ≤ K := by
    rw [norm_mul, ReflectionWave.modulus, mul_one]
    exact hp M le_rfl
  have hsecond : ‖∑ t ∈ range M, A t * (phase (((t + 1 : ℕ) : ℝ) * β) - phase ((t : ℝ) * β))‖ ≤
      (M : ℝ) * (K * (2 * Real.pi * |β|)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (K * (2 * Real.pi * |β|)) ?_).trans ?_
    · intro t ht
      rw [norm_mul]
      exact mul_le_mul (hp t (Nat.le_of_lt (mem_range.mp ht))) (hdiff_le t)
        (norm_nonneg _) hK
    · rw [card_range, nsmul_eq_mul]
  linarith

/-- Rational-point Moebius exponential sum bound via divisor gcd partition and
    Dirichlet character orthogonality modulo `q`. -/
theorem rational_mobius_sum_bound {q t : ℕ} (hq : 1 ≤ q) (a : ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hchar : ∀ χ : DirichletCharacter ℂ q, ∀ u ≤ t, ‖muPref χ u‖ ≤ K) :
    ‖∑ n ∈ Icc 1 t, twist ((a : ℝ) / q) n‖ ≤ (q : ℝ) ^ 2 * K := by
  letI : NeZero q := ⟨by omega⟩
  have hq_tot_pos : 0 < q.totient := Nat.totient_pos.mpr hq
  have hq_tot_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_tot_pos.ne'
  have hmaps_gcd : ∀ n ∈ Icc 1 t, Nat.gcd n q ∈ q.divisors := by
    intro n _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_gcd]
  have hfiber_le : ∀ g ∈ q.divisors,
      ‖∑ n ∈ (Icc 1 t).filter (fun n => Nat.gcd n q = g), twist ((a : ℝ) / q) n‖ ≤
        (q : ℝ) * K := by
    intro g hg
    have hg_dvd : g ∣ q := (Nat.mem_divisors.mp hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hq
    by_cases hsf_g : Squarefree g
    · -- Reduce fiber `gcd(n, q) = g` (`n = g * m`) to `m ∈ Icc 1 (t / g)` with `Nat.Coprime m q`
      let S_n := (Icc 1 t).filter (fun n => Nat.gcd n q = g)
      let S_m := (Icc 1 (t / g)).filter (fun m => Nat.Coprime m q)
      have hfiber_eq : (∑ n ∈ S_n, twist ((a : ℝ) / q) n) =
          (moebius g : ℂ) * ∑ m ∈ S_m,
            ((moebius m : ℝ) : ℂ) * phase (((g * m : ℕ) : ℝ) * ((a : ℝ) / q)) := by
        let S_n_good := S_n.filter (fun n => Nat.Coprime (n / g) g)
        have hdrop_bad : (∑ n ∈ S_n, twist ((a : ℝ) / q) n) =
            ∑ n ∈ S_n_good, twist ((a : ℝ) / q) n := by
          symm; apply sum_subset (filter_subset _ _)
          intro n hn hnot
          rw [mem_filter] at hnot
          have hnc : ¬ Nat.Coprime (n / g) g := fun hc => hnot ⟨hn, hc⟩
          obtain ⟨p, hp, hpm, hpg⟩ := BadModulus.common_prime hnc
          have hgn : g ∣ n := (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n q
          have hp2_n : p ^ 2 ∣ n := by
            rw [← Nat.mul_div_cancel' hgn, sq]
            exact Nat.mul_dvd_mul hpg hpm
          have hns_n : ¬ Squarefree n := fun hsf =>
            hp.ne_one (Nat.isUnit_iff.mp (hsf p (by rwa [← sq])))
          unfold twist
          rw [moebius_eq_zero_of_not_squarefree hns_n]; simp
        rw [hdrop_bad, mul_sum]
        refine sum_bij' (fun n _ => n / g) (fun m _ => g * m) ?_ ?_ ?_ ?_ ?_
        · intro n hn
          dsimp only
          simp only [S_n_good, S_n, mem_filter] at hn
          obtain ⟨⟨hnI, hgcd⟩, hcop_mg⟩ := hn
          obtain ⟨hn1, hnt⟩ := mem_Icc.mp hnI
          have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n q
          have hcop_mq' : Nat.Coprime (n / g) (q / g) := by
            have h1 : Nat.gcd (g * (n / g)) (g * (q / g)) = g := by
              rwa [Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hg_dvd]
            rw [Nat.gcd_mul_left] at h1
            exact Nat.coprime_iff_gcd_eq_one.mpr
              (Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm))
          have hcop_mq : Nat.Coprime (n / g) q := by
            rw [← Nat.mul_div_cancel' hg_dvd]
            exact Nat.coprime_mul_iff_right.mpr ⟨hcop_mg, hcop_mq'⟩
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hgn) hg_pos,
            Nat.div_le_div_right hnt⟩, hcop_mq⟩
        · intro m hm
          dsimp only
          obtain ⟨hmI, hcop_mq⟩ := mem_filter.mp hm
          obtain ⟨hm1, hmt⟩ := mem_Icc.mp hmI
          have hmq_split : Nat.Coprime m g ∧ Nat.Coprime m (q / g) := by
            rw [← Nat.coprime_mul_iff_right, Nat.mul_div_cancel' hg_dvd]
            exact hcop_mq
          have hgcd_gm : Nat.gcd (g * m) q = g := by
            conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd]
            rw [Nat.gcd_mul_left, hmq_split.2.gcd_eq_one, mul_one]
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg_pos hm1, ?_⟩,
            hgcd_gm⟩, ?_⟩
          · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg_pos).mp hmt
          · rw [Nat.mul_div_right m hg_pos]; exact hmq_split.1
        · intro n hn
          dsimp only
          have hgn : g ∣ n := (mem_filter.mp (mem_filter.mp hn).1).2 ▸ Nat.gcd_dvd_left n q
          exact Nat.mul_div_cancel' hgn
        · intro m _; dsimp only; exact Nat.mul_div_right m hg_pos
        · intro n hn
          dsimp only
          simp only [S_n_good, S_n, mem_filter] at hn
          obtain ⟨⟨_, hgcd⟩, hcop_mg⟩ := hn
          have hgn : g ∣ n := hgcd ▸ Nat.gcd_dvd_left n q
          have hn_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
          have hmu_mul : moebius n = moebius g * moebius (n / g) := by
            conv_lhs => rw [← hn_eq]
            exact IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hcop_mg.symm
          unfold twist
          rw [hn_eq, hmu_mul]
          push_cast
          ring
      -- Expand `1_{Coprime m q} phase (g * m * a / q)` over `u : (ZMod q)ˣ` and `χ : DirichletCharacter ℂ q`
      have hortho_m : ∀ m : ℕ,
          (if Nat.Coprime m q then ((moebius m : ℝ) : ℂ) * phase (((g * m : ℕ) : ℝ) * ((a : ℝ) / q)) else 0) =
            ((q.totient : ℂ)⁻¹) * ∑ u : (ZMod q)ˣ,
              phase (((g * (u : ZMod q).val : ℕ) : ℝ) * ((a : ℝ) / q)) *
                ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * muTwist χ m := by
        intro m
        have hunit_sum : ∀ u : (ZMod q)ˣ,
            (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * muTwist χ m) =
              if (u : ZMod q) = (m : ZMod q) then (q.totient : ℂ) * (moebius m : ℂ) else 0 := by
          intro u
          unfold muTwist
          simp only [← mul_assoc, ← sum_mul]
          rw [sum_char_inv_mul_char_eq ℂ u.isUnit]
          by_cases he : (u : ZMod q) = (m : ZMod q) <;> simp [he]
        simp_rw [hunit_sum]
        by_cases hcop : Nat.Coprime m q
        · rw [if_pos hcop]
          have hm_unit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop
          let u₀ : (ZMod q)ˣ := hm_unit.unit
          have hu₀_eq : (u₀ : ZMod q) = (m : ZMod q) := hm_unit.unit_spec
          have huniq : ∀ u : (ZMod q)ˣ, ((u : ZMod q) = (m : ZMod q)) ↔ u = u₀ := by
            intro u
            rw [← hu₀_eq, Units.ext_iff]
          simp_rw [mul_ite, mul_zero, huniq, sum_ite_eq', mem_univ, if_true]
          have hph_eq : phase (((g * (u₀ : ZMod q).val : ℕ) : ℝ) * ((a : ℝ) / q)) =
              phase (((g * m : ℕ) : ℝ) * ((a : ℝ) / q)) := by
            let v : ℕ := (u₀ : ZMod q).val
            have hv_mod : (v : ZMod q) = (m : ZMod q) := by
              rw [ZMod.natCast_zmod_val, hu₀_eq]
            have hq_dvd_vm : (q : ℤ) ∣ (m : ℤ) - (v : ℤ) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [hv_mod, sub_self]
            obtain ⟨k, hk⟩ := hq_dvd_vm
            have harg : ((g * m : ℕ) : ℝ) * ((a : ℝ) / q) =
                ((g * v : ℕ) : ℝ) * ((a : ℝ) / q) + (((g : ℤ) * k * a : ℤ) : ℝ) := by
              have hmvR : (m : ℝ) - (v : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
              have hqR_ne : (q : ℝ) ≠ 0 := by positivity
              push_cast
              calc (g : ℝ) * (m : ℝ) * ((a : ℝ) / q)
                  = (g : ℝ) * (v : ℝ) * ((a : ℝ) / q) +
                      (g : ℝ) * ((m : ℝ) - (v : ℝ)) * ((a : ℝ) / q) := by ring
                _ = (g : ℝ) * (v : ℝ) * ((a : ℝ) / q) +
                      (g : ℝ) * ((q : ℝ) * (k : ℝ)) * ((a : ℝ) / q) := by rw [hmvR]
                _ = (g : ℝ) * (v : ℝ) * ((a : ℝ) / q) + (g : ℝ) * (k : ℝ) * (a : ℝ) := by
                      field_simp [hqR_ne]; ring
            rw [harg, phase_add_int]
          rw [hph_eq]
          push_cast
          field_simp [hq_tot_ne]
          ring
        · rw [if_neg hcop]
          have hnone : ∀ u : (ZMod q)ˣ, (u : ZMod q) ≠ (m : ZMod q) := by
            intro u heq
            have his : IsUnit (m : ZMod q) := heq ▸ u.isUnit
            exact hcop ((ZMod.isUnit_iff_coprime m q).mp his)
          simp_rw [if_neg (hnone _), mul_zero, sum_const_zero, mul_zero]
      have hSm_eq : (∑ m ∈ S_m, ((moebius m : ℝ) : ℂ) * phase (((g * m : ℕ) : ℝ) * ((a : ℝ) / q))) =
          ((q.totient : ℂ)⁻¹) * ∑ u : (ZMod q)ˣ,
            phase (((g * (u : ZMod q).val : ℕ) : ℝ) * ((a : ℝ) / q)) *
              ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * muPref χ (t / g) := by
        unfold S_m
        rw [sum_filter]
        simp_rw [hortho_m, ← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun χ _ => ?_
        rw [← mul_sum]; rfl
      rw [hfiber_eq, hSm_eq, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hmu_g : ‖(moebius g : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast abs_moebius_le_one
      refine (mul_le_of_le_one_left (by positivity) hmu_g).trans ?_
      have hu_card : (univ : Finset (ZMod q)ˣ).card = q.totient := by
        rw [card_univ, ZMod.card_units_eq_totient]
      have hχ_card : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
        rw [card_univ, BVCharacter.size hq]
      have hinner : ‖∑ u : (ZMod q)ˣ,
          phase (((g * (u : ZMod q).val : ℕ) : ℝ) * ((a : ℝ) / q)) *
            ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * muPref χ (t / g)‖ ≤
          (q.totient : ℝ) * ((q : ℝ) * K) := by
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_card_nsmul _ _ ((q : ℝ) * K) ?_).trans ?_
        · intro u _
          rw [norm_mul, ReflectionWave.modulus, one_mul]
          refine (norm_sum_le _ _).trans ?_
          refine (sum_le_card_nsmul _ _ K ?_).trans ?_
          · intro χ _
            rw [norm_mul]
            have hinv1 : ‖χ (u : ZMod q)⁻¹‖ ≤ 1 := χ.norm_le_one _
            exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans
              (hchar χ (t / g) (Nat.div_le_self t g))
          · rw [hχ_card, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.totient_le q) hK
        · rw [hu_card, nsmul_eq_mul]
      calc ((q.totient : ℝ)⁻¹) * ‖∑ u : (ZMod q)ˣ,
              phase (((g * (u : ZMod q).val : ℕ) : ℝ) * ((a : ℝ) / q)) *
                ∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)⁻¹ * muPref χ (t / g)‖
          ≤ ((q.totient : ℝ)⁻¹) * ((q.totient : ℝ) * ((q : ℝ) * K)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (q : ℝ) * K := by
            have hne : (q.totient : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    · -- When `¬ Squarefree g`, every `n` with `gcd(n, q) = g` has `g ∣ n`, hence `¬ Squarefree n` and `μ(n) = 0`
      have hzero : (∑ n ∈ (Icc 1 t).filter (fun n => Nat.gcd n q = g), twist ((a : ℝ) / q) n) = 0 := by
        refine sum_eq_zero fun n hn => ?_
        have hgn : g ∣ n := (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n q
        have hns_n : ¬ Squarefree n := fun hsf_n => hsf_g (hsf_n.squarefree_of_dvd hgn)
        unfold twist
        rw [moebius_eq_zero_of_not_squarefree hns_n]; simp
      rw [hzero, norm_zero]
      positivity
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((q : ℝ) * K) hfiber_le).trans ?_
  have hdiv_card : q.divisors.card ≤ q := by
    have hsub : q.divisors ⊆ Icc 1 q := by
      intro g hg
      obtain ⟨hd, _⟩ := Nat.mem_divisors.mp hg
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hq, Nat.le_of_dvd hq hd⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  rw [nsmul_eq_mul]
  calc (q.divisors.card : ℝ) * ((q : ℝ) * K)
      ≤ (q : ℝ) * ((q : ℝ) * K) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_card) (by positivity)
    _ = (q : ℝ) ^ 2 * K := by ring

/- ### 4. Minor-Arc Bilinear Vaughan Decomposition of Moebius Exponential Sums -/

theorem longMu_eq_zero_of_le {U w : ℕ} (hw1 : 1 ≤ w) (hwU : w ≤ U) :
    longMu U w = 0 := by
  unfold VaughanIdentity.longMu
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd => ?_
  have hdw : d ≤ w := Nat.le_of_dvd hw1 (Nat.mem_divisors.mp hd).1
  rw [VaughanIdentity.high_apply, if_neg (not_lt.mpr (hdw.trans hwU))]

theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have hle : ∀ y : ℝ, distInt (-y) ≤ distInt y := by
    intro y
    refine (distInt_le_abs_sub_int (-y) (-nearInt y)).trans (le_of_eq ?_)
    unfold distInt
    push_cast
    rw [show -y - -(nearInt y : ℝ) = -(y - (nearInt y : ℝ)) by ring, abs_neg]
  exact le_antisymm (hle x) (by simpa using hle (-x))

theorem geomBound_neg (L₀ θ : ℝ) : geomBound L₀ (-θ) = geomBound L₀ θ := by
  unfold geomBound
  rw [distInt_neg]

theorem geomBound_mono_left {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) (θ : ℝ) :
    geomBound L₁ θ ≤ geomBound L₂ θ := by
  unfold geomBound
  split_ifs
  · exact min_le_min_right _ hL
  · exact hL

theorem H_two_mul_le {M : ℕ} (hM : 3 ≤ M) : H (2 * M) ≤ 2 * H M := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold H
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hM_pos.ne']
  have hlM_nn : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  linarith

theorem nat_log2_succ_le_three_log {X : ℕ} (hl : 1 ≤ Real.log X) :
    (Nat.log 2 X + 1 : ℝ) ≤ 3 * Real.log X := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp at hl; linarith
  · have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hX0
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]

theorem minor_small_bound {M U : ℕ} (α : ℝ) :
    ‖∑ n ∈ Icc 1 M, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤ 2 * (U : ℝ) := by
  let S_U := (Icc 1 M).filter (fun n => n ≤ U)
  have hsupp : (∑ n ∈ Icc 1 M, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
      ∑ n ∈ S_U, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α) := by
    symm; apply sum_subset (filter_subset _ _)
    intro n _ hnot
    rw [mem_filter] at hnot
    have hgt : ¬ (n ≤ U) := fun hle => hnot ⟨by assumption, hle⟩
    rw [muSmall_symm, if_neg hgt]; simp
  rw [hsupp]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2 : ℝ) ?_).trans ?_
  · intro n _
    rw [norm_mul, ReflectionWave.modulus, mul_one, Complex.norm_real, Real.norm_eq_abs,
      muSmall_symm]
    split_ifs
    · rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      linarith
    · simp
  · have hsub : S_U ⊆ Icc 1 U := fun n hn =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
    have hcard : (S_U.card : ℝ) ≤ (U : ℝ) := by
      have : S_U.card ≤ U := (card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact_mod_cast this
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hcard zero_le_two

theorem minor_typeI_bound {M U q Q : ℕ} {a : ℤ} {α : ℝ}
    (hM : 3 ≤ M) (hU : 1 ≤ U) (hU2_M : U * U ≤ M)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQM : Q ≤ M) (hDQ : 4 * (U * U) ≤ Q)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    ‖∑ n ∈ Icc 1 M, ((muTypeI U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
      (Nat.log 2 (U * U) + 1 : ℝ) *
        Real.sqrt (16 * (H M) ^ 4 *
          (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M)) := by
  have hQ1 : 1 ≤ Q := hq.trans hqQ
  have hqM : q ≤ M := hqQ.trans hQM
  have hHM1 : 1 ≤ H M := by unfold H; linarith [Real.log_natCast_nonneg M]
  have hHq_le : 1 + Real.log q ≤ H M := hmono hqM
  -- Swap `n` and `d ≤ U * U`
  have hswap : (∑ n ∈ Icc 1 M, ((muTypeI U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
      -∑ d ∈ Icc 1 (U * U), ((gammaUV U U d : ℝ) : ℂ) *
        ∑ k ∈ Icc 1 (M / d), phase ((k : ℝ) * ((d : ℝ) * α)) := by
    unfold muTypeI
    simp only [Complex.ofReal_neg, neg_mul, sum_neg_distrib, neg_inj]
    have h1 : ∀ n ∈ Icc 1 M,
        (((∑ d ∈ n.divisors.filter (fun d => d ≤ U * U), gammaUV U U d : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
          ∑ d ∈ Icc 1 (U * U), if d ∣ n then ((gammaUV U U d : ℝ) : ℂ) * phase ((n : ℝ) * α) else 0 := by
      intro n hn
      have hn_pos : 0 < n := (mem_Icc.mp hn).1
      rw [Complex.ofReal_sum, sum_mul, ← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      exact ⟨fun ⟨⟨hdn, _⟩, hdU⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, hdU⟩, hdn⟩,
        fun ⟨⟨_, hdU⟩, hdn⟩ => ⟨⟨hdn, hn_pos.ne'⟩, hdU⟩⟩
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (mem_Icc.mp hd).1
    rw [← sum_filter, mul_sum]
    refine sum_bij' (fun n _ => n / d) (fun k _ => k * d) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hdn⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hnI
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd_pos, Nat.div_le_div_right hnM⟩
    · intro k hk
      obtain ⟨hk1, hkM⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk1 hd_pos,
        (Nat.le_div_iff_mul_le hd_pos).mp hkM⟩, dvd_mul_left d k⟩
    · intro n hn; exact Nat.div_mul_cancel (mem_filter.mp hn).2
    · intro k _; exact Nat.mul_div_cancel k hd_pos
    · intro n hn
      dsimp only
      have hdn : (n / d) * d = n := Nat.div_mul_cancel (mem_filter.mp hn).2
      have hmulR : ((n / d : ℕ) : ℝ) * ((d : ℝ) * α) = (n : ℝ) * α := by
        rw [← mul_assoc]
        have : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hdn
        rw [this]
      rw [hmulR]
  rw [hswap, norm_neg]
  have hsum_le : ‖∑ d ∈ Icc 1 (U * U), ((gammaUV U U d : ℝ) : ℂ) *
      ∑ k ∈ Icc 1 (M / d), phase ((k : ℝ) * ((d : ℝ) * α))‖ ≤
      ∑ d ∈ Icc 1 (U * U), tau d * geomBound ((M : ℝ) / d) ((d : ℝ) * α) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    have hd_pos : 0 < d := (mem_Icc.mp hd).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hg_le : |gammaUV U U d| ≤ tau d := gammaUV_abs_le_tau U U d
    have hlen : (((M / d + 1 - 1 : ℕ) : ℝ)) ≤ (M : ℝ) / d := by
      rw [Nat.add_sub_cancel]; exact Nat.cast_div_le
    have hph_le := geom_phase_Icc_bound (A := 1) (B := M / d) hlen ((d : ℝ) * α)
    exact mul_le_mul hg_le hph_le (norm_nonneg _) (by unfold tau; positivity)
  refine hsum_le.trans ?_
  -- Partition `Icc 1 (U * U)` into dyadic fibers `Nat.log 2 d ∈ range (Nat.log 2 (U * U) + 1)`
  have hmaps_dyad : ∀ d ∈ Icc 1 (U * U), Nat.log 2 d ∈ range (Nat.log 2 (U * U) + 1) := by
    intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hd).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_dyad]
  let B_val : ℝ := Real.sqrt (16 * (H M) ^ 4 *
    (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M))
  have hB_nn : 0 ≤ B_val := Real.sqrt_nonneg _
  refine (sum_le_card_nsmul _ _ B_val ?_).trans ?_
  · intro j hj
    let S_j := (Icc 1 (U * U)).filter (fun d => Nat.log 2 d = j)
    by_cases hem : S_j = ∅
    · change (∑ d ∈ S_j, _) ≤ B_val
      rw [hem, sum_empty]; exact hB_nn
    · obtain ⟨d_wit, hd_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      obtain ⟨hdwI, hdw_log⟩ := mem_filter.mp hd_wit
      obtain ⟨hdw1, hdwU⟩ := mem_Icc.mp hdwI
      let D₀ : ℕ := 2 ^ j
      have hD₀_pos : 0 < D₀ := pow_pos zero_lt_two j
      have hD₀_Rpos : (0 : ℝ) < D₀ := by exact_mod_cast hD₀_pos
      have hD₀_le_U2 : D₀ ≤ U * U := by
        have h1 : 2 ^ (Nat.log 2 d_wit) ≤ d_wit := Nat.pow_log_le_self 2 (by omega)
        rw [hdw_log] at h1
        exact h1.trans hdwU
      have hD₀_le_M : D₀ ≤ M := hD₀_le_U2.trans hU2_M
      let L₀ : ℝ := (M : ℝ) / D₀
      have hL₀_nn : 0 ≤ L₀ := by unfold L₀; positivity
      have hSj_props : ∀ d ∈ S_j, D₀ ≤ d ∧ d ≤ 2 * D₀ := by
        intro d hd
        obtain ⟨hdI, hd_log⟩ := mem_filter.mp hd
        have hd1 := (mem_Icc.mp hdI).1
        have hlo : 2 ^ (Nat.log 2 d) ≤ d := Nat.pow_log_le_self 2 (by omega)
        have hhi : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
        rw [hd_log] at hlo
        have hhi' : d < 2 * D₀ := by
          simpa only [D₀, hd_log, Nat.succ_eq_add_one, pow_succ'] using hhi
        exact ⟨hlo, hhi'.le⟩
      have hSj_sub : S_j ⊆ Icc 1 (2 * D₀) := fun d hd =>
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (hSj_props d hd).2⟩
      have hmono_L : (∑ d ∈ S_j, tau d * geomBound ((M : ℝ) / d) ((d : ℝ) * α)) ≤
          ∑ d ∈ S_j, tau d * geomBound L₀ ((d : ℝ) * α) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (geomBound_mono_left ?_ _)
          (by unfold tau; positivity)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg M) hD₀_Rpos
          (by exact_mod_cast (hSj_props d hd).1)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_j tau (fun d => geomBound L₀ ((d : ℝ) * α))
      have htau_sq : (∑ d ∈ S_j, (tau d) ^ 2) ≤ (2 * (D₀ : ℝ)) * (8 * (H M) ^ 3) := by
        have h1 : (∑ d ∈ S_j, (tau d) ^ 2) ≤ ∑ d ∈ Icc 1 (2 * D₀), (tau d) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hSj_sub fun _ _ _ => sq_nonneg _
        have h2 := VaughanDivisors.square (2 * D₀)
        have hH2D : H (2 * D₀) ≤ 2 * H M :=
          (hmono (Nat.mul_le_mul_left 2 hD₀_le_M)).trans (H_two_mul_le hM)
        have hH_pow : (H (2 * D₀)) ^ 3 ≤ 8 * (H M) ^ 3 := by
          calc (H (2 * D₀)) ^ 3 ≤ (2 * H M) ^ 3 := pow_le_pow_left₀ (hpos _) hH2D 3
            _ = 8 * (H M) ^ 3 := by ring
        refine h1.trans (h2.trans ?_)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hH_pow (by positivity)
      have h2D_Q : 2 * (2 * D₀) ≤ Q := by omega
      have hv_sq : (∑ d ∈ S_j, (geomBound L₀ ((d : ℝ) * α)) ^ 2) ≤
          (2 * (D₀ : ℝ)) * L₀ ^ 2 / q + 2 * L₀ * (2 * (D₀ : ℝ) + q) * H M := by
        have h1 : (∑ d ∈ S_j, (geomBound L₀ ((d : ℝ) * α)) ^ 2) ≤
            ∑ d ∈ Icc 1 (2 * D₀), (geomBound L₀ ((d : ℝ) * α)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hSj_sub fun _ _ _ => sq_nonneg _
        refine h1.trans ((vinogradov_sq hq hQ1 h2D_Q hL₀_nn hcop happrox).trans ?_)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hHq_le (by positivity))
      have hprod_le : ((∑ d ∈ S_j, tau d * geomBound L₀ ((d : ℝ) * α))) ^ 2 ≤ B_val ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        refine hcs.trans ((mul_le_mul htau_sq hv_sq (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)).trans ?_)
        have halg : ((2 * (D₀ : ℝ)) * (8 * (H M) ^ 3)) *
            ((2 * (D₀ : ℝ)) * L₀ ^ 2 / q + 2 * L₀ * (2 * (D₀ : ℝ) + q) * H M) =
            16 * (H M) ^ 3 * (2 * (M : ℝ) ^ 2 / q +
              H M * (4 * (D₀ : ℝ) * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ))) := by
          have hqR_ne : (q : ℝ) ≠ 0 := by positivity
          unfold L₀
          field_simp [hD₀_Rpos.ne', hqR_ne]
          ring
        rw [halg]
        have hD_U2R : (D₀ : ℝ) ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast hD₀_le_U2
        have h1 : 2 * (M : ℝ) ^ 2 / q + H M * (4 * (D₀ : ℝ) * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ)) ≤
            H M * (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M) := by
          have h4M2 : 2 * (M : ℝ) ^ 2 / q ≤ H M * (4 * (M : ℝ) ^ 2 / q) :=
            (show 2 * (M : ℝ) ^ 2 / q ≤ 4 * (M : ℝ) ^ 2 / q by
              apply div_le_div_of_nonneg_right _ (by positivity); nlinarith).trans
              (le_mul_of_one_le_left (by positivity) hHM1)
          have hDU : 4 * (D₀ : ℝ) * (M : ℝ) ≤ 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
          have hqM_nn : 0 ≤ (q : ℝ) * (M : ℝ) := by positivity
          nlinarith [hpos M]
        calc 16 * (H M) ^ 3 *
              (2 * (M : ℝ) ^ 2 / q + H M * (4 * (D₀ : ℝ) * (M : ℝ) + 2 * (q : ℝ) * (M : ℝ)))
            ≤ 16 * (H M) ^ 3 *
              (H M * (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 16 * (H M) ^ 4 *
              (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M) := by
              ring
      have hnn_sum : 0 ≤ ∑ d ∈ S_j, tau d * geomBound L₀ ((d : ℝ) * α) :=
        sum_nonneg fun d _ => mul_nonneg (by unfold tau; positivity) (geomBound_nonneg hL₀_nn _)
      refine hmono_L.trans ?_
      rw [← Real.sqrt_sq hnn_sum, ← Real.sqrt_sq hB_nn]
      exact Real.sqrt_le_sqrt hprod_le
  · rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem minor_typeII_bound {M U q Q : ℕ} {a : ℤ} {α : ℝ}
    (hM : 3 ≤ M) (hU : 1 ≤ U) (_hUM : U ≤ M)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQM : Q ≤ M) (hWU_Q : 4 * (M / U + 1) ≤ Q)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    ‖∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
      (Nat.log 2 M + 1 : ℝ) *
        Real.sqrt (32 * (M : ℝ) * (H M) ^ 4 *
          (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
            8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) := by
  have hQ1 : 1 ≤ Q := hq.trans hqQ
  have hqM : q ≤ M := hqQ.trans hQM
  have hHM1 : 1 ≤ H M := by unfold H; linarith [Real.log_natCast_nonneg M]
  have hHq_le : 1 + Real.log q ≤ H M := hmono hqM
  -- Rewrite `S_{II}` as a bilinear sum over `m ∈ Icc (U + 1) (M / U)` and `w ∈ Icc (U + 1) (M / m)`
  have hbilin : (∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
      ∑ m ∈ Icc (U + 1) (M / U), ((moebius m : ℝ) : ℂ) *
        ∑ w ∈ Icc (U + 1) (M / m), ((longMu U w : ℝ) : ℂ) *
          phase (((m * w : ℕ) : ℝ) * α) := by
    let P_left := (Icc 1 M).sigma (fun n =>
      n.divisorsAntidiagonal.filter (fun p => U < p.1 ∧ U < p.2))
    let P_right := (Icc (U + 1) (M / U)).sigma (fun m => Icc (U + 1) (M / m))
    have hL_eq : (∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
        ∑ z ∈ P_left, ((moebius z.2.1 : ℝ) : ℂ) * ((longMu U z.2.2 : ℝ) : ℂ) *
          phase ((z.1 : ℝ) * α) := by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      unfold muTypeII
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
      refine (sum_subset (filter_subset (fun p : ℕ × ℕ => U < p.1 ∧ U < p.2) n.divisorsAntidiagonal) ?_).symm.trans ?_
      · intro p hp hnot
        rw [mem_filter] at hnot
        have hmul_p := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp2_pos : 1 ≤ p.2 := by
          by_contra h0; simp [show p.2 = 0 by omega] at hmul_p; omega
        by_cases hmU : U < p.1
        · have hw_le : p.2 ≤ U := not_lt.mp fun hwU => hnot ⟨hp, hmU, hwU⟩
          rw [longMu_eq_zero_of_le hp2_pos hw_le]; simp
        · rw [VaughanIdentity.high_apply, if_neg hmU]; simp
      · refine sum_congr rfl fun p hp => ?_
        dsimp only
        obtain ⟨_, hmU, _⟩ := mem_filter.mp hp
        rw [VaughanIdentity.high_apply, if_pos hmU, ArithmeticFunction.intCoe_apply]
        push_cast; ring
    have hR_eq : (∑ m ∈ Icc (U + 1) (M / U), ((moebius m : ℝ) : ℂ) *
        ∑ w ∈ Icc (U + 1) (M / m), ((longMu U w : ℝ) : ℂ) * phase (((m * w : ℕ) : ℝ) * α)) =
        ∑ y ∈ P_right, ((moebius y.1 : ℝ) : ℂ) * ((longMu U y.2 : ℝ) : ℂ) *
          phase (((y.1 * y.2 : ℕ) : ℝ) * α) := by
      simp_rw [mul_sum, ← mul_assoc]
      exact (Finset.sum_sigma (Icc (U + 1) (M / U)) (fun m => Icc (U + 1) (M / m))
        (fun y => ((moebius y.1 : ℝ) : ℂ) * ((longMu U y.2 : ℝ) : ℂ) *
          phase (((y.1 * y.2 : ℕ) : ℝ) * α))).symm
    rw [hL_eq, hR_eq]
    refine sum_bij' (fun z _ => ⟨z.2.1, z.2.2⟩) (fun y _ => ⟨y.1 * y.2, (y.1, y.2)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzI, hzp⟩ := mem_sigma.mp hz
      obtain ⟨_, hnM⟩ := mem_Icc.mp hzI
      obtain ⟨hanti, hmU, hwU⟩ := mem_filter.mp hzp
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hanti).1
      have hm_le : z.2.1 ≤ M / U :=
        (Nat.le_div_iff_mul_le hU).mpr ((Nat.mul_le_mul_left z.2.1 hwU.le).trans (hmul.symm ▸ hnM))
      have hw_le : z.2.2 ≤ M / z.2.1 :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hmul]; exact hnM)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmU, hm_le⟩, mem_Icc.mpr ⟨hwU, hw_le⟩⟩
    · intro y hy
      obtain ⟨hmI, hwI⟩ := mem_sigma.mp hy
      obtain ⟨hm1, _⟩ := mem_Icc.mp hmI
      obtain ⟨hw1, hwM⟩ := mem_Icc.mp hwI
      have hmw_le : y.1 * y.2 ≤ M := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hwM
      have hmw_pos : 1 ≤ y.1 * y.2 := Nat.mul_pos (by omega) (by omega)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmw_pos, hmw_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (show 0 < y.1 * y.2 by omega).ne'⟩, hm1, hw1⟩⟩
    · intro z hz
      have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
      rcases z with ⟨n, ⟨m, w⟩⟩
      dsimp only at hmul ⊢
      subst hmul; rfl
    · intro y _; rcases y with ⟨m, w⟩; rfl
    · intro z hz
      have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1
      dsimp only
      rw [hmul]
  rw [hbilin]
  -- Partition `m ∈ Icc (U + 1) (M / U)` into dyadic intervals `Nat.log 2 m ∈ range (Nat.log 2 M + 1)`
  have hmaps_m : ∀ m ∈ Icc (U + 1) (M / U), Nat.log 2 m ∈ range (Nat.log 2 M + 1) := by
    intro m hm
    have hmM : m ≤ M := (mem_Icc.mp hm).2.trans (Nat.div_le_self M U)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hmM))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
  let B_II : ℝ := Real.sqrt (32 * (M : ℝ) * (H M) ^ 4 *
    (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q + 8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ)))
  have hBII_nn : 0 ≤ B_II := Real.sqrt_nonneg _
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B_II ?_).trans ?_)
  · intro j _
    let I_j := (Icc (U + 1) (M / U)).filter (fun m => Nat.log 2 m = j)
    by_cases hem : I_j = ∅
    · change ‖∑ m ∈ I_j, _‖ ≤ B_II
      rw [hem, sum_empty, norm_zero]; exact hBII_nn
    · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      obtain ⟨hm₀I, hm₀_log⟩ := mem_filter.mp hm₀
      obtain ⟨hm₀_lo, hm₀_hi⟩ := mem_Icc.mp hm₀I
      let D_j : ℕ := 2 ^ j
      have hDj_pos : 0 < D_j := pow_pos zero_lt_two j
      have hDj_le_MU : D_j ≤ M / U := by
        have h1 : 2 ^ (Nat.log 2 m₀) ≤ m₀ := Nat.pow_log_le_self 2 (by omega)
        rw [hm₀_log] at h1
        exact h1.trans hm₀_hi
      have hU_lt_2Dj : U < 2 * D_j := by
        have h1 : m₀ < 2 ^ (Nat.log 2 m₀ + 1) := Nat.lt_pow_succ_log_self (by decide) m₀
        have h1' : m₀ < 2 * D_j := by
          simpa only [D_j, hm₀_log, Nat.succ_eq_add_one, pow_succ'] using h1
        omega
      let W_max : ℕ := M / D_j
      have hW_le_2MU : W_max ≤ 2 * (M / U + 1) := by
        have h1 : M / D_j = (2 * M) / (2 * D_j) :=
          (Nat.mul_div_mul_left M D_j zero_lt_two).symm
        have h2 : (2 * M) / (2 * D_j) ≤ (2 * M) / U :=
          Nat.div_le_div_left hU_lt_2Dj.le hU
        have h3 : (2 * M) / U ≤ 2 * (M / U + 1) := by
          have hdiv_mod := Nat.div_add_mod M U
          have hmod_lt : M % U < U := Nat.mod_lt M hU
          have hmul_le : 2 * M < (2 * (M / U + 1)) * U := by nlinarith
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hU).mpr (by nlinarith))
        omega
      let A_j : ℕ := max (U + 1) D_j
      let B_j : ℕ := min (M / U) (2 * D_j - 1)
      have hIj_eq : I_j = Icc A_j B_j := by
        ext m
        simp only [I_j, A_j, B_j, mem_filter, mem_Icc, max_le_iff, le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hlog⟩
          have hlo : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
          have hhi : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
          rw [hlog] at hlo
          have hhi' : m < 2 * D_j := by
            simpa only [D_j, hlog, Nat.succ_eq_add_one, pow_succ'] using hhi
          exact ⟨⟨h1, hlo⟩, ⟨h2, by omega⟩⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          refine ⟨⟨h1, h3⟩, ?_⟩
          exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr
            ⟨h2, by rw [pow_succ']; omega⟩
      have hIj_card : (I_j.card : ℝ) ≤ 2 * (D_j : ℝ) := by
        have hsub : I_j ⊆ Icc 1 (2 * D_j) := by
          rw [hIj_eq]
          intro m hm
          obtain ⟨h1, h2⟩ := mem_Icc.mp hm
          have : U + 1 ≤ A_j := le_max_left _ _
          have : B_j ≤ 2 * D_j - 1 := min_le_right _ _
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        have hc : I_j.card ≤ 2 * D_j := (card_le_card hsub).trans (by simp [Nat.card_Icc])
        exact_mod_cast hc
      -- Cauchy-Schwarz over `m ∈ I_j`
      let G_m : ℕ → ℂ := fun m =>
        ∑ w ∈ Icc (U + 1) (M / m), ((longMu U w : ℝ) : ℂ) * phase (((m * w : ℕ) : ℝ) * α)
      have htri_cs : ‖∑ m ∈ I_j, ((moebius m : ℝ) : ℂ) * G_m m‖ ^ 2 ≤
          (2 * (D_j : ℝ)) * ∑ m ∈ I_j, ‖G_m m‖ ^ 2 := by
        have h1 : ‖∑ m ∈ I_j, ((moebius m : ℝ) : ℂ) * G_m m‖ ≤ ∑ m ∈ I_j, 1 * ‖G_m m‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
          rw [norm_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hmu1 : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          exact mul_le_of_le_one_left (norm_nonneg _) hmu1
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq I_j (fun _ => (1 : ℝ)) (fun m => ‖G_m m‖))
        have hones : (∑ _m ∈ I_j, (1 : ℝ) ^ 2) = (I_j.card : ℝ) := by simp
        rw [hones] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right hIj_card (sum_nonneg fun _ _ => sq_nonneg _))
      -- Expand `∑_{m ∈ I_j} ‖G_m m‖ ^ 2` by swapping `m` inside `(w₁, w₂) ∈ Icc (U + 1) W_max`
      let S_W := Icc (U + 1) W_max
      have hGm_eq : ∀ m ∈ I_j, G_m m =
          ∑ w ∈ S_W, if m ≤ M / w then ((longMu U w : ℝ) : ℂ) * phase (((m * w : ℕ) : ℝ) * α) else 0 := by
        intro m hm
        rw [hIj_eq] at hm
        obtain ⟨hmA, _⟩ := mem_Icc.mp hm
        have hDj_m : D_j ≤ m := (le_max_right _ _).trans hmA
        have hm_pos : 0 < m := lt_of_lt_of_le hDj_pos hDj_m
        have hsub_w : Icc (U + 1) (M / m) ⊆ S_W :=
          Icc_subset_Icc_right (Nat.div_le_div_left hDj_m hDj_pos)
        unfold G_m
        rw [← sum_filter]
        congr 1
        ext w
        simp only [S_W, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          have hw_pos : 0 < w := by omega
          have hmw : m * w ≤ M := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm_pos).mp h2
          exact ⟨⟨h1, h2.trans (Nat.div_le_div_left hDj_m hDj_pos)⟩,
            (Nat.le_div_iff_mul_le hw_pos).mpr hmw⟩
        · rintro ⟨⟨h1, _⟩, hmw_div⟩
          have hw_pos : 0 < w := by omega
          have hmw : w * m ≤ M := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hw_pos).mp hmw_div
          exact ⟨h1, (Nat.le_div_iff_mul_le hm_pos).mpr hmw⟩
      have hexpand_sq : (∑ m ∈ I_j, ‖G_m m‖ ^ 2) ≤
          ∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, |longMu U w₁| * |longMu U w₂| *
            geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α) := by
        have hre_id : (∑ m ∈ I_j, ‖G_m m‖ ^ 2) =
            (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, ((longMu U w₁ : ℝ) : ℂ) * ((longMu U w₂ : ℝ) : ℂ) *
              ∑ m ∈ Icc A_j (min B_j (min (M / w₁) (M / w₂))),
                phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α))).re := by
          have hpt_m : ∀ m ∈ I_j, (‖G_m m‖ ^ 2 : ℝ) =
              (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W,
                (if m ≤ M / w₁ ∧ m ≤ M / w₂ then
                  ((longMu U w₁ : ℝ) : ℂ) * ((longMu U w₂ : ℝ) : ℂ) *
                    phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α))
                else 0)).re := by
            intro m hm
            have h2 : (‖G_m m‖ ^ 2 : ℝ) = (G_m m * conj (G_m m)).re := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [h2, hGm_eq m hm, map_sum, sum_mul]
            congr 1
            refine sum_congr rfl fun w₁ _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun w₂ _ => ?_
            by_cases hc1 : m ≤ M / w₁
            · by_cases hc2 : m ≤ M / w₂
              · simp only [hc1, hc2, and_self, if_true, map_mul, Complex.conj_ofReal,
                  ReflectionWave.neg]
                have hph : phase (((m * w₁ : ℕ) : ℝ) * α) * phase (-(((m * w₂ : ℕ) : ℝ) * α)) =
                    phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α)) := by
                  rw [ReflectionWave.add]
                  push_cast; ring_nf
                calc (((longMu U w₁ : ℝ) : ℂ) * phase (((m * w₁ : ℕ) : ℝ) * α)) *
                      (((longMu U w₂ : ℝ) : ℂ) * phase (-(((m * w₂ : ℕ) : ℝ) * α)))
                    = ((longMu U w₁ : ℝ) : ℂ) * ((longMu U w₂ : ℝ) : ℂ) *
                        (phase (((m * w₁ : ℕ) : ℝ) * α) * phase (-(((m * w₂ : ℕ) : ℝ) * α))) := by ring
                  _ = ((longMu U w₁ : ℝ) : ℂ) * ((longMu U w₂ : ℝ) : ℂ) *
                        phase ((m : ℝ) * (((w₁ : ℝ) - (w₂ : ℝ)) * α)) := by rw [hph]
              · simp [hc1, hc2]
            · simp [hc1]
          rw [sum_congr rfl hpt_m, ← Complex.re_sum]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun w₂ _ => ?_
          rw [mul_sum, ← sum_filter]
          congr 1
          rw [hIj_eq]
          ext m
          simp only [mem_filter, mem_Icc, le_min_iff, and_assoc]
        rw [hre_id]
        refine (Complex.re_le_abs _).trans ?_
        rw [← Complex.norm_eq_abs]
        refine (norm_sum_le _ _).trans (sum_le_sum fun w₁ _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun w₂ _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlen_m : (((min B_j (min (M / w₁) (M / w₂)) + 1 - A_j : ℕ) : ℝ)) ≤ 2 * (D_j : ℝ) := by
          have hB_le : min B_j (min (M / w₁) (M / w₂)) ≤ 2 * D_j - 1 :=
            (min_le_left _ _).trans (min_le_right _ _)
          have hA_ge : 1 ≤ A_j := (show 1 ≤ U + 1 by omega).trans (le_max_left _ _)
          have hnat : min B_j (min (M / w₁) (M / w₂)) + 1 - A_j ≤ 2 * D_j := by omega
          exact_mod_cast hnat
        exact geom_phase_Icc_bound hlen_m (((w₁ : ℝ) - (w₂ : ℝ)) * α)
      -- Split `(w₁, w₂) ∈ S_W × S_W` into diagonal `w₁ = w₂` and off-diagonal `|w₁ - w₂| = d ∈ Icc 1 W_max`
      have hW_le_M : W_max ≤ M := Nat.div_le_self M D_j
      have hSW_sq : (∑ w ∈ S_W, |longMu U w| ^ 2) ≤ (W_max : ℝ) * (H M) ^ 3 := by
        have hsub : S_W ⊆ Icc 1 W_max := Icc_subset_Icc_left (by omega)
        have h1 : (∑ w ∈ S_W, |longMu U w| ^ 2) ≤ ∑ w ∈ Icc 1 W_max, (tau w) ^ 2 := by
          refine (sum_le_sum fun w _ =>
            pow_le_pow_left₀ (abs_nonneg _) (VaughanDivisors.long_le U w) 2).trans ?_
          exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        exact h1.trans ((VaughanDivisors.square W_max).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) (hmono hW_le_M) 3)
            (Nat.cast_nonneg W_max)))
      have hdouble_w : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, |longMu U w₁| * |longMu U w₂| *
          geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) ≤
          ((W_max : ℝ) * (H M) ^ 3) *
            (2 * (D_j : ℝ) + 2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) := by
        -- Split inner sum into `w₁ = w₂`, `w₂ < w₁`, `w₁ < w₂`
        have hsplit3 : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W, |longMu U w₁| * |longMu U w₂| *
            geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
            (∑ w ∈ S_W, |longMu U w| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) +
            2 * ∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
              |longMu U w₁| * |longMu U w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α) := by
          have hpair_eq : ∀ w₁ ∈ S_W,
              (∑ w₂ ∈ S_W, |longMu U w₁| * |longMu U w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
              (|longMu U w₁| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) +
              (∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
                |longMu U w₁| * |longMu U w₂| *
                  geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) +
              (∑ w₂ ∈ S_W.filter (fun w₂ => w₁ < w₂),
                |longMu U w₁| * |longMu U w₂| *
                  geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) := by
            intro w₁ hw₁
            simp only [sum_filter, ← sum_add_distrib]
            have heq_diag : |longMu U w₁| ^ 2 * geomBound (2 * (D_j : ℝ)) 0 =
                ∑ w₂ ∈ S_W, if w₂ = w₁ then |longMu U w₁| * |longMu U w₂| *
                  geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α) else 0 := by
              rw [sum_ite_eq', if_pos hw₁, sub_self, zero_mul, sq]
            rw [heq_diag, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun w₂ _ => ?_
            rcases lt_trichotomy w₂ w₁ with hlt | rfl | hgt
            · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
            · simp
            · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
          rw [sum_congr rfl hpair_eq, sum_add_distrib, sum_add_distrib]
          have hsym : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₁ < w₂),
              |longMu U w₁| * |longMu U w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
              ∑ w₂ ∈ S_W, ∑ w₁ ∈ S_W.filter (fun w₁ => w₁ < w₂),
                |longMu U w₂| * |longMu U w₁| *
                  geomBound (2 * (D_j : ℝ)) (((w₂ : ℝ) - (w₁ : ℝ)) * α) := by
            simp_rw [sum_filter]
            rw [sum_comm]
            refine sum_congr rfl fun w₂ _ => sum_congr rfl fun w₁ _ => ?_
            split_ifs with hlt
            · have hneg : ((w₁ : ℝ) - (w₂ : ℝ)) * α = -(((w₂ : ℝ) - (w₁ : ℝ)) * α) := by ring
              rw [hneg, geomBound_neg]
              ring
            · rfl
          rw [hsym]; ring
        rw [hsplit3]
        have hdiag_le : (∑ w ∈ S_W, |longMu U w| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) ≤
            ((W_max : ℝ) * (H M) ^ 3) * (2 * (D_j : ℝ)) := by
          have h1 : (∑ w ∈ S_W, |longMu U w| ^ 2 * geomBound (2 * (D_j : ℝ)) 0) ≤
              (∑ w ∈ S_W, |longMu U w| ^ 2) * (2 * (D_j : ℝ)) := by
            rw [sum_mul]
            exact sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (geomBound_le_left 0) (sq_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_right hSW_sq (by positivity))
        -- Reindex `w₂ < w₁` by `d = w₁ - w₂ ∈ Icc 1 W_max` and `w₂ ∈ S_W` with `w₂ + d ∈ S_W`
        have hoff_le : 2 * (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
            |longMu U w₁| * |longMu U w₂| *
              geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) ≤
            ((W_max : ℝ) * (H M) ^ 3) *
              (2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) := by
          let T_pairs := S_W.sigma (fun w₁ => S_W.filter (fun w₂ => w₂ < w₁))
          have hmaps_d : ∀ p ∈ T_pairs, p.1 - p.2 ∈ Icc 1 W_max := by
            intro p hp
            obtain ⟨hw₁, hw₂f⟩ := mem_sigma.mp hp
            obtain ⟨_, hlt⟩ := mem_filter.mp hw₂f
            have hw₁_hi := (mem_Icc.mp hw₁).2
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have hsig_eq : (∑ w₁ ∈ S_W, ∑ w₂ ∈ S_W.filter (fun w₂ => w₂ < w₁),
              |longMu U w₁| * |longMu U w₂| *
                geomBound (2 * (D_j : ℝ)) (((w₁ : ℝ) - (w₂ : ℝ)) * α)) =
              ∑ p ∈ T_pairs, |longMu U p.1| * |longMu U p.2| *
                geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α) :=
            (Finset.sum_sigma S_W (fun w₁ => S_W.filter (fun w₂ => w₂ < w₁))
              (fun p => |longMu U p.1| * |longMu U p.2| *
                geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α))).symm
          rw [hsig_eq, ← Finset.sum_fiberwise_of_maps_to hmaps_d, mul_sum, mul_sum, mul_sum]
          refine sum_le_sum fun d hd => ?_
          have hd_nn : 0 ≤ geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) :=
            geomBound_nonneg (by positivity) _
          have hfiber_d : 2 * (∑ p ∈ T_pairs.filter (fun p => p.1 - p.2 = d),
              |longMu U p.1| * |longMu U p.2| *
                geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α)) ≤
              (2 * ((W_max : ℝ) * (H M) ^ 3)) * geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) := by
            have hconst_d : ∀ p ∈ T_pairs.filter (fun p => p.1 - p.2 = d),
                |longMu U p.1| * |longMu U p.2| *
                  geomBound (2 * (D_j : ℝ)) (((p.1 : ℝ) - (p.2 : ℝ)) * α) =
                (|longMu U p.1| * |longMu U p.2|) *
                  geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) := by
              intro p hp
              obtain ⟨hpT, hpd⟩ := mem_filter.mp hp
              have hlt := (mem_filter.mp (mem_sigma.mp hpT).2).2
              have hsubR : (p.1 : ℝ) - (p.2 : ℝ) = (d : ℝ) := by
                rw [← hpd, Nat.cast_sub hlt.le]
              rw [hsubR]
            rw [sum_congr rfl hconst_d, ← sum_mul, ← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hd_nn
            -- Use `2 * |a| * |b| ≤ |a|^2 + |b|^2` and injectivity of `p ↦ p.1` and `p ↦ p.2` into `S_W`
            rw [mul_sum]
            have h2ab : ∀ p ∈ T_pairs.filter (fun p => p.1 - p.2 = d),
                2 * (|longMu U p.1| * |longMu U p.2|) ≤
                  |longMu U p.1| ^ 2 + |longMu U p.2| ^ 2 := by
              intro p _
              nlinarith [sq_nonneg (|longMu U p.1| - |longMu U p.2|)]
            refine (sum_le_sum h2ab).trans ?_
            rw [sum_add_distrib]
            let F_d := T_pairs.filter (fun p => p.1 - p.2 = d)
            have hinj_fst : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1) F_d := by
              intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq
              obtain ⟨hp₁T, hd₁⟩ := mem_filter.mp hp₁
              obtain ⟨hp₂T, hd₂⟩ := mem_filter.mp hp₂
              have hlt₁ := (mem_filter.mp (mem_sigma.mp hp₁T).2).2
              have hlt₂ := (mem_filter.mp (mem_sigma.mp hp₂T).2).2
              have heq2 : p₁.2 = p₂.2 := by omega
              rcases p₁ with ⟨a₁, b₁⟩
              rcases p₂ with ⟨a₂, b₂⟩
              dsimp only at heq heq2
              subst heq heq2; rfl
            have hinj_snd : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.2) F_d := by
              intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq
              obtain ⟨hp₁T, hd₁⟩ := mem_filter.mp hp₁
              obtain ⟨hp₂T, hd₂⟩ := mem_filter.mp hp₂
              have hlt₁ := (mem_filter.mp (mem_sigma.mp hp₁T).2).2
              have hlt₂ := (mem_filter.mp (mem_sigma.mp hp₂T).2).2
              have heq1 : p₁.1 = p₂.1 := by omega
              rcases p₁ with ⟨a₁, b₁⟩
              rcases p₂ with ⟨a₂, b₂⟩
              dsimp only at heq heq1
              subst heq heq1; rfl
            have hsub_fst : F_d.image (fun p : Σ _ : ℕ, ℕ => p.1) ⊆ S_W := by
              intro w hw
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
              exact (mem_sigma.mp (mem_filter.mp hp).1).1
            have hsub_snd : F_d.image (fun p : Σ _ : ℕ, ℕ => p.2) ⊆ S_W := by
              intro w hw
              obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
              exact (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).2).1
            have hs1 : (∑ p ∈ F_d, |longMu U p.1| ^ 2) ≤ (W_max : ℝ) * (H M) ^ 3 := by
              rw [← sum_image (f := fun w => |longMu U w| ^ 2) hinj_fst]
              exact (sum_le_sum_of_subset_of_nonneg hsub_fst fun _ _ _ => sq_nonneg _).trans hSW_sq
            have hs2 : (∑ p ∈ F_d, |longMu U p.2| ^ 2) ≤ (W_max : ℝ) * (H M) ^ 3 := by
              rw [← sum_image (f := fun w => |longMu U w| ^ 2) hinj_snd]
              exact (sum_le_sum_of_subset_of_nonneg hsub_snd fun _ _ _ => sq_nonneg _).trans hSW_sq
            change (∑ p ∈ F_d, _) + (∑ p ∈ F_d, _) ≤ _
            linarith
          linarith
        linarith
      -- Apply `vinogradov_linear` on `d ∈ Icc 1 W_max` (`2 * W_max ≤ Q`)
      have h2W_Q : 2 * W_max ≤ Q := by omega
      have hv_lin := vinogradov_linear hq hQ1 h2W_Q (by positivity : 0 ≤ 2 * (D_j : ℝ)) hcop happrox
      have hDW_le : (D_j : ℝ) * (W_max : ℝ) ≤ (M : ℝ) := by
        unfold W_max
        rw [mul_comm]
        exact_mod_cast Nat.div_mul_le_self M D_j
      have hsq_final : ‖∑ m ∈ I_j, ((moebius m : ℝ) : ℂ) * G_m m‖ ^ 2 ≤ B_II ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        refine htri_cs.trans ((mul_le_mul_of_nonneg_left (hexpand_sq.trans hdouble_w)
          (by positivity)).trans ?_)
        have hv2 : 2 * (∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) ≤
            H M * (4 * (W_max : ℝ) * (D_j : ℝ) / q + 4 * (W_max : ℝ) + 4 * (q : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hv_lin zero_le_two
          have hrw1 : 2 * ((W_max : ℝ) * (2 * (D_j : ℝ)) / q +
              2 * ((W_max : ℝ) + q) * (1 + Real.log q)) =
              4 * (W_max : ℝ) * (D_j : ℝ) / q +
              4 * ((W_max : ℝ) + q) * (1 + Real.log q) := by ring
          rw [hrw1] at h1
          have hA : 4 * (W_max : ℝ) * (D_j : ℝ) / q ≤ H M * (4 * (W_max : ℝ) * (D_j : ℝ) / q) :=
            le_mul_of_one_le_left (by positivity) hHM1
          have hB : 4 * ((W_max : ℝ) + q) * (1 + Real.log q) ≤
              4 * ((W_max : ℝ) + q) * H M :=
            mul_le_mul_of_nonneg_left hHq_le (by positivity)
          linarith
        have hWD_M : 4 * (W_max : ℝ) * (D_j : ℝ) / q ≤ 4 * (M : ℝ) / q := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
        have hW_R : (W_max : ℝ) ≤ 2 * ((M / U + 1 : ℕ) : ℝ) := by exact_mod_cast hW_le_2MU
        have hDj_R : (D_j : ℝ) ≤ ((M / U : ℕ) : ℝ) := by exact_mod_cast hDj_le_MU
        have hinner_le : 2 * (D_j : ℝ) +
            2 * (∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) ≤
            H M * (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
              8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) := by
          have hD_HM : 2 * (D_j : ℝ) ≤ H M * (2 * ((M / U : ℕ) : ℝ)) :=
            (mul_le_mul_of_nonneg_left hDj_R zero_le_two).trans
              (le_mul_of_one_le_left (by positivity) hHM1)
          have hHM_nn : 0 ≤ H M := hpos M
          have hW_HM : H M * (4 * (W_max : ℝ)) ≤ H M * (8 * ((M / U + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hW_R]) hHM_nn
          have hWD_HM : H M * (4 * (W_max : ℝ) * (D_j : ℝ) / q) ≤ H M * (4 * (M : ℝ) / q) :=
            mul_le_mul_of_nonneg_left hWD_M hHM_nn
          linarith only [hv2, hD_HM, hW_HM, hWD_HM]
        have houter_le : (2 * (D_j : ℝ)) * ((W_max : ℝ) * (H M) ^ 3) ≤
            2 * (M : ℝ) * (H M) ^ 3 := by
          have h1 : (2 * (D_j : ℝ)) * (W_max : ℝ) ≤ 2 * (M : ℝ) := by linarith only [hDW_le]
          calc (2 * (D_j : ℝ)) * ((W_max : ℝ) * (H M) ^ 3)
              = ((2 * (D_j : ℝ)) * (W_max : ℝ)) * (H M) ^ 3 := by ring
            _ ≤ (2 * (M : ℝ)) * (H M) ^ 3 :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg (hpos M) 3)
        have hinner_nn : 0 ≤ 2 * (D_j : ℝ) +
            2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α) :=
          add_nonneg (by positivity)
            (mul_nonneg zero_le_two (sum_nonneg fun _ _ => geomBound_nonneg (by positivity) _))
        calc (2 * (D_j : ℝ)) * (((W_max : ℝ) * (H M) ^ 3) *
              (2 * (D_j : ℝ) + 2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)))
            = ((2 * (D_j : ℝ)) * ((W_max : ℝ) * (H M) ^ 3)) *
                (2 * (D_j : ℝ) + 2 * ∑ d ∈ Icc 1 W_max, geomBound (2 * (D_j : ℝ)) ((d : ℝ) * α)) := by
                ring
          _ ≤ (2 * (M : ℝ) * (H M) ^ 3) *
                (H M * (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) :=
              mul_le_mul houter_le hinner_le hinner_nn (by positivity)
          _ = 2 * ((M : ℝ) * (H M) ^ 4 *
                (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) := by ring
          _ ≤ 32 * (M : ℝ) * (H M) ^ 4 *
                (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) := by
              have hnn_rhs : 0 ≤ (M : ℝ) * (H M) ^ 4 *
                (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (hpos M) 4))
                  (add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
                    (by positivity)) (by positivity))
              rw [mul_assoc 32, mul_assoc (32 : ℝ) ((M : ℝ) * (H M) ^ 4)]
              exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 32) hnn_rhs
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hBII_nn]
      exact Real.sqrt_le_sqrt hsq_final
  · rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/- ### 5. Unconditional Davenport's Theorem & Paper 7 Unconditional Corollaries -/

/-- Unconditional ZFC proof of `Paper7Joint.Davenport` (Davenport 1937):
    for every `b > 0`, `sup_{α ∈ [0, 1]} ‖∑_{n=1}^M μ(n) e(n α)‖ ≪_b M / (log M)^b`. -/
theorem unconditional_davenport : Paper7Joint.Davenport := by
  intro b hb
  let B₀ : ℝ := 2 * b + 12
  have hB₀_pos : 0 < B₀ := by unfold B₀; positivity
  let b_sw : ℝ := b + 3 * B₀
  have hbsw_pos : 0 < b_sw := by unfold b_sw; positivity
  obtain ⟨H_sw, hH_sw, hsw⟩ := all_char_mobius_prefix_sw hbsw_pos hB₀_pos
  refine ⟨17 * H_sw + 1000, by positivity, ?_⟩
  filter_upwards [hsw, absorb b, eventually_ge_atTop 64,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)),
    SquareScales.margin B₀ (1 / 6) (by norm_num),
    SquareScales.margin (2 * b + 12) (1 / 3) (by norm_num)] with M hM_sw hx hM64 hl4 hmarg6 hmarg3
  change 4 ≤ Real.log M at hl4
  intro α _
  have hM3 : 3 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hl_pos : 0 < Real.log M := by linarith
  have hHM_le : H M ≤ 2 * Real.log M := by unfold H; linarith
  let L_B : ℝ := (Real.log M) ^ B₀
  have hLB_ge1 : 1 ≤ L_B := Real.one_le_rpow (by linarith) hB₀_pos.le
  have hLB_pos : 0 < L_B := by positivity
  -- Set Dirichlet parameter `Q := ⌊M / (log M)^B₀⌋₊` and Vaughan parameter `U := ⌊M^(1/3)⌋₊`
  let Q : ℕ := ⌊(M : ℝ) / L_B⌋₊
  let U : ℕ := ⌊(M : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hLB_le_M6 : L_B ≤ (M : ℝ) ^ (1 / 6 : ℝ) / 2 := hmarg6
  have hM16_ge2 : (2 : ℝ) ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by
    have h64 : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM64
    have h64_16 : (64 : ℝ) ^ (1 / 6 : ℝ) ≤ (M : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
    have h2_64 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      norm_num
    linarith
  have hM56 : (M : ℝ) ^ (5 / 6 : ℝ) * (M : ℝ) ^ (1 / 6 : ℝ) = (M : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hQ_lo : (M : ℝ) / (2 * L_B) ≤ (Q : ℝ) := by
    have hdiv_ge2 : (2 : ℝ) ≤ (M : ℝ) / L_B := by
      rw [le_div_iff₀ hLB_pos]
      have h1 : 2 * L_B ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by linarith
      have hM16_le_M : (M : ℝ) ^ (1 / 6 : ℝ) ≤ (M : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
      linarith
    have hfl := (Nat.lt_floor_add_one ((M : ℝ) / L_B)).le
    change (M : ℝ) / L_B ≤ (Q : ℝ) + 1 at hfl
    have hhalf_eq : (M : ℝ) / L_B = 2 * ((M : ℝ) / (2 * L_B)) := by field_simp; ring
    have hge1 : 1 ≤ (M : ℝ) / (2 * L_B) := by linarith
    linarith
  have hQ_hi : (Q : ℝ) ≤ (M : ℝ) / L_B := Nat.floor_le (by positivity)
  have hQM : Q ≤ M := by
    have : (Q : ℝ) ≤ (M : ℝ) := hQ_hi.trans (div_le_self hM_pos.le hLB_ge1)
    exact_mod_cast this
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) / (2 * L_B) := by
      rw [one_le_div (by positivity)]
      have h2 : 2 * L_B ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by linarith
      have h3 : (M : ℝ) ^ (1 / 6 : ℝ) ≤ (M : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
      linarith
    exact_mod_cast h1.trans hQ_lo
  obtain ⟨q, a, hq1, hqQ, hcop, happrox⟩ := dirichlet_approx α hQ1
  by_cases hmaj : (q : ℝ) ≤ L_B
  · -- MAJOR ARC: `1 ≤ q ≤ (log M)^B₀`
    let β : ℝ := α - (a : ℝ) / q
    have htw_split : ∀ n : ℕ, twist α n = twist ((a : ℝ) / q) n * phase ((n : ℝ) * β) := by
      intro n
      unfold twist
      rw [mul_assoc, ReflectionWave.add]
      congr 2
      unfold β; ring
    simp_rw [htw_split]
    let K_rat : ℝ := (q : ℝ) ^ 2 * (H_sw * scale M b_sw)
    have hK_nn : 0 ≤ K_rat := by
      unfold K_rat UniformTransfer.scale; positivity
    have hrat_pref : ∀ t ≤ M, ‖∑ n ∈ Icc 1 t, twist ((a : ℝ) / q) n‖ ≤ K_rat := by
      intro t ht
      exact rational_mobius_sum_bound hq1 a (by unfold UniformTransfer.scale; positivity)
        (fun χ u hu => hM_sw q hq1 hmaj χ u (hu.trans ht))
    have habel := abel_phase_sum (twist ((a : ℝ) / q)) M β hK_nn hrat_pref
    have hβ_le : (M : ℝ) * |β| ≤ 2 * L_B := by
      have hqR_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have h1 : |β| ≤ 1 / (Q : ℝ) :=
        happrox.trans (one_div_le_one_div_of_le (by positivity)
          (le_mul_of_one_le_left (by positivity) hqR_ge1))
      calc (M : ℝ) * |β| ≤ (M : ℝ) * (1 / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hM_pos.le
        _ ≤ (M : ℝ) * (1 / ((M : ℝ) / (2 * L_B))) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hQ_lo) hM_pos.le
        _ = 2 * L_B := by field_simp
    have hpi_le : 1 + 2 * Real.pi * ((M : ℝ) * |β|) ≤ 17 * L_B := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have h1 : 2 * Real.pi * ((M : ℝ) * |β|) ≤ 2 * 4 * (2 * L_B) :=
        mul_le_mul (by linarith only [hpi4]) hβ_le (by positivity) (by norm_num)
      linarith only [h1, hLB_ge1]
    refine (habel.trans ?_).trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1000))
        (by unfold UniformTransfer.scale; positivity))
    rw [mul_assoc (2 * Real.pi)]
    refine (mul_le_mul_of_nonneg_left hpi_le hK_nn).trans ?_
    have hq2_le : (q : ℝ) ^ 2 ≤ L_B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hmaj 2
    calc K_rat * (17 * L_B)
        = (q : ℝ) ^ 2 * L_B * (17 * H_sw * scale M b_sw) := by unfold K_rat; ring
      _ ≤ L_B ^ 2 * L_B * (17 * H_sw * scale M b_sw) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq2_le hLB_pos.le)
            (by unfold UniformTransfer.scale; positivity)
      _ = 17 * H_sw * scale M b := by
          unfold L_B b_sw UniformTransfer.scale
          have h3B : ((Real.log M) ^ B₀) ^ 2 * (Real.log M) ^ B₀ = (Real.log M) ^ (3 * B₀) := by
            rw [sq, ← Real.rpow_add hl_pos, ← Real.rpow_add hl_pos]
            ring_nf
          rw [h3B, Real.rpow_add hl_pos]
          field_simp
          ring
  · -- MINOR ARC: `(log M)^B₀ < q ≤ Q ≤ M / (log M)^B₀`
    have hq_gt : L_B < (q : ℝ) := not_le.mp hmaj
    have hq_hi : (q : ℝ) ≤ (M : ℝ) / L_B := (by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans hQ_hi
    -- Bounds on `U = ⌊M^(1/3)⌋₊`
    have hM13_ge4 : (4 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
      have hsq13 : (M : ℝ) ^ (1 / 3 : ℝ) = ((M : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le]; norm_num
      rw [hsq13]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ ((M : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le_two hM16_ge2 2
    have hU_hi : (U : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hU_lo : (M : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (U : ℝ) := by
      have hfl := (Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 3 : ℝ))).le
      change (M : ℝ) ^ (1 / 3 : ℝ) ≤ (U : ℝ) + 1 at hfl
      linarith only [hfl, hM13_ge4]
    have hU1 : 1 ≤ U := by
      have h2U : (2 : ℝ) ≤ (U : ℝ) := by linarith only [hU_lo, hM13_ge4]
      exact_mod_cast (show (1 : ℝ) ≤ U by linarith only [h2U])
    have hU2_R : ((U * U : ℕ) : ℝ) ≤ (M : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Nat.cast_mul]
      calc (U : ℝ) * U ≤ (M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul hU_hi hU_hi (Nat.cast_nonneg U) (by positivity)
        _ = (M : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
    have hU2_M : U * U ≤ M := by
      have : ((U * U : ℕ) : ℝ) ≤ (M : ℝ) := hU2_R.trans (by
        conv_rhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num))
      exact_mod_cast this
    have hUM : U ≤ M := (Nat.le_mul_of_pos_right U hU1).trans hU2_M
    have hMU_R : ((M / U : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ (2 / 3 : ℝ) := by
      refine Nat.cast_div_le.trans ?_
      have hM_split : (M : ℝ) = (M : ℝ) ^ (2 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      rw [div_le_iff₀ (by positivity)]
      conv_lhs => rw [hM_split]
      have h2U_13 : (M : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (U : ℝ) := by linarith only [hU_lo]
      calc (M : ℝ) ^ (2 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ)
          ≤ (M : ℝ) ^ (2 / 3 : ℝ) * (2 * (U : ℝ)) :=
            mul_le_mul_of_nonneg_left h2U_13 (by positivity)
        _ = 2 * (M : ℝ) ^ (2 / 3 : ℝ) * (U : ℝ) := by ring
    have hM23_ge16 : (16 : ℝ) ≤ (M : ℝ) ^ (2 / 3 : ℝ) := by
      have hsq23 : (M : ℝ) ^ (2 / 3 : ℝ) = ((M : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_mul hM_pos.le]; norm_num
      rw [hsq23]
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ ((M : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hM13_ge4 2
    -- Check `4 * (U * U) ≤ Q` and `4 * (M / U + 1) ≤ Q`
    have hM23_le_Q : 12 * (M : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) := by
      have hQ_from_56 : (M : ℝ) ^ (5 / 6 : ℝ) ≤ (Q : ℝ) := by
        refine le_trans ?_ hQ_lo
        rw [le_div_iff₀ (by positivity)]
        have h2LB : 2 * L_B ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by linarith only [hLB_le_M6]
        calc (M : ℝ) ^ (5 / 6 : ℝ) * (2 * L_B)
            ≤ (M : ℝ) ^ (5 / 6 : ℝ) * (M : ℝ) ^ (1 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_left h2LB (by positivity)
          _ = (M : ℝ) := hM56
      have h12_le : (12 : ℝ) ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by
        have hLB_ge12 : (12 : ℝ) ≤ L_B := by
          have hB12 : (12 : ℝ) ≤ B₀ := by unfold B₀; linarith only [hb]
          calc (12 : ℝ) ≤ (4 : ℝ) ^ (12 : ℝ) := by
                rw [show (12 : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
            _ ≤ (Real.log M) ^ (12 : ℝ) := Real.rpow_le_rpow (by norm_num) hl4 (by norm_num)
            _ ≤ (Real.log M) ^ B₀ := Real.rpow_le_rpow_of_exponent_le (by linarith only [hl4]) hB12
        linarith only [hLB_ge12, hLB_le_M6]
      have h56_split : (M : ℝ) ^ (5 / 6 : ℝ) = (M : ℝ) ^ (1 / 6 : ℝ) * (M : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      refine (mul_le_mul_of_nonneg_right h12_le (by positivity)).trans ?_
      rw [← h56_split]
      exact hQ_from_56
    have hDQ : 4 * (U * U) ≤ Q := by
      have : (4 * ((U * U : ℕ) : ℝ)) ≤ (Q : ℝ) := by linarith only [hU2_R, hM23_ge16, hM23_le_Q]
      exact_mod_cast this
    have hWU_Q : 4 * (M / U + 1) ≤ Q := by
      have : 4 * (((M / U : ℕ) : ℝ) + 1) ≤ (Q : ℝ) := by linarith only [hMU_R, hM23_ge16, hM23_le_Q]
      exact_mod_cast this
    -- Split `∑_{n=1}^M twist α n` by `vaughan_mu_identity U U n`
    have hv_sum : (∑ n ∈ Icc 1 M, twist α n) =
        (∑ n ∈ Icc 1 M, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 M, ((muTypeI U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) := by
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      unfold twist
      rw [vaughan_mu_identity U U n]
      push_cast; ring
    rw [hv_sum]
    have hnorm3 : ‖(∑ n ∈ Icc 1 M, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 M, ((muTypeI U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α))‖ ≤
        ‖∑ n ∈ Icc 1 M, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Icc 1 M, ((muTypeI U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    -- Bound all three minor-arc branches in terms of `scale M b = M / (log M)^b`
    have hM23_over_LB : (M : ℝ) ^ (2 / 3 : ℝ) ≤ (M : ℝ) / L_B := by
      rw [le_div_iff₀ hLB_pos]
      have hLB_M13 : L_B ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
        unfold L_B B₀
        unfold SquareScales.root at hmarg3
        have : 0 ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by positivity
        linarith
      calc (M : ℝ) ^ (2 / 3 : ℝ) * L_B
          ≤ (M : ℝ) ^ (2 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hLB_M13 (by positivity)
        _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
    have hLB_scale : (M : ℝ) / L_B = scale M (2 * b + 12) := rfl
    -- Note `scale M b = (log M)^(b + 12) * scale M (2 * b + 12)`? Wait: `B₀ = 2 * b + 12`,
    -- and inside `sqrt` we have `M^2 / L_B`, whose square root is `M / L_B^(1/2) = M / (log M)^(b + 6)`,
    -- times `(log M)^3 = M / (log M)^(b + 3) ≤ scale M b`.
    have hsqrt_LB : Real.sqrt ((M : ℝ) ^ 2 / L_B) * (Real.log M) ^ 3 ≤ scale M b := by
      have hrw : (M : ℝ) ^ 2 / L_B = ((M : ℝ) / (Real.log M) ^ (b + 6)) ^ 2 := by
        have hden : ((Real.log M) ^ (b + 6)) ^ 2 = L_B := by
          rw [sq, ← Real.rpow_add hl_pos]
          unfold L_B B₀
          congr 1; ring
        rw [div_pow, hden]
      rw [hrw, Real.sqrt_sq (by positivity)]
      unfold UniformTransfer.scale
      rw [show b + 6 = b + 3 + 3 by ring, Real.rpow_add hl_pos (b + 3) 3,
        show (Real.log M) ^ (3 : ℝ) = (Real.log M) ^ 3 by norm_cast]
      have h1 : (M : ℝ) / ((Real.log M) ^ (b + 3) * (Real.log M) ^ 3) * (Real.log M) ^ 3 =
          (M : ℝ) / (Real.log M) ^ (b + 3) := by
        field_simp; ring
      rw [h1, Real.rpow_add hl_pos b 3]
      exact div_le_div_of_nonneg_left hM_pos.le (by positivity)
        (le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by linarith) (by norm_num)))
    -- 1. `S_small`
    have hB_sm : ‖∑ n ∈ Icc 1 M, ((muSmall U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
        2 * scale M b := by
      refine (minor_small_bound α).trans ?_
      have hU_M23 : (U : ℝ) ≤ (M : ℝ) ^ (2 / 3 : ℝ) :=
        hU_hi.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num))
      have hMLB_le : (M : ℝ) / L_B ≤ scale M b := by
        unfold L_B B₀ UniformTransfer.scale
        exact div_le_div_of_nonneg_left hM_pos.le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      linarith only [hU_M23, hM23_over_LB, hMLB_le]
    -- 2. `S_I`
    have hB_I : ‖∑ n ∈ Icc 1 M, ((muTypeI U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
        300 * scale M b := by
      refine (minor_typeI_bound hM3 hU1 hU2_M hq1 hqQ hQM hDQ hcop happrox).trans ?_
      have hlog_cnt : (Nat.log 2 (U * U) + 1 : ℝ) ≤ 3 * Real.log M := by
        have hle : Nat.log 2 (U * U) ≤ Nat.log 2 M := Nat.log_mono_right hU2_M
        exact (add_le_add_right (by exact_mod_cast hle) 1).trans
          (nat_log2_succ_le_three_log (by linarith))
      have hrad_I : 16 * (H M) ^ 4 *
          (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M) ≤
          (100 * (Real.log M) ^ 2) ^ 2 * ((M : ℝ) ^ 2 / L_B) := by
        have hq_inv : 4 * (M : ℝ) ^ 2 / q ≤ 4 * ((M : ℝ) ^ 2 / L_B) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (sq_nonneg _) hLB_pos hq_gt.le) (by norm_num)
        have hU2M_le : 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) ≤ 8 * ((M : ℝ) ^ 2 / L_B) := by
          have h1 : ((U * U : ℕ) : ℝ) * (M : ℝ) ≤ ((M : ℝ) / L_B) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (hU2_R.trans hM23_over_LB) hM_pos.le
          have h2 : ((M : ℝ) / L_B) * (M : ℝ) = (M : ℝ) ^ 2 / L_B := by ring
          rw [h2] at h1
          linarith
        have hqM_le : 4 * (q : ℝ) * (M : ℝ) ≤ 4 * ((M : ℝ) ^ 2 / L_B) := by
          have h1 : (q : ℝ) * (M : ℝ) ≤ ((M : ℝ) / L_B) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hq_hi hM_pos.le
          have h2 : ((M : ℝ) / L_B) * (M : ℝ) = (M : ℝ) ^ 2 / L_B := by ring
          rw [h2] at h1
          linarith
        have hH4 : 16 * (H M) ^ 4 ≤ 256 * (Real.log M) ^ 4 := by
          calc 16 * (H M) ^ 4 ≤ 16 * (2 * Real.log M) ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos M) hHM_le 4) (by norm_num)
            _ = 256 * (Real.log M) ^ 4 := by ring
        have hsum3 : 4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M ≤
            16 * ((M : ℝ) ^ 2 / L_B) := by linarith only [hq_inv, hU2M_le, hqM_le]
        calc 16 * (H M) ^ 4 *
              (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M)
            ≤ (256 * (Real.log M) ^ 4) * (16 * ((M : ℝ) ^ 2 / L_B)) :=
              mul_le_mul hH4 hsum3 (by positivity) (by positivity)
          _ = 4096 * (Real.log M) ^ 4 * ((M : ℝ) ^ 2 / L_B) := by ring
          _ ≤ (100 * (Real.log M) ^ 2) ^ 2 * ((M : ℝ) ^ 2 / L_B) := by
              have : (100 * (Real.log M) ^ 2) ^ 2 = 10000 * (Real.log M) ^ 4 := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      have hsq_I : Real.sqrt (16 * (H M) ^ 4 *
          (4 * (M : ℝ) ^ 2 / q + 8 * ((U * U : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * M)) ≤
          100 * (Real.log M) ^ 2 * Real.sqrt ((M : ℝ) ^ 2 / L_B) := by
        refine (Real.sqrt_le_sqrt hrad_I).trans ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc (Nat.log 2 (U * U) + 1 : ℝ) * Real.sqrt _
          ≤ (3 * Real.log M) * (100 * (Real.log M) ^ 2 * Real.sqrt ((M : ℝ) ^ 2 / L_B)) :=
            mul_le_mul hlog_cnt hsq_I (Real.sqrt_nonneg _) (by positivity)
        _ = 300 * (Real.sqrt ((M : ℝ) ^ 2 / L_B) * (Real.log M) ^ 3) := by ring
        _ ≤ 300 * scale M b := mul_le_mul_of_nonneg_left hsqrt_LB (by norm_num)
    -- 3. `S_II`
    have hB_II : ‖∑ n ∈ Icc 1 M, ((muTypeII U U n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
        600 * scale M b := by
      refine (minor_typeII_bound hM3 hU1 hUM hq1 hqQ hQM hWU_Q hcop happrox).trans ?_
      have hlog_cnt : (Nat.log 2 M + 1 : ℝ) ≤ 3 * Real.log M :=
        nat_log2_succ_le_three_log (by linarith)
      have hrad_II : 32 * (M : ℝ) * (H M) ^ 4 *
          (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
            8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ)) ≤
          (200 * (Real.log M) ^ 2) ^ 2 * ((M : ℝ) ^ 2 / L_B) := by
        have hMU1_le : ((M / U + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) ^ (2 / 3 : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith only [hMU_R, hM23_ge16]
        have hsum4 : 2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
            8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ) ≤ 36 * ((M : ℝ) / L_B) := by
          have h1 : 2 * ((M / U : ℕ) : ℝ) ≤ 4 * ((M : ℝ) / L_B) := by
            linarith only [hMU_R, hM23_over_LB]
          have h2 : 4 * (M : ℝ) / q ≤ 4 * ((M : ℝ) / L_B) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hM_pos.le hLB_pos hq_gt.le) (by norm_num)
          have h3 : 8 * ((M / U + 1 : ℕ) : ℝ) ≤ 24 * ((M : ℝ) / L_B) := by
            linarith only [hMU1_le, hM23_over_LB]
          have h4 : 4 * (q : ℝ) ≤ 4 * ((M : ℝ) / L_B) := by linarith only [hq_hi]
          linarith only [h1, h2, h3, h4]
        have hH4 : 32 * (H M) ^ 4 ≤ 512 * (Real.log M) ^ 4 := by
          calc 32 * (H M) ^ 4 ≤ 32 * (2 * Real.log M) ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos M) hHM_le 4) (by norm_num)
            _ = 512 * (Real.log M) ^ 4 := by ring
        calc 32 * (M : ℝ) * (H M) ^ 4 *
              (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ))
            = (32 * (H M) ^ 4) * ((M : ℝ) *
                (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
                  8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) := by ring
          _ ≤ (512 * (Real.log M) ^ 4) * ((M : ℝ) * (36 * ((M : ℝ) / L_B))) :=
              mul_le_mul hH4 (mul_le_mul_of_nonneg_left hsum4 hM_pos.le)
                (by positivity) (by positivity)
          _ = 18432 * (Real.log M) ^ 4 * ((M : ℝ) ^ 2 / L_B) := by ring
          _ ≤ (200 * (Real.log M) ^ 2) ^ 2 * ((M : ℝ) ^ 2 / L_B) := by
              have : (200 * (Real.log M) ^ 2) ^ 2 = 40000 * (Real.log M) ^ 4 := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      have hsq_II : Real.sqrt (32 * (M : ℝ) * (H M) ^ 4 *
          (2 * ((M / U : ℕ) : ℝ) + 4 * (M : ℝ) / q +
            8 * ((M / U + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) ≤
          200 * (Real.log M) ^ 2 * Real.sqrt ((M : ℝ) ^ 2 / L_B) := by
        refine (Real.sqrt_le_sqrt hrad_II).trans ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      calc (Nat.log 2 M + 1 : ℝ) * Real.sqrt _
          ≤ (3 * Real.log M) * (200 * (Real.log M) ^ 2 * Real.sqrt ((M : ℝ) ^ 2 / L_B)) :=
            mul_le_mul hlog_cnt hsq_II (Real.sqrt_nonneg _) (by positivity)
        _ = 600 * (Real.sqrt ((M : ℝ) ^ 2 / L_B) * (Real.log M) ^ 3) := by ring
        _ ≤ 600 * scale M b := mul_le_mul_of_nonneg_left hsqrt_LB (by norm_num)
    have hs_nn : 0 ≤ scale M b := by unfold UniformTransfer.scale; positivity
    have hH_nn : 0 ≤ 17 * H_sw * scale M b := by positivity
    rw [add_mul]
    linarith only [hnorm3, hB_sm, hB_I, hB_II, hs_nn, hH_nn]

/-- Unconditional ZFC proof of `MobiusInputs.logarithmic` across all real `x ≥ 3` and `α ∈ ℝ`. -/
theorem unconditional_mobius_logarithmic : MobiusInputs.logarithmic := by
  intro A hA
  obtain ⟨C₀, hC₀, hdav⟩ := unconditional_davenport A hA
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hdav
  let M_cap : ℕ := max 3 M₀
  let C : ℝ := max 1 (max ((2 : ℝ) ^ A * C₀) ((Real.log ((M_cap + 1 : ℕ) : ℝ)) ^ A))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x α hx3
  have htw_eq : (∑ n ∈ Icc 1 ⌊x⌋₊, ((moebius n : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α * (n : ℝ) : ℝ) : ℂ))) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, twist (Int.fract α) n := by
    refine sum_congr rfl fun n _ => ?_
    rw [← MobiusInputs.identify α n]
    unfold twist
    congr 1
    have hfr : (n : ℝ) * α = (n : ℝ) * Int.fract α + (((n : ℤ) * ⌊α⌋ : ℤ) : ℝ) := by
      unfold Int.fract; push_cast; ring
    rw [hfr, phase_add_int]
  rw [htw_eq]
  let M : ℕ := ⌊x⌋₊
  have hM3 : 3 ≤ M := Nat.le_floor hx3
  have hx_pos : 0 < x := by linarith
  have hlx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hlarge : M_cap ≤ M
  · have hM_ge : M₀ ≤ M := (le_max_right 3 M₀).trans hlarge
    have hfr_mem : Int.fract α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg α, (Int.fract_lt_one α).le⟩
    have hbound_M := hM₀ M hM_ge (Int.fract α) hfr_mem
    refine hbound_M.trans ?_
    have hMx : (M : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_2M : x ≤ 2 * (M : ℝ) := by
      have h1 : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
      have h3R : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      linarith
    have hl2_le_lM : Real.log 2 ≤ Real.log (M : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (show 2 ≤ M by omega))
    have hlM_pos : 0 < Real.log (M : ℝ) :=
      lt_of_lt_of_le (Real.log_pos one_lt_two) hl2_le_lM
    have hlx_le : Real.log x ≤ 2 * Real.log (M : ℝ) := by
      have h1 := Real.log_le_log hx_pos hx_lt_2M
      rw [Real.log_mul two_ne_zero (by positivity)] at h1
      linarith
    have hrpow_x : (Real.log x) ^ A ≤ (2 : ℝ) ^ A * (Real.log (M : ℝ)) ^ A :=
      (Real.rpow_le_rpow hlx_pos.le hlx_le hA.le).trans_eq
        (Real.mul_rpow zero_le_two hlM_pos.le)
    have hscale_le : C₀ * scale M A ≤ ((2 : ℝ) ^ A * C₀) * x / (Real.log x) ^ A := by
      unfold UniformTransfer.scale
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc C₀ * (M : ℝ) * (Real.log x) ^ A
          ≤ C₀ * x * ((2 : ℝ) ^ A * (Real.log (M : ℝ)) ^ A) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMx hC₀) hrpow_x (by positivity) (by positivity)
        _ = (2 : ℝ) ^ A * C₀ * x * (Real.log (M : ℝ)) ^ A := by ring
    refine hscale_le.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) hx_pos.le
  · -- Small `3 ≤ ⌊x⌋₊ < M_cap`, so `x < M_cap + 1`
    have hlt_cap : M < M_cap := not_lt.mp (by omega) |>.lt_of_ne (by omega)
    have hx_lt_cap1 : x ≤ ((M_cap + 1 : ℕ) : ℝ) := by
      have h1 : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (M : ℝ) + 1 ≤ ((M_cap + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact_mod_cast Nat.succ_le_succ (not_le.mp hlarge).le
      linarith
    have htriv : ‖∑ n ∈ Icc 1 M, twist (Int.fract α) n‖ ≤ x := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ n ∈ Icc 1 M, ‖twist (Int.fract α) n‖)
          ≤ ∑ _n ∈ Icc 1 M, (1 : ℝ) := by
            refine sum_le_sum fun n _ => ?_
            unfold twist
            rw [norm_mul, ReflectionWave.modulus, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact_mod_cast abs_moebius_le_one
        _ = (M : ℝ) := by simp
        _ ≤ x := Nat.floor_le hx_pos.le
    refine htriv.trans ?_
    have hl_le : (Real.log x) ^ A ≤ (Real.log ((M_cap + 1 : ℕ) : ℝ)) ^ A :=
      Real.rpow_le_rpow hlx_pos.le (Real.log_le_log hx_pos hx_lt_cap1) hA.le
    have hC_ge : (Real.log ((M_cap + 1 : ℕ) : ℝ)) ^ A ≤ C :=
      (le_max_right _ _).trans (le_max_right 1 _)
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hl_le.trans hC_ge) hx_pos.le).trans_eq (mul_comm _ _)

/-- Unconditional ZFC proof of `Paper7Davenport.PrefixBound`. -/
theorem unconditional_prefix_mobius : Paper7Davenport.PrefixBound :=
  Paper7Joint.to_maximal unconditional_davenport

/-- Unconditional ZFC proof of `Paper 7`, Theorem 1.5(i) global dyadic `L^2` bound:
    `∑_{k=1}^{2X} |S_{2,1}^{stat}(k)|^2 ≪_A X^3 / (log X)^A`. -/
theorem unconditional_dyadic_S21_variance {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ k ∈ Icc 1 (2 * X), |Paper7Cut.S2 k 1 (k - 2)| ^ 2) ≤ C * X ^ 3 / (Real.log X) ^ A :=
  Paper7Davenport.paper unconditional_prefix_mobius hA

/-- Unconditional ZFC proof of `Paper 7`, Theorem 1.1(ii) almost-all power-collar asymptotic. -/
theorem unconditional_power_collar_almost_all {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∃ E : Finset ℕ, E ⊆ DualCounting.block T ∧
      (E.card : ℝ) ≤ C * T / (Real.log T) ^ A ∧ ∀ X ∈ DualCounting.block T, X ∉ E →
        Paper7Almost.accurate X ∧
        |Paper7StarMean.gap X b| ≤ (234 + 64 * (4 * b + 30) ^ 2) *
          Paper7Series.singular X * X / Real.log X :=
  Paper7Almost.simultaneous unconditional_davenport hA hb

/-- Unconditional ZFC proof of `ShiftDavenport.spectrum`. -/
theorem unconditional_shift_spectrum {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ α : ℝ,
      ‖ShiftWave.wave T (QuarterRange.start T) α‖ ≤ C * scale T A :=
  ShiftDavenport.spectrum unconditional_davenport hA

end

#print axioms dirichlet_approx
#print axioms vinogradov_linear
#print axioms rational_mobius_sum_bound
#print axioms minor_typeI_bound
#print axioms minor_typeII_bound
#print axioms unconditional_davenport
#print axioms unconditional_mobius_logarithmic
#print axioms unconditional_prefix_mobius
#print axioms unconditional_dyadic_S21_variance
#print axioms unconditional_power_collar_almost_all
#print axioms unconditional_shift_spectrum
end GoldbachZfcReduction.Paper7FullDavenport

