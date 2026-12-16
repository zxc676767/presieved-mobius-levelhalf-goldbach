import Paper7VaughanMu
import Paper7PartICop
import P4SquarefulPart
import RootMobius
import Mathlib.NumberTheory.EulerProduct.Basic

/- Paper 7, Theorem 1.3(ii) (`eq:mirsky-law`) & Full Unconditional Theorem 1.3 Packaging:
   1. Exact Euler-product Artin constant `A_Artin := ∏' p : Primes, (1 - 1 / (p * (p - 1))) ≥ 1 / 4`
      and Mirsky singular factor `c_Mirsky(X) := 2 * A_Artin * ∏_{q > 2, q ∣ X} (1 - 1/(q*(q-1)))⁻¹ ≥ 2 * A_Artin`.
   2. Unconditional ZFC proof of Mirsky's shifted-prime squarefree divergence law:
      `∑_{1 ≤ n ≤ X - 2} Λ(n) μ²(X - n) log(X - n) = c_Mirsky(X) * (X * log X - X) + O_A(X / (log X)^A)`.
   3. Unconditional non-coprime bound `|S_{2, e}^{stat}(X)| ≤ (log X)^2` for `gcd(e, X) > 1`, and
      unconditional `Θ(X * log X / φ(e))` unsigned mass bounds `[1/2, 2] * X * log X / φ(e)` for
      every fixed odd modulus `e ≥ 1` along even `X` with `gcd(e, X) = 1`.
   4. Complete unconditional ZFC assembly of all three clauses (i), (ii), (iii) of Paper 7, Theorem 1.3. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7MirskyLaw
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales LogMoment
open OddProgressions Paper7VaughanMu P4SquarefulPart RootMobius RootReciprocal
open Paper7Series DeletedPowers DeletedEndpoints CompositeExcess Paper7PartICop
open scoped ArithmeticFunction Classical Topology

def artinLocal (p : ℕ) : ℝ :=
  1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))

def artinConst : ℝ :=
  ∏' p : Nat.Primes, artinLocal p

def mirskyConst (X : ℕ) : ℝ :=
  2 * artinConst * ∏ q ∈ X.primeFactors.filter (fun q => 2 < q), (artinLocal q)⁻¹

def artinTerm (a : ℕ) : ℝ :=
  if a = 0 then 0 else (moebius a : ℝ) / ((a ^ 2).totient : ℝ)

def mirskyTerm (X a : ℕ) : ℝ :=
  if Nat.Coprime a X then artinTerm a else 0

def mirskySum (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (X - 2),
    vonMangoldt n * ((moebius (X - n) : ℝ) ^ 2) * Real.log ((X - n : ℕ) : ℝ)

def unsignedLayerMass (X e : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq e n X),
    vonMangoldt n * ((moebius ((X - n) / e) : ℝ) ^ 2) * Real.log (((X - n) / e : ℕ) : ℝ)

theorem totient_sq_eq {a : ℕ} (ha : 0 < a) :
    ((a ^ 2).totient : ℝ) = (a : ℝ) * (a.totient : ℝ) := by
  have h := Paper7VaughanMu.totient_mul_gcd_eq ha ha
  rw [ ← sq, Nat.gcd_self a] at h
  have htot_pos : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  apply mul_right_cancel₀ htot_pos.ne'
  linarith

theorem prod_primes_dvd_of_subset {S : Finset ℕ} {a : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ a) : (∏ p ∈ S, p) ∣ a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hnot ih =>
    rw [prod_insert hnot]
    have hp := (hS p (mem_insert_self p s)).1
    have hpa := (hS p (mem_insert_self p s)).2
    have hps_dvd : (∏ q ∈ s, q) ∣ a := ih fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr := (hS q (mem_insert_of_mem hq)).1
      exact hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hnot ((hq_pr.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hpa hps_dvd

theorem sqrt_le_two_totient {a : ℕ} (ha : 0 < a) :
    √(a : ℝ) ≤ 2 * (a.totient : ℝ) := by
  let S := a.primeFactors
  have hS : ∀ p ∈ S, p.Prime ∧ p ∣ a := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hP_le : (∏ p ∈ S, (p : ℝ)) ≤ (a : ℝ) := by
    have hdvd : (∏ p ∈ S, p) ≤ a := Nat.le_of_dvd ha (prod_primes_dvd_of_subset hS)
    rw [← Nat.cast_prod]
    exact_mod_cast hdvd
  have hP_pos : 0 < ∏ p ∈ S, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (hS p hp).1.pos
  have hrel : (a.totient : ℝ) * (∏ p ∈ S, (p : ℝ)) =
      (a : ℝ) * (∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) := by
    have hk := congrArg (Nat.cast (R := ℝ)) (Nat.totient_mul_prod_primeFactors a)
    simpa only [S, Nat.cast_mul, Nat.cast_prod] using hk
  have hodd_step : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by
    intro p hp hne2
    have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hne2)
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    nlinarith
  have hPQ : (∏ p ∈ S, (p : ℝ)) ≤ 2 * (∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [← prod_pow]
    by_cases h2 : 2 ∈ S
    · rw [← mul_prod_erase _ _ h2, ← mul_prod_erase _ _ h2]
      have hrest : (∏ p ∈ S.erase 2, (p : ℝ)) ≤ ∏ p ∈ S.erase 2, ((p - 1 : ℕ) : ℝ) ^ 2 :=
        prod_le_prod (fun p hp => by exact_mod_cast (hS p (mem_of_mem_erase hp)).1.pos.le)
          (fun p hp => hodd_step p (hS p (mem_of_mem_erase hp)).1 (ne_of_mem_erase hp))
      norm_num
      linarith
    · have hall : (∏ p ∈ S, (p : ℝ)) ≤ ∏ p ∈ S, ((p - 1 : ℕ) : ℝ) ^ 2 :=
        prod_le_prod (fun p hp => by exact_mod_cast (hS p hp).1.pos.le)
          (fun p hp => hodd_step p (hS p hp).1 (fun h => h2 (h ▸ hp)))
      have hnn : 0 ≤ ∏ p ∈ S, ((p - 1 : ℕ) : ℝ) ^ 2 := prod_nonneg fun _ _ => sq_nonneg _
      linarith
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hsq : (a : ℝ) ≤ 4 * (a.totient : ℝ) ^ 2 := by
    have h1 : (a : ℝ) ^ 2 * (∏ p ∈ S, (p : ℝ)) ≤
        2 * (a.totient : ℝ) ^ 2 * (∏ p ∈ S, (p : ℝ)) ^ 2 := by
      calc (a : ℝ) ^ 2 * (∏ p ∈ S, (p : ℝ))
          ≤ (a : ℝ) ^ 2 * (2 * (∏ p ∈ S, ((p - 1 : ℕ) : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hPQ (sq_nonneg _)
        _ = 2 * ((a : ℝ) * (∏ p ∈ S, ((p - 1 : ℕ) : ℝ))) ^ 2 := by ring
        _ = 2 * ((a.totient : ℝ) * (∏ p ∈ S, (p : ℝ))) ^ 2 := by rw [← hrel]
        _ = 2 * (a.totient : ℝ) ^ 2 * (∏ p ∈ S, (p : ℝ)) ^ 2 := by ring
    have h2 : (a : ℝ) ^ 2 ≤ 2 * (a.totient : ℝ) ^ 2 * (∏ p ∈ S, (p : ℝ)) := by
      apply le_of_mul_le_mul_right _ hP_pos
      simpa [sq, mul_assoc] using h1
    have h3 : (a : ℝ) ^ 2 ≤ 2 * (a.totient : ℝ) ^ 2 * (a : ℝ) :=
      h2.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
    have h4 : (a : ℝ) ≤ 2 * (a.totient : ℝ) ^ 2 := by
      apply le_of_mul_le_mul_right _ ha_pos
      simpa [sq] using h3
    nlinarith [sq_nonneg (a.totient : ℝ)]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  linarith [show (2 * (a.totient : ℝ)) ^ 2 = 4 * (a.totient : ℝ) ^ 2 by ring]

theorem artinTerm_norm_le {a : ℕ} (ha : 1 ≤ a) :
    ‖artinTerm a‖ ≤ 2 / ((a : ℝ) * √(a : ℝ)) := by
  have ha_pos : 0 < a := ha
  have har_pos : (0 : ℝ) < a := by exact_mod_cast ha_pos
  rw [artinTerm, if_neg ha_pos.ne', Real.norm_eq_abs, abs_div]
  have hmu : |(moebius a : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have htot_pos : (0 : ℝ) < (a ^ 2).totient :=
    by exact_mod_cast Nat.totient_pos.mpr (pow_pos ha_pos 2)
  rw [abs_of_pos htot_pos, totient_sq_eq ha_pos]
  have hden : (a : ℝ) * √(a : ℝ) ≤ 2 * ((a : ℝ) * (a.totient : ℝ)) := by
    have hs := sqrt_le_two_totient ha_pos
    nlinarith
  have htot1_pos : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha_pos
  calc |(moebius a : ℝ)| / ((a : ℝ) * (a.totient : ℝ))
      ≤ 1 / ((a : ℝ) * (a.totient : ℝ)) :=
        div_le_div_of_nonneg_right hmu (mul_pos har_pos htot1_pos).le
    _ ≤ 2 / ((a : ℝ) * √(a : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos har_pos htot1_pos)
          (mul_pos har_pos (Real.sqrt_pos.mpr har_pos))]
        linarith

theorem inv_b_sqrt_tail_sharp {H M : ℕ} (hH : 1 ≤ H) (hHM : H ≤ M) :
    (∑ b ∈ Ioc H M, 1 / ((b : ℝ) * √(b : ℝ))) + 2 / √(M : ℝ) ≤ 2 / √(H : ℝ) := by
  induction M, hHM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk1 : 1 ≤ k := hH.trans hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    let x := √(k : ℝ)
    let y := √((k + 1 : ℕ) : ℝ)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hk_pos
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hk1_pos
    have hxy_le : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hx2 : x ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hy2 : y ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
    have hdiff : (y - x) * (y + x) = 1 := by
      calc (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
        _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by rw [hy2, hx2]
        _ = 1 := by push_cast; ring
    have hstep : 1 / (((k + 1 : ℕ) : ℝ) * y) ≤ 2 / x - 2 / y := by
      rw [← hy2]
      have hsub : 2 / x - 2 / y = (2 * (y - x)) / (x * y) := by
        field_simp [hx_pos.ne', hy_pos.ne']; ring
      rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (2 * (y - x)) * (y ^ 2 * y) * (y + x) = 2 * y ^ 3 := by
        calc (2 * (y - x)) * (y ^ 2 * y) * (y + x)
            = 2 * y ^ 3 * ((y - x) * (y + x)) := by ring
          _ = 2 * y ^ 3 := by rw [hdiff, mul_one]
      have hub : 1 * (x * y) * (y + x) ≤ 2 * y ^ 3 := by
        have h1 : x * y ≤ y * y := mul_le_mul_of_nonneg_right hxy_le hy_pos.le
        have h2 : y + x ≤ 2 * y := by linarith
        calc 1 * (x * y) * (y + x)
            ≤ (y * y) * (2 * y) := mul_le_mul (by linarith) h2 (by positivity) (by positivity)
          _ = 2 * y ^ 3 := by ring
      exact le_of_mul_le_mul_right (by linarith only [hmul, hub]) (by positivity : 0 < y + x)
    rw [sum_Ioc_succ_top hk]
    change (∑ b ∈ Ioc H k, 1 / ((b : ℝ) * √(b : ℝ))) +
      1 / (((k + 1 : ℕ) : ℝ) * y) + 2 / y ≤ 2 / √(H : ℝ)
    change (∑ b ∈ Ioc H k, 1 / ((b : ℝ) * √(b : ℝ))) + 2 / x ≤ 2 / √(H : ℝ) at ih
    linarith only [ih, hstep]

theorem inv_b_sqrt_tail {H : ℕ} (hH : 1 ≤ H) (M : ℕ) :
    (∑ b ∈ Ioc H M, 1 / ((b : ℝ) * √(b : ℝ))) ≤ 2 / √(H : ℝ) := by
  rcases le_total H M with h | h
  · exact (le_add_of_nonneg_right (by positivity)).trans (inv_b_sqrt_tail_sharp hH h)
  · rw [Ioc_eq_empty_of_le h, sum_empty]; positivity

theorem artinTerm_finset_sum_le (s : Finset ℕ) :
    (∑ a ∈ s, ‖artinTerm a‖) ≤ 6 := by
  let M := s.sup _root_.id
  have h0 : (∑ a ∈ s, ‖artinTerm a‖) = ∑ a ∈ s.erase 0, ‖artinTerm a‖ := by
    by_cases hmem : 0 ∈ s
    · rw [← add_sum_erase _ _ hmem, artinTerm, if_pos rfl, norm_zero, zero_add]
    · rw [erase_eq_of_not_mem hmem]
  rw [h0]
  have hsub : s.erase 0 ⊆ Icc 1 M := by
    intro a ha
    have hne := ne_of_mem_erase ha
    have hle : a ≤ M := le_sup (f := _root_.id) (mem_of_mem_erase ha)
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne, hle⟩
  calc (∑ a ∈ s.erase 0, ‖artinTerm a‖)
      ≤ ∑ a ∈ Icc 1 M, ‖artinTerm a‖ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ a ∈ Icc 1 M, 2 * (1 / ((a : ℝ) * √(a : ℝ))) := by
        refine sum_le_sum fun a ha => ?_
        exact (artinTerm_norm_le (mem_Icc.mp ha).1).trans_eq (by ring)
    _ = 2 * ∑ a ∈ Icc 1 M, 1 / ((a : ℝ) * √(a : ℝ)) := by rw [← mul_sum]
    _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (P4SquarefulPart.inv_b_sqrt_sum M) (by norm_num)
    _ = 6 := by norm_num

theorem artinTerm_summable : Summable (fun a : ℕ => ‖artinTerm a‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) artinTerm_finset_sum_le

theorem mirskyTerm_summable (X : ℕ) : Summable (fun a : ℕ => ‖mirskyTerm X a‖) := by
  refine artinTerm_summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
  unfold mirskyTerm
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem mirskyTerm_tail {X H : ℕ} (hH : 1 ≤ H) :
    |(∑' a : ℕ, mirskyTerm X a) - (∑ a ∈ Icc 1 H, mirskyTerm X a)| ≤ 4 / √(H : ℝ) := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ a ∈ s, mirskyTerm X a)
      atTop (𝓝 (∑' a : ℕ, mirskyTerm X a)) :=
    (mirskyTerm_summable X).of_norm.hasSum
  apply le_of_tendsto (ht.sub_const (∑ a ∈ Icc 1 H, mirskyTerm X a)).abs
  filter_upwards [eventually_ge_atTop (Icc 0 H)] with s hs
  have h0 : (∑ a ∈ s, mirskyTerm X a) - (∑ a ∈ Icc 1 H, mirskyTerm X a) =
      ∑ a ∈ (s \ Icc 0 H), mirskyTerm X a := by
    have h0_mem : 0 ∈ s := hs (mem_Icc.mpr ⟨le_rfl, Nat.zero_le H⟩)
    have hsplit_0 : Icc 0 H = insert 0 (Icc 1 H) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    have hsum0 : (∑ a ∈ Icc 0 H, mirskyTerm X a) = ∑ a ∈ Icc 1 H, mirskyTerm X a := by
      rw [hsplit_0, sum_insert (by simp), mirskyTerm, artinTerm, if_pos rfl]
      split_ifs <;> simp
    rw [← hsum0, ← sum_sdiff_eq_sub hs]
  rw [h0]
  let M := max H (s.sup _root_.id)
  have hsub : s \ Icc 0 H ⊆ Ioc H M := by
    intro a ha
    obtain ⟨has, hnot⟩ := mem_sdiff.mp ha
    rw [mem_Icc] at hnot
    refine mem_Ioc.mpr ⟨by omega, ?_⟩
    exact (le_sup (f := _root_.id) has).trans (le_max_right H _)
  calc |∑ a ∈ (s \ Icc 0 H), mirskyTerm X a|
      ≤ ∑ a ∈ (s \ Icc 0 H), ‖mirskyTerm X a‖ := by
        simpa only [Real.norm_eq_abs] using abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ (s \ Icc 0 H), ‖artinTerm a‖ := by
        refine sum_le_sum fun a _ => ?_
        unfold mirskyTerm
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
    _ ≤ ∑ a ∈ Ioc H M, ‖artinTerm a‖ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ a ∈ Ioc H M, 2 * (1 / ((a : ℝ) * √(a : ℝ))) := by
        refine sum_le_sum fun a ha => ?_
        have ha1 : 1 ≤ a := hH.trans (mem_Ioc.mp ha).1.le
        exact (artinTerm_norm_le ha1).trans_eq (by ring)
    _ = 2 * ∑ a ∈ Ioc H M, 1 / ((a : ℝ) * √(a : ℝ)) := by rw [← mul_sum]
    _ ≤ 2 * (2 / √(H : ℝ)) :=
        mul_le_mul_of_nonneg_left (inv_b_sqrt_tail hH M) (by norm_num)
    _ = 4 / √(H : ℝ) := by ring

theorem artinTerm_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    artinTerm (m * n) = artinTerm m * artinTerm n := by
  by_cases hm : m = 0
  · simp [hm, artinTerm]
  by_cases hn : n = 0
  · simp [hn, artinTerm]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [artinTerm, artinTerm, artinTerm, if_neg hmn, if_neg hm, if_neg hn]
  have hmu : (moebius (m * n) : ℝ) = (moebius m : ℝ) * (moebius n : ℝ) := by
    have hm_mult := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    exact_mod_cast hm_mult
  have hsq_cop : Nat.Coprime (m ^ 2) (n ^ 2) := (hcop.pow_left 2).pow_right 2
  have htot : (((m * n) ^ 2).totient : ℝ) = ((m ^ 2).totient : ℝ) * ((n ^ 2).totient : ℝ) := by
    rw [mul_pow, Nat.totient_mul hsq_cop, Nat.cast_mul]
  rw [hmu, htot, div_mul_div_comm]

theorem mirskyTerm_mul (X : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    mirskyTerm X (m * n) = mirskyTerm X m * mirskyTerm X n := by
  unfold mirskyTerm
  by_cases hm : Nat.Coprime m X
  · by_cases hn : Nat.Coprime n X
    · rw [if_pos (hm.mul hn), if_pos hm, if_pos hn, artinTerm_mul hcop]
    · have hnot : ¬ Nat.Coprime (m * n) X := fun h => hn (h.coprime_dvd_left (dvd_mul_left n m))
      rw [if_neg hnot, if_pos hm, if_neg hn, mul_zero]
  · have hnot : ¬ Nat.Coprime (m * n) X := fun h => hm (h.coprime_dvd_left (dvd_mul_right m n))
    rw [if_neg hnot, if_neg hm, zero_mul]

theorem artinTerm_prime_pow_tsum {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, artinTerm (p ^ e)) = artinLocal p := by
  have hvan : ∀ e ∉ ({0, 1} : Finset ℕ), artinTerm (p ^ e) = 0 := by
    intro e he
    simp only [mem_insert, mem_singleton, not_or] at he
    have he2 : 2 ≤ e := by omega
    have hnot_sf : ¬ Squarefree (p ^ e) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro h
      apply h p hp
      calc p * p = p ^ 2 := (sq p).symm
        _ ∣ p ^ e := pow_dvd_pow p he2
    rw [artinTerm, if_neg (pow_ne_zero e hp.ne_zero),
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf, Int.cast_zero, zero_div]
  rw [tsum_eq_sum hvan, sum_insert (by simp), sum_singleton]
  have h0 : artinTerm (p ^ 0) = 1 := by simp [artinTerm]
  have h1 : artinTerm (p ^ 1) = -1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [pow_one, artinTerm, if_neg hp.ne_zero, ArithmeticFunction.moebius_apply_prime hp]
    have htot : (p ^ 2).totient = p * (p - 1) := by
      simpa using Nat.totient_prime_pow hp (by decide : 0 < 2)
    rw [htot, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
    push_cast
    ring
  rw [h0, h1, artinLocal]
  ring

theorem mirskyTerm_prime_pow_tsum (X : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, mirskyTerm X (p ^ e)) = if p ∣ X then 1 else artinLocal p := by
  by_cases hdvd : p ∣ X
  · rw [if_pos hdvd]
    have hvan : ∀ e ∉ ({0} : Finset ℕ), mirskyTerm X (p ^ e) = 0 := by
      intro e he
      have he1 : 1 ≤ e := by simp at he; omega
      have hnot_cop : ¬ Nat.Coprime (p ^ e) X := by
        intro hcop
        have hp_cop : Nat.Coprime p X := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
        exact hp.not_dvd_one (hp_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
      rw [mirskyTerm, if_neg hnot_cop]
    rw [tsum_eq_sum hvan, sum_singleton]
    simp [mirskyTerm, artinTerm]
  · rw [if_neg hdvd]
    have hcop_p : Nat.Coprime p X := hp.coprime_iff_not_dvd.mpr hdvd
    have heq : (fun e : ℕ => mirskyTerm X (p ^ e)) = fun e : ℕ => artinTerm (p ^ e) := by
      ext e
      rw [mirskyTerm, if_pos (hcop_p.pow_left e)]
    rw [heq, artinTerm_prime_pow_tsum hp]

theorem artinConst_eq_tsum : artinConst = ∑' a : ℕ, artinTerm a := by
  unfold artinConst
  have h1 : artinTerm 1 = 1 := by simp [artinTerm]
  have h0 : artinTerm 0 = 0 := by simp [artinTerm]
  have hep := EulerProduct.eulerProduct_tprod h1 (fun h => artinTerm_mul h) artinTerm_summable h0
  rw [← hep]
  congr 1
  ext ⟨p, hp⟩
  exact (artinTerm_prime_pow_tsum hp).symm

theorem artinConst_tendsto :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, artinLocal p) atTop (𝓝 artinConst) := by
  rw [artinConst_eq_tsum]
  have h1 : artinTerm 1 = 1 := by simp [artinTerm]
  have h0 : artinTerm 0 = 0 := by simp [artinTerm]
  have hep := EulerProduct.eulerProduct h1 (fun h => artinTerm_mul h) artinTerm_summable h0
  refine hep.congr fun N => ?_
  refine prod_congr rfl fun p hp => ?_
  exact artinTerm_prime_pow_tsum (Nat.prime_of_mem_primesBelow hp)

theorem artinLocal_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < artinLocal n ∧ artinLocal n ≤ 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  unfold artinLocal
  have hpos : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
  have hle : 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hden
  exact ⟨by linarith, by linarith⟩

theorem prod_le_of_subset_le_one {S T : Finset ℕ} {g : ℕ → ℝ}
    (hsub : S ⊆ T) (hg0 : ∀ x ∈ T, 0 ≤ g x) (hg1 : ∀ x ∈ T, g x ≤ 1) :
    (∏ x ∈ T, g x) ≤ ∏ x ∈ S, g x := by
  rw [← prod_sdiff hsub]
  have hle1 : (∏ x ∈ T \ S, g x) ≤ 1 :=
    prod_le_one (fun x hx => hg0 x (mem_sdiff.mp hx).1)
      (fun x hx => hg1 x (mem_sdiff.mp hx).1)
  have hnnS : 0 ≤ ∏ x ∈ S, g x := prod_nonneg fun x hx => hg0 x (hsub hx)
  nlinarith

theorem artinConst_lower : (1 / 4 : ℝ) ≤ artinConst := by
  apply ge_of_tendsto' (artinConst_tendsto.comp (tendsto_add_atTop_nat 3))
  intro k
  dsimp only [Function.comp_apply]
  let N := k + 3
  have hN3 : 3 ≤ N := by omega
  have h2_mem : 2 ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  rw [← mul_prod_erase _ _ h2_mem]
  have ha2 : artinLocal 2 = 1 / 2 := by unfold artinLocal; norm_num
  rw [ha2]
  have hsub : (Nat.primesBelow N).erase 2 ⊆ Ico 3 N := by
    intro p hp
    have hne := ne_of_mem_erase hp
    obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp (mem_of_mem_erase hp)
    have hp2 := hpr.two_le
    exact mem_Ico.mpr ⟨by omega, hlt⟩
  have hIco_lo : ∀ M : ℕ, 3 ≤ M →
      (1 / 2 : ℝ) * (((M : ℝ) - 1) / ((M : ℝ) - 2)) ≤ ∏ n ∈ Ico 3 M, artinLocal n := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hIco : Ico 3 (m + 1) = insert m (Ico 3 m) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, prod_insert (by simp)]
      have hstep : ((m : ℝ) * ((m : ℝ) - 2)) / ((m : ℝ) - 1) ^ 2 ≤ artinLocal m := by
        unfold artinLocal
        have hm0 : (0 : ℝ) < m := by linarith
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hden1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hden2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
      calc (1 / 2 : ℝ) * ((((m + 1 : ℕ) : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) - 2))
          = ((m : ℝ) * ((m : ℝ) - 2) / ((m : ℝ) - 1) ^ 2) *
              ((1 / 2 : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) - 2))) := by
            push_cast
            rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
              div_eq_div_iff (by linarith) (mul_ne_zero (pow_ne_zero 2 hden1.ne') (by linarith))]
            ring
        _ ≤ artinLocal m * (∏ n ∈ Ico 3 m, artinLocal n) :=
            mul_le_mul hstep ih (mul_nonneg (by norm_num) (div_nonneg hden1.le hden2.le))
              (artinLocal_bounds (by omega)).1.le
  have h12 : (1 / 2 : ℝ) ≤ ∏ p ∈ (Nat.primesBelow N).erase 2, artinLocal p := by
    have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hrat : (1 : ℝ) ≤ ((N : ℝ) - 1) / ((N : ℝ) - 2) :=
      (one_le_div (by linarith)).mpr (by linarith)
    calc (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) - 2)) := by linarith
      _ ≤ ∏ n ∈ Ico 3 N, artinLocal n := hIco_lo N hN3
      _ ≤ ∏ p ∈ (Nat.primesBelow N).erase 2, artinLocal p :=
          prod_le_of_subset_le_one hsub
            (fun n hn => (artinLocal_bounds (by have := (mem_Ico.mp hn).1; omega)).1.le)
            (fun n hn => (artinLocal_bounds (by have := (mem_Ico.mp hn).1; omega)).2)
  linarith

theorem mirskyConst_ge_two_artin (X : ℕ) : 2 * artinConst ≤ mirskyConst X := by
  unfold mirskyConst
  have ha_pos : 0 < 2 * artinConst := by linarith [artinConst_lower]
  have hprod_ge1 : (1 : ℝ) ≤ ∏ q ∈ X.primeFactors.filter (fun q => 2 < q), (artinLocal q)⁻¹ := by
    refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun q hq => ?_
    have hq_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    obtain ⟨h0, h1⟩ := artinLocal_bounds hq_pr.two_le
    exact (one_le_inv₀ h0).mpr h1
  exact le_mul_of_one_le_right ha_pos.le hprod_ge1

theorem mirskyConst_eq_tsum {X : ℕ} (hX : 0 < X) (he : Even X) :
    mirskyConst X = ∑' a : ℕ, mirskyTerm X a := by
  have hm1 : mirskyTerm X 1 = 1 := by simp [mirskyTerm, artinTerm]
  have hm0 : mirskyTerm X 0 = 0 := by simp [mirskyTerm, artinTerm]
  have hep := EulerProduct.eulerProduct hm1 (fun h => mirskyTerm_mul X h)
    (mirskyTerm_summable X) hm0
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (2 * ∏ q ∈ X.primeFactors.filter (fun q => 2 < q), (artinLocal q)⁻¹) *
        ∏ p ∈ Nat.primesBelow N, artinLocal p)
      atTop (𝓝 (mirskyConst X)) := by
    have h := artinConst_tendsto.const_mul
      (2 * ∏ q ∈ X.primeFactors.filter (fun q => 2 < q), (artinLocal q)⁻¹)
    simpa only [mirskyConst, mul_comm, mul_left_comm, mul_assoc] using h
  have hev_eq : ∀ᶠ N : ℕ in atTop,
      (∏ p ∈ Nat.primesBelow N, ∑' e : ℕ, mirskyTerm X (p ^ e)) =
      (2 * ∏ q ∈ X.primeFactors.filter (fun q => 2 < q), (artinLocal q)⁻¹) *
        ∏ p ∈ Nat.primesBelow N, artinLocal p := by
    filter_upwards [eventually_gt_atTop (max X 2)] with N hN
    have hXN : X < N := (le_max_left X 2).trans_lt hN
    have h2N : 2 < N := (le_max_right X 2).trans_lt hN
    have h2_mem : 2 ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨h2N, Nat.prime_two⟩
    have h2_dvd : 2 ∣ X := even_iff_two_dvd.mp he
    have hloc : (∏ p ∈ Nat.primesBelow N, ∑' e : ℕ, mirskyTerm X (p ^ e)) =
        ∏ p ∈ Nat.primesBelow N, (if p ∣ X then 1 else artinLocal p) :=
      prod_congr rfl fun p hp => mirskyTerm_prime_pow_tsum X (Nat.prime_of_mem_primesBelow hp)
    rw [hloc, ← mul_prod_erase _ _ h2_mem, if_pos h2_dvd, one_mul]
    conv_rhs => rw [← mul_prod_erase _ _ h2_mem]
    have ha2 : artinLocal 2 = 1 / 2 := by unfold artinLocal; norm_num
    rw [ha2]
    have hodd_set : ((Nat.primesBelow N).erase 2).filter (fun p => p ∣ X) =
        X.primeFactors.filter (fun q => 2 < q) := by
      ext p
      simp only [mem_filter, mem_erase, Nat.mem_primesBelow, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hne2, hlt, hpr⟩, hdvd⟩
        have hp2 := hpr.two_le
        exact ⟨⟨hpr, hdvd, hX.ne'⟩, by omega⟩
      · rintro ⟨⟨hpr, hdvd, _⟩, hgt2⟩
        exact ⟨⟨by omega, (Nat.le_of_dvd hX hdvd).trans_lt hXN, hpr⟩, hdvd⟩
    have hfactor : (∏ p ∈ (Nat.primesBelow N).erase 2, (if p ∣ X then (1 : ℝ) else artinLocal p)) =
        (∏ q ∈ X.primeFactors.filter (fun q => 2 < q), (artinLocal q)⁻¹) *
          (∏ p ∈ (Nat.primesBelow N).erase 2, artinLocal p) := by
      rw [← hodd_set, prod_filter, ← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hpr := (Nat.mem_primesBelow.mp (mem_of_mem_erase hp)).2
      have hne0 := (artinLocal_bounds hpr.two_le).1.ne'
      split_ifs
      · exact (inv_mul_cancel₀ hne0).symm
      · ring
    rw [hfactor]
    ring
  exact tendsto_nhds_unique (hlim_rhs.congr' (hev_eq.mono fun _ h => h.symm)) hep

theorem logMainTerm_asymptotic {X : ℕ} (hX : 4 ≤ X) :
    |logMainTerm X - ((X : ℝ) * Real.log X - (X : ℝ))| ≤ 4 * Real.log X + 4 := by
  have hsum_shift : logMainTerm X = ∑ m ∈ Icc 1 (X - 1), Real.log (m : ℝ) := by
    unfold logMainTerm
    have hadd1 : (∑ m ∈ Icc 1 (X - 1), Real.log (m : ℝ)) =
        ∑ m ∈ Icc 2 (X - 1), Real.log (m : ℝ) := by
      have hI : Icc 1 (X - 1) = insert 1 (Icc 2 (X - 1)) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hI, sum_insert (by simp), Nat.cast_one, Real.log_one, zero_add]
    rw [hadd1]
    refine sum_bij (fun n _ => X - n) ?_ ?_ ?_ ?_
    · intro n hn; dsimp only; rw [mem_Icc] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ h; dsimp only at h; rw [mem_Icc] at hn₁ hn₂; omega
    · intro m hm; rw [mem_Icc] at hm
      exact ⟨X - m, mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro n _; rfl
  have hdrift : ∀ M : ℕ, 1 ≤ M →
      -((M : ℝ) - 1) ≤ (∑ m ∈ Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * Real.log M ∧
      (∑ m ∈ Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * Real.log M ≤
        -((M : ℝ) - 1) + ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹ := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hinc := LogMoment.increment (fun _ => (1 : ℝ)) k
      have hp_eq : ∀ t : ℕ, LogMoment.partialSum (fun _ => (1 : ℝ)) t = (t : ℝ) := by
        intro t; unfold LogMoment.partialSum; simp
      have hm_eq : ∀ t : ℕ, LogMoment.moment (fun _ => (1 : ℝ)) t =
          ∑ m ∈ Icc 1 t, Real.log (m : ℝ) := by
        intro t; unfold LogMoment.moment; simp
      unfold LogMoment.drift at hinc
      rw [hp_eq, hp_eq, hm_eq, hm_eq] at hinc
      have hup : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
        have h3 : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
          push_cast; field_simp [hk_pos.ne']
        linarith
      have hlo : 1 - (((k + 1 : ℕ) : ℝ))⁻¹ ≤
          (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤
            Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
          have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 =
              -((((k + 1 : ℕ) : ℝ) - (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
            field_simp [hk1_pos.ne']
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hk_pos.le
        have h4 : (k : ℝ) * ((((k + 1 : ℕ) : ℝ) - (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) =
            1 - (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [hk1_pos.ne']
        linarith
      have hsum_inv : (∑ m ∈ Icc 1 (k + 1), (m : ℝ)⁻¹) =
          (∑ m ∈ Icc 1 k, (m : ℝ)⁻¹) + (((k + 1 : ℕ) : ℝ))⁻¹ :=
        sum_Icc_succ_top (by omega : 1 ≤ k + 1) (fun m : ℕ => (m : ℝ)⁻¹)
      have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      constructor
      · linarith [ih.1, hinc, hup, hcast]
      · linarith [ih.2, hinc, hlo, hcast, hsum_inv]
  obtain ⟨hd_lo, hd_hi⟩ := hdrift (X - 1) (by omega)
  have hharm : (∑ m ∈ Icc 1 (X - 1), (m : ℝ)⁻¹) ≤ 1 + Real.log X := by
    refine (DivisorTail.harmonic (X - 1)).trans ?_
    linarith [Real.log_le_log (by exact_mod_cast (show 0 < X - 1 by omega))
      (by exact_mod_cast Nat.sub_le X 1 : ((X - 1 : ℕ) : ℝ) ≤ X)]
  have hX1_pos : (0 : ℝ) < (X - 1 : ℕ) := by exact_mod_cast (show 0 < X - 1 by omega)
  have hX_pos : (0 : ℝ) < X := by positivity
  have hdiff_log : 0 ≤ (X : ℝ) * Real.log X - ((X - 1 : ℕ) : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ∧
      (X : ℝ) * Real.log X - ((X - 1 : ℕ) : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
        Real.log X + 2 := by
    have hle_log : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log X :=
      Real.log_le_log hX1_pos (by exact_mod_cast Nat.sub_le X 1)
    have hlog_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - 1 by omega))
    have h1 : Real.log X - Real.log ((X - 1 : ℕ) : ℝ) ≤ 1 / ((X - 1 : ℕ) : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (div_pos hX_pos hX1_pos)
      rw [Real.log_div hX_pos.ne' hX1_pos.ne'] at hl
      have heq : (X : ℝ) / ((X - 1 : ℕ) : ℝ) - 1 = 1 / ((X - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]
        have hne : (X : ℝ) - 1 ≠ 0 := by
          have : (4 : ℝ) ≤ X := by exact_mod_cast hX
          linarith
        field_simp [hne]
      linarith
    have hcastX : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]
    constructor
    · calc (0 : ℝ) ≤ ((X - 1 : ℕ) : ℝ) * (Real.log X - Real.log ((X - 1 : ℕ) : ℝ)) + Real.log X := by
            have : 0 ≤ Real.log X := hlog_nn.trans hle_log
            nlinarith
        _ = (X : ℝ) * Real.log X - ((X - 1 : ℕ) : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) := by
            rw [hcastX]; ring
    · have hmul : ((X - 1 : ℕ) : ℝ) * (Real.log X - Real.log ((X - 1 : ℕ) : ℝ)) ≤ 1 := by
        calc ((X - 1 : ℕ) : ℝ) * (Real.log X - Real.log ((X - 1 : ℕ) : ℝ))
            ≤ ((X - 1 : ℕ) : ℝ) * (1 / ((X - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hX1_pos.le
          _ = 1 := mul_one_div_cancel hX1_pos.ne'
      have hid : (X : ℝ) * Real.log X - ((X - 1 : ℕ) : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) =
          ((X - 1 : ℕ) : ℝ) * (Real.log X - Real.log ((X - 1 : ℕ) : ℝ)) + Real.log X := by
        rw [hcastX]; ring
      linarith
  have hcastX1 : ((X - 1 : ℕ) : ℝ) - 1 = (X : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]; ring
  have hlog_nn : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  rw [hsum_shift, abs_le]
  constructor <;> linarith [hd_lo, hd_hi, hharm, hdiff_log.1, hdiff_log.2, hcastX1, hlog_nn]

theorem moebius_sq_eq_ite_squarefree {m : ℕ} (_hm : 0 < m) :
    ((moebius m : ℝ) ^ 2) = if Squarefree m then 1 else 0 := by
  by_cases hsf : Squarefree m
  · rw [if_pos hsf, ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast
    have hpm : ((-1 : ℝ) ^ (cardFactors m)) ^ 2 = ((-1 : ℝ) ^ 2) ^ (cardFactors m) := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hpm]; norm_num
  · rw [if_neg hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    norm_num

theorem mirskySum_fubini (X : ℕ) :
    mirskySum X = ∑ a ∈ Icc 1 X, (moebius a : ℝ) * weightedProg X (a ^ 2) := by
  unfold mirskySum weightedProg
  calc (∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * ((moebius (X - n) : ℝ) ^ 2) * Real.log ((X - n : ℕ) : ℝ))
      = ∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n *
            (∑ a ∈ Icc 1 X, if a ^ 2 ∣ X - n then (moebius a : ℝ) else 0) *
            Real.log ((X - n : ℕ) : ℝ) := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
        have hm_pos : 0 < X - n := by omega
        rw [moebius_sq_eq_ite_squarefree hm_pos,
          ← RootMobius.indicator hm_pos (Nat.sub_le X n)]
    _ = ∑ n ∈ Icc 1 (X - 2), ∑ a ∈ Icc 1 X,
          if Nat.ModEq (a ^ 2) n X then
            (moebius a : ℝ) * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))
          else 0 := by
        refine sum_congr rfl fun n hn => ?_
        have hnX : n ≤ X := (mem_Icc.mp hn).2.trans (Nat.sub_le X 2)
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        by_cases hme : Nat.ModEq (a ^ 2) n X
        · rw [if_pos hme, if_pos ((Nat.modEq_iff_dvd' hnX).mp hme)]; ring
        · rw [if_neg hme, if_neg (fun hd => hme ((Nat.modEq_iff_dvd' hnX).mpr hd))]; ring
    _ = ∑ a ∈ Icc 1 X, ∑ n ∈ Icc 1 (X - 2),
          if Nat.ModEq (a ^ 2) n X then
            (moebius a : ℝ) * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))
          else 0 := sum_comm
    _ = ∑ a ∈ Icc 1 X, (moebius a : ℝ) *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (a ^ 2) n X),
            vonMangoldt n * Real.log ((X - n : ℕ) : ℝ) := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum, sum_filter]

theorem weightedProg_div_bound {X d : ℕ} (hl : 1 ≤ Real.log X) (hd : 1 ≤ d) :
    0 ≤ weightedProg X d ∧ weightedProg X d ≤ (X : ℝ) * (Real.log X) ^ 2 / (d : ℝ) := by
  have hl_nn : 0 ≤ Real.log X := by linarith
  constructor
  · unfold weightedProg
    refine sum_nonneg fun n hn => mul_nonneg vonMangoldt_nonneg ?_
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - n by omega))
  · let S := (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X)
    have hcard : S.card ≤ X / d := by
      have hinj : Set.InjOn (fun n => (X - n) / d) S := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp at heq
        obtain ⟨hI₁, hm₁⟩ := mem_filter.mp hn₁
        obtain ⟨hI₂, hm₂⟩ := mem_filter.mp hn₂
        have hn₁X : n₁ ≤ X := (mem_Icc.mp hI₁).2.trans (Nat.sub_le X 2)
        have hn₂X : n₂ ≤ X := (mem_Icc.mp hI₂).2.trans (Nat.sub_le X 2)
        have hd₁ : d ∣ X - n₁ := (Nat.modEq_iff_dvd' hn₁X).mp hm₁
        have hd₂ : d ∣ X - n₂ := (Nat.modEq_iff_dvd' hn₂X).mp hm₂
        have hsub : X - n₁ = X - n₂ := by
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
        omega
      have himg : S.image (fun n => (X - n) / d) ⊆ Icc 1 (X / d) := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
        obtain ⟨hI, hm⟩ := mem_filter.mp hn
        obtain ⟨_, hn2⟩ := mem_Icc.mp hI
        have hdvd : d ∣ X - n := (Nat.modEq_iff_dvd' (by omega)).mp hm
        have hd_le : d ≤ X - n := Nat.le_of_dvd (by omega) hdvd
        exact mem_Icc.mpr ⟨Nat.div_pos hd_le hd, Nat.div_le_div_right (Nat.sub_le X n)⟩
      simpa [card_image_of_injOn hinj] using card_le_card himg
    unfold weightedProg
    calc (∑ n ∈ S, vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))
        ≤ S.card • (Real.log X) ^ 2 := by
          refine sum_le_card_nsmul _ _ ((Real.log X) ^ 2) fun n hn => ?_
          obtain ⟨hI, _⟩ := mem_filter.mp hn
          obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
          have h1 : vonMangoldt n ≤ Real.log X :=
            vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (show n ≤ X by omega)))
          have h2 : Real.log ((X - n : ℕ) : ℝ) ≤ Real.log X :=
            Real.log_le_log (by exact_mod_cast (show 0 < X - n by omega))
              (by exact_mod_cast Nat.sub_le X n)
          have h2_nn : 0 ≤ Real.log ((X - n : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - n by omega))
          rw [sq]
          exact mul_le_mul h1 h2 h2_nn hl_nn
      _ ≤ ((X / d : ℕ) : ℝ) * (Real.log X) ^ 2 := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ ≤ ((X : ℝ) / (d : ℝ)) * (Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (sq_nonneg _)
      _ = (X : ℝ) * (Real.log X) ^ 2 / (d : ℝ) := by ring

/-- Paper 7, Theorem 1.3(ii), Eq. (`eq:mirsky-law`):
    Unconditional ZFC proof of Mirsky's shifted-prime squarefree divergence asymptotic
    `∑_{1 ≤ n ≤ X - 2} Λ(n) μ²(X - n) log(X - n) = c_Mirsky(X) * (X * log X - X) + O_A(X / (log X)^A)`. -/
theorem mirsky_asymptotic {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |mirskySum X - mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ))| ≤ K * scale X A := by
  obtain ⟨B, hB, hbv⟩ := OddProgressions.odd_family_bv (b := A + 2) (by linarith)
  refine ⟨B + 70, by positivity, ?_⟩
  filter_upwards [hbv, absorb A,
    SquareScales.margin (4 * A + 14 + (A + 10)) (1 / 2) (by norm_num),
    SquareScales.margin (2 * A + 8 + A) 1 (by norm_num),
    SquareScales.margin (A + 2) 1 (by norm_num),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ))]
    with X hbvX hx hmarg1 hmarg2 hmarg3 hl4 he
  obtain ⟨h9, hl1, _⟩ := hx
  change 4 ≤ Real.log X at hl4
  have hlog_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := by omega
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  let yH : ℝ := (Real.log X) ^ (2 * A + 6)
  let H : ℕ := ⌊yH⌋₊
  have hyH_ge2 : 2 ≤ yH := by
    calc (2 : ℝ) ≤ 4 := by norm_num
      _ ≤ (Real.log X) ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ yH := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have hH_ge2 : 2 ≤ H := Nat.le_floor (by simpa using hyH_ge2)
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hH_le : (H : ℝ) ≤ yH := Nat.floor_le (by positivity)
  have hyH_le_2H : yH ≤ 2 * (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one yH
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH_ge2
    linarith
  have hH2_bv : ((H ^ 2 : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X) ^ ((A + 2) + 8) := by
    rw [Nat.cast_pow, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    have hsq : (H : ℝ) ^ 2 ≤ (Real.log X) ^ (4 * A + 12) := by
      calc (H : ℝ) ^ 2 ≤ yH ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
        _ = (Real.log X) ^ (4 * A + 12) := by
            dsimp [yH]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]
            congr 1; push_cast; ring
    calc (H : ℝ) ^ 2 * (Real.log X) ^ ((A + 2) + 8)
        ≤ (Real.log X) ^ (4 * A + 12) * (Real.log X) ^ (A + 10) := by
          rw [show (A + 2) + 8 = A + 10 by ring]
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (Real.log X) ^ (4 * A + 12 + (A + 10)) := (Real.rpow_add hlog_pos _ _).symm
      _ ≤ (Real.log X) ^ (4 * A + 14 + (A + 10)) :=
          Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      _ ≤ Real.sqrt X := by
          have hm1 : (Real.log X) ^ (4 * A + 14 + (A + 10)) ≤ Real.sqrt X / 2 := by
            simpa only [SquareScales.root, ← Real.sqrt_eq_rpow] using hmarg1
          exact hm1.trans (div_le_self (Real.sqrt_nonneg _) (by norm_num))
  have hH2_le_X : H ^ 2 ≤ X := by
    have h1 : ((H ^ 2 : ℕ) : ℝ) ≤ Real.sqrt X :=
      hH2_bv.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl1 (by linarith)))
    have h2 : H ^ 2 ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
      exact_mod_cast hsq
    exact h2.trans (Nat.sqrt_le_self X)
  have hHX : H ≤ X := (Nat.le_self_pow (by decide) H).trans hH2_le_X
  -- Split `mirskySum X` at `H`
  have hsplit : mirskySum X =
      (∑ a ∈ Icc 1 H, (moebius a : ℝ) * weightedProg X (a ^ 2)) +
      (∑ a ∈ Ioc H X, (moebius a : ℝ) * weightedProg X (a ^ 2)) := by
    rw [mirskySum_fubini X]
    have hunion : Icc 1 X = Icc 1 H ∪ Ioc H X := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 H) (Ioc H X) := by
      rw [disjoint_left]; intro a h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [hunion, sum_union hdisj]
  -- 1. Linear tail `a > H`
  have htail1 : |∑ a ∈ Ioc H X, (moebius a : ℝ) * weightedProg X (a ^ 2)| ≤ 2 * scale X A := by
    calc |∑ a ∈ Ioc H X, (moebius a : ℝ) * weightedProg X (a ^ 2)|
        ≤ ∑ a ∈ Ioc H X, |(moebius a : ℝ) * weightedProg X (a ^ 2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Ioc H X, (X : ℝ) * (Real.log X) ^ 2 * (1 / (a : ℝ) ^ 2) := by
          refine sum_le_sum fun a ha => ?_
          have ha1 : 1 ≤ a := hH1.trans (mem_Ioc.mp ha).1.le
          obtain ⟨hnn, hle⟩ := weightedProg_div_bound hl1 (Nat.one_le_pow 2 a ha1)
          have hmu : |(moebius a : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          rw [abs_mul, abs_of_nonneg hnn]
          calc |(moebius a : ℝ)| * weightedProg X (a ^ 2)
              ≤ 1 * ((X : ℝ) * (Real.log X) ^ 2 / ((a ^ 2 : ℕ) : ℝ)) :=
                mul_le_mul hmu hle hnn zero_le_one
            _ = (X : ℝ) * (Real.log X) ^ 2 * (1 / (a : ℝ) ^ 2) := by push_cast; ring
      _ = (X : ℝ) * (Real.log X) ^ 2 * ∑ a ∈ Ioc H X, 1 / (a : ℝ) ^ 2 := by rw [← mul_sum]
      _ ≤ (X : ℝ) * (Real.log X) ^ 2 * (1 / (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (RootReciprocal.tail hH1 X) (by positivity)
      _ ≤ (X : ℝ) * (Real.log X) ^ 2 * (2 / yH) :=
          mul_le_mul_of_nonneg_left
            ((div_le_div_iff₀ hH_pos (by positivity)).mpr (by linarith))
            (by positivity)
      _ ≤ 2 * scale X A := by
          unfold scale
          dsimp [yH]
          have hpow : (Real.log X) ^ A * (Real.log X) ^ 2 ≤ (Real.log X) ^ (2 * A + 6) := by
            rw [← Real.rpow_two, ← Real.rpow_add hlog_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
          rw [show (X : ℝ) * (Real.log X) ^ 2 * (2 / (Real.log X) ^ (2 * A + 6)) =
              2 * (X : ℝ) * (Real.log X) ^ 2 / (Real.log X) ^ (2 * A + 6) by ring,
            mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hXr_nn : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
          nlinarith only [hpow, hXr_nn]
  -- 2. Head approximation `1 ≤ a ≤ H` via BV
  have hmirsky_local : ∀ a ∈ Icc 1 H,
      (moebius a : ℝ) * localFactor X (a ^ 2) = mirskyTerm X a := by
    intro a ha
    have ha_pos : 0 < a := (mem_Icc.mp ha).1
    unfold localFactor mirskyTerm artinTerm
    rw [if_neg ha_pos.ne']
    by_cases hcop : Nat.Coprime a X
    · rw [if_pos (hcop.pow_left 2), if_pos hcop, div_eq_mul_inv]
    · have hnot : ¬ Nat.Coprime (a ^ 2) X := fun h =>
        hcop (h.coprime_dvd_left (dvd_pow_self a (by decide)))
      rw [if_neg hnot, if_neg hcop, mul_zero]
  have hhead_err : |(∑ a ∈ Icc 1 H, (moebius a : ℝ) * weightedProg X (a ^ 2)) -
      logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a)| ≤ (B + 1) * scale X A := by
    have hrew : (∑ a ∈ Icc 1 H, (moebius a : ℝ) * weightedProg X (a ^ 2)) -
        logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a) =
        ∑ a ∈ Icc 1 H, (moebius a : ℝ) *
          (weightedProg X (a ^ 2) - logMainTerm X * localFactor X (a ^ 2)) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [← hmirsky_local a ha]; ring
    rw [hrew]
    have hsq_inj : Set.InjOn (fun a : ℕ => a ^ 2) (Icc 1 H) := by
      intro a₁ _ a₂ _ heq
      dsimp at heq
      nlinarith only [heq]
    have himg_sub : (Icc 1 H).image (fun a : ℕ => a ^ 2) ⊆ Icc 1 (H ^ 2) := by
      intro d hd
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
      obtain ⟨ha1, haH⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨Nat.one_le_pow 2 a ha1, Nat.pow_le_pow_left haH 2⟩
    have hsum_bv : (∑ a ∈ Icc 1 H, oddFamily X (a ^ 2)) ≤ ∑ d ∈ Icc 1 (H ^ 2), oddFamily X d := by
      rw [← sum_image hsq_inj]
      exact sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => oddFamily_nonneg X _
    calc |∑ a ∈ Icc 1 H, (moebius a : ℝ) *
            (weightedProg X (a ^ 2) - logMainTerm X * localFactor X (a ^ 2))|
        ≤ ∑ a ∈ Icc 1 H, (Real.log X * oddFamily X (a ^ 2) + (Real.log X) ^ 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
          obtain ⟨ha1, haH⟩ := mem_Icc.mp ha
          have ha2_le : a ^ 2 ≤ X := (Nat.pow_le_pow_left haH 2).trans hH2_le_X
          have hmu : |(moebius a : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          have hwp := weightedProg_approx he hl1 (Nat.one_le_pow 2 a ha1) ha2_le
          have hmin : minProgErr X (a ^ 2) ≤ oddFamily X (a ^ 2) := min_le_left _ _
          rw [abs_mul]
          calc |(moebius a : ℝ)| * |weightedProg X (a ^ 2) - logMainTerm X * localFactor X (a ^ 2)|
              ≤ 1 * (Real.log X * minProgErr X (a ^ 2) + (Real.log X) ^ 2) :=
                mul_le_mul hmu hwp (abs_nonneg _) zero_le_one
            _ ≤ Real.log X * oddFamily X (a ^ 2) + (Real.log X) ^ 2 := by
                linarith [mul_le_mul_of_nonneg_left hmin hlog_pos.le]
      _ = Real.log X * (∑ a ∈ Icc 1 H, oddFamily X (a ^ 2)) + (H : ℝ) * (Real.log X) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ Real.log X * (B * scale X (A + 2)) + (Real.log X) ^ (2 * A + 8) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (hsum_bv.trans (hbvX (H ^ 2) hH2_bv)) hlog_pos.le) ?_
          calc (H : ℝ) * (Real.log X) ^ 2
              ≤ (Real.log X) ^ (2 * A + 6) * (Real.log X) ^ (2 : ℝ) := by
                rw [Real.rpow_two]
                exact mul_le_mul_of_nonneg_right hH_le (sq_nonneg _)
            _ = (Real.log X) ^ (2 * A + 8) := by
                rw [← Real.rpow_add hlog_pos]; congr 1; ring
      _ ≤ B * scale X A + scale X A := by
          refine add_le_add ?_ ?_
          · unfold scale
            rw [show A + 2 = A + 1 + 1 by ring, Real.rpow_add hlog_pos (A + 1) 1, Real.rpow_one]
            have hle_rpow : (Real.log X) ^ A ≤ (Real.log X) ^ (A + 1) :=
              Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
            calc Real.log X * (B * ((X : ℝ) / ((Real.log X) ^ (A + 1) * Real.log X)))
                = B * ((X : ℝ) / (Real.log X) ^ (A + 1)) := by field_simp [hlog_pos.ne']; ring
              _ ≤ B * ((X : ℝ) / (Real.log X) ^ A) :=
                  mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hle_rpow) hB
          · unfold scale
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A), ← Real.rpow_add hlog_pos]
            have hm2 : (Real.log X) ^ (2 * A + 8 + A) ≤ (X : ℝ) / 2 := by
              simpa only [SquareScales.root, Real.rpow_one] using hmarg2
            exact hm2.trans (div_le_self (Nat.cast_nonneg X) (by norm_num))
      _ = (B + 1) * scale X A := by ring
  -- 3. Series tail `a > H` in `mirskyConst X`
  have htail2 : |logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a) -
      logMainTerm X * mirskyConst X| ≤ 8 * scale X A := by
    rw [mirskyConst_eq_tsum hX_pos he, ← mul_sub, abs_mul,
      abs_of_nonneg (logMainTerm_bounds X).1, abs_sub_comm]
    have hst := mirskyTerm_tail (X := X) hH1
    have hsH_lo : (Real.log X) ^ (A + 3) ≤ √(2 * (H : ℝ)) := by
      have hsq : ((Real.log X) ^ (A + 3)) ^ 2 = yH := by
        dsimp [yH]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]
        congr 1; push_cast; ring
      rw [Real.le_sqrt (by positivity) (by positivity), hsq]
      exact hyH_le_2H
    have h4_sH : 4 / √(H : ℝ) ≤ 8 / (Real.log X) ^ (A + 3) := by
      have hs2 : √(2 * (H : ℝ)) ≤ 2 * √(H : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hr2 : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right hr2 (Real.sqrt_nonneg _)
      have hlo : (Real.log X) ^ (A + 3) ≤ 2 * √(H : ℝ) := hsH_lo.trans hs2
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hH_pos) (by positivity)]
      linarith
    calc logMainTerm X * |(∑' a : ℕ, mirskyTerm X a) - (∑ a ∈ Icc 1 H, mirskyTerm X a)|
        ≤ ((X : ℝ) * Real.log X) * (8 / (Real.log X) ^ (A + 3)) :=
          mul_le_mul (logMainTerm_bounds X).2 (hst.trans h4_sH) (abs_nonneg _) (by positivity)
      _ ≤ 8 * scale X A := by
          unfold scale
          rw [show A + 3 = A + 1 + 2 by ring, Real.rpow_add hlog_pos (A + 1) 2, Real.rpow_two]
          have hle_rpow : (Real.log X) ^ A ≤ (Real.log X) ^ (A + 1) * Real.log X := by
            calc (Real.log X) ^ A ≤ (Real.log X) ^ (A + 2) :=
                  Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
              _ = (Real.log X) ^ (A + 1) * Real.log X := by
                  rw [show A + 2 = A + 1 + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one]
          calc ((X : ℝ) * Real.log X) * (8 / ((Real.log X) ^ (A + 1) * (Real.log X) ^ 2))
              = 8 * ((X : ℝ) / ((Real.log X) ^ (A + 1) * Real.log X)) := by
                field_simp [hlog_pos.ne']; ring
            _ ≤ 8 * ((X : ℝ) / (Real.log X) ^ A) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hle_rpow)
                  (by norm_num)
  -- 4. Replace `logMainTerm X` by `X * log X - X`
  have hmc_le : |mirskyConst X| ≤ 6 := by
    rw [mirskyConst_eq_tsum hX_pos he]
    have ht : Tendsto (fun s : Finset ℕ => ∑ a ∈ s, mirskyTerm X a)
        atTop (𝓝 (∑' a : ℕ, mirskyTerm X a)) :=
      (mirskyTerm_summable X).of_norm.hasSum
    apply le_of_tendsto' ht.abs
    intro s
    calc |∑ a ∈ s, mirskyTerm X a|
        ≤ ∑ a ∈ s, ‖mirskyTerm X a‖ := by
          simpa only [Real.norm_eq_abs] using abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ s, ‖artinTerm a‖ := by
          refine sum_le_sum fun a _ => ?_
          unfold mirskyTerm
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
      _ ≤ 6 := artinTerm_finset_sum_le s
  have hlog_rep : |logMainTerm X * mirskyConst X -
      mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ))| ≤ 50 * scale X A := by
    rw [mul_comm (logMainTerm X), ← mul_sub, abs_mul]
    have hlm := logMainTerm_asymptotic (by omega : 4 ≤ X)
    have h5L : 4 * Real.log X + 4 ≤ 5 * (Real.log X) ^ 2 := by nlinarith only [hl4]
    have hL2_scale : (Real.log X) ^ 2 ≤ scale X A := by
      unfold scale
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A), ← Real.rpow_two,
        ← Real.rpow_add hlog_pos, show 2 + A = A + 2 by ring]
      have hm3 : (Real.log X) ^ (A + 2) ≤ (X : ℝ) / 2 := by
        simpa only [SquareScales.root, Real.rpow_one] using hmarg3
      exact hm3.trans (div_le_self (Nat.cast_nonneg X) (by norm_num))
    calc |mirskyConst X| * |logMainTerm X - ((X : ℝ) * Real.log X - (X : ℝ))|
        ≤ 6 * (5 * (Real.log X) ^ 2) :=
          mul_le_mul hmc_le (hlm.trans h5L) (abs_nonneg _) (by norm_num)
      _ ≤ 30 * scale X A := by linarith
      _ ≤ 50 * scale X A := by linarith
  -- Combine all 4 pieces
  have htotal_id : mirskySum X - mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ)) =
      (∑ a ∈ Ioc H X, (moebius a : ℝ) * weightedProg X (a ^ 2)) +
      ((∑ a ∈ Icc 1 H, (moebius a : ℝ) * weightedProg X (a ^ 2)) -
        logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a)) +
      (logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a) -
        logMainTerm X * mirskyConst X) +
      (logMainTerm X * mirskyConst X -
        mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ))) := by
    rw [hsplit]; ring
  rw [htotal_id]
  calc |((∑ a ∈ Ioc H X, (moebius a : ℝ) * weightedProg X (a ^ 2)) +
          ((∑ a ∈ Icc 1 H, (moebius a : ℝ) * weightedProg X (a ^ 2)) -
            logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a)) +
          (logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a) -
            logMainTerm X * mirskyConst X)) +
          (logMainTerm X * mirskyConst X -
            mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ)))|
      ≤ |∑ a ∈ Ioc H X, (moebius a : ℝ) * weightedProg X (a ^ 2)| +
        |(∑ a ∈ Icc 1 H, (moebius a : ℝ) * weightedProg X (a ^ 2)) -
          logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a)| +
        |logMainTerm X * (∑ a ∈ Icc 1 H, mirskyTerm X a) -
          logMainTerm X * mirskyConst X| +
        |logMainTerm X * mirskyConst X -
          mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ))| := by
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        refine (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ 2 * scale X A + (B + 1) * scale X A + 8 * scale X A + 50 * scale X A :=
        add_le_add (add_le_add (add_le_add htail1 hhead_err) htail2) hlog_rep
    _ ≤ (B + 70) * scale X A := by linarith [hs_nn]

/-- Paper 7, Theorem 1.3(ii), non-coprime modulus clause:
    `|S_{2, e}^{stat}(X)| ≤ (log X)^2 ≤ (log X)^3` whenever `gcd(e, X) > 1` (including all even `e`). -/
theorem noncoprime_stat_bound {X e : ℕ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hc : ¬ Nat.Coprime e X) :
    |S2 X e (X - 2)| ≤ (Real.log X) ^ 2 ∧ |S2 X e (X - 2)| ≤ (Real.log X) ^ 3 := by
  have h2 := BadModulus.nonunit_layer hx (Nat.sub_le X 2) hc
  refine ⟨h2, h2.trans ?_⟩
  calc (Real.log X) ^ 2 = (Real.log X) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (Real.log X) ^ 2 * Real.log X := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    _ = (Real.log X) ^ 3 := by ring

theorem odd_primes_inv_p_p_sub_one_le (H : ℕ) :
    (∑ p ∈ (Icc 3 H).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 5 / 12 := by
  have htel : ∀ M : ℕ, 4 ≤ M →
      (∑ n ∈ Ioc 4 M, 1 / ((n : ℝ) * ((n : ℝ) - 1))) + 1 / (M : ℝ) ≤ 1 / 4 := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [sum_Ioc_succ_top hk]
      have hstep : 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) +
          1 / ((k + 1 : ℕ) : ℝ) = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
      linarith
  by_cases hH3 : H < 3
  · rw [Icc_eq_empty (by omega), filter_empty, sum_empty]; norm_num
  have hsplit : (Icc 3 H).filter Nat.Prime ⊆ insert 3 (Ioc 4 H) := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    obtain ⟨hp3, hpH⟩ := mem_Icc.mp hI
    have hne4 : p ≠ 4 := by rintro rfl; norm_num at hpr
    rw [mem_insert, mem_Ioc]
    omega
  calc (∑ p ∈ (Icc 3 H).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1)))
      ≤ ∑ n ∈ insert 3 (Ioc 4 H), 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        refine sum_le_sum_of_subset_of_nonneg hsplit fun n hn _ => ?_
        have hn3 : (3 : ℝ) ≤ n := by
          rw [mem_insert, mem_Ioc] at hn
          rcases hn with rfl | h4
          · norm_num
          · exact_mod_cast (show 3 ≤ n by omega)
        have hden : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
        exact one_div_nonneg.mpr hden
    _ = 1 / 6 + ∑ n ∈ Ioc 4 H, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        rw [sum_insert (by simp)]
        norm_num
    _ ≤ 1 / 6 + 1 / 4 := by
        refine add_le_add_left ?_ _
        rcases lt_or_ge H 4 with hlt | hge
        · rw [Ioc_eq_empty (by omega), sum_empty]; norm_num
        · exact (le_add_of_nonneg_right (by positivity)).trans (htel H hge)
    _ = 5 / 12 := by norm_num

theorem totient_mul_prime_sq_ge {e p : ℕ} (he : 0 < e) (hp : p.Prime) :
    (e.totient : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) ≤ ((e * p ^ 2).totient : ℝ) := by
  have h := Paper7VaughanMu.totient_mul_gcd_eq he (pow_pos hp.pos 2)
  have hg_pos : 0 < Nat.gcd e (p ^ 2) := Nat.gcd_pos_of_pos_left _ he
  have hgt_pos : (0 : ℝ) < (Nat.gcd e (p ^ 2)).totient :=
    by exact_mod_cast Nat.totient_pos.mpr hg_pos
  have hgt_le : ((Nat.gcd e (p ^ 2)).totient : ℝ) ≤ (Nat.gcd e (p ^ 2) : ℝ) :=
    by exact_mod_cast Nat.totient_le (Nat.gcd e (p ^ 2))
  have hp2 : ((p ^ 2).totient : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    have ht : (p ^ 2).totient = p * (p - 1) := by
      simpa using Nat.totient_prime_pow hp (by decide : 0 < 2)
    rw [ht, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
  have hp1_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [hp2] at h
  apply le_of_mul_le_mul_right _ hgt_pos
  calc (e.totient : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) * ((Nat.gcd e (p ^ 2)).totient : ℝ)
      ≤ (e.totient : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) * (Nat.gcd e (p ^ 2) : ℝ) :=
        mul_le_mul_of_nonneg_left hgt_le (by positivity)
    _ = ((e * p ^ 2).totient : ℝ) * ((Nat.gcd e (p ^ 2)).totient : ℝ) := h.symm

theorem bonferroni_moebius_sq {m X : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    1 - (∑ p ∈ (Icc 2 X).filter Nat.Prime, if p ^ 2 ∣ m then (1 : ℝ) else 0) ≤
      ((moebius m : ℝ) ^ 2) := by
  rw [moebius_sq_eq_ite_squarefree hm1]
  by_cases hsf : Squarefree m
  · rw [if_pos hsf]
    have hzero : (∑ p ∈ (Icc 2 X).filter Nat.Prime, if p ^ 2 ∣ m then (1 : ℝ) else 0) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hpr := (mem_filter.mp hp).2
      rw [if_neg]
      intro hdvd
      rw [sq] at hdvd
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf) p hpr hdvd
    linarith
  · rw [if_neg hsf]
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push_neg at hsf
    obtain ⟨p, hpr, hpp⟩ := hsf
    have hp_le : p ≤ m := (Nat.le_mul_of_pos_left p hpr.pos).trans (Nat.le_of_dvd hm1 hpp)
    have hp_mem : p ∈ (Icc 2 X).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hp_le.trans hmX⟩, hpr⟩
    have hp2_dvd : p ^ 2 ∣ m := by rwa [sq]
    have hge1 : (1 : ℝ) ≤ ∑ q ∈ (Icc 2 X).filter Nat.Prime, if q ^ 2 ∣ m then (1 : ℝ) else 0 := by
      have hle := single_le_sum (f := fun q => if q ^ 2 ∣ m then (1 : ℝ) else 0)
        (fun _ _ => by dsimp; split_ifs <;> norm_num) hp_mem
      simpa only [if_pos hp2_dvd] using hle
    linarith

/-- Paper 7, Theorem 1.3(ii), coprime odd modulus clause:
    For every fixed odd modulus `e ≥ 1`, the unsigned mass of `S_{2, e}^{stat}(X)` satisfies
    `(1 / (2 * φ(e))) * X * log X ≤ unsignedLayerMass X e ≤ (2 / φ(e)) * X * log X`
    for all sufficiently large even `X` coprime to `e` (hence `Θ(X * log X / φ(e))`). -/
theorem coprime_odd_unsigned_theta {e : ℕ} (he_pos : 1 ≤ e) (_he_odd : _root_.Odd e) :
    ∀ᶠ X : ℕ in atTop, Even X → Nat.Coprime e X →
      (1 / (2 * (e.totient : ℝ))) * ((X : ℝ) * Real.log X) ≤ unsignedLayerMass X e ∧
      unsignedLayerMass X e ≤ (2 / (e.totient : ℝ)) * ((X : ℝ) * Real.log X) := by
  obtain ⟨B, hB, hbv⟩ := OddProgressions.odd_family_bv (b := 3) (by norm_num)
  have het_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
  have het_ge1 : (1 : ℝ) ≤ e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
  have her_pos : (0 : ℝ) < e := by exact_mod_cast he_pos
  have hloge_nn : 0 ≤ Real.log e := Real.log_nonneg (by exact_mod_cast he_pos)
  have hlog_thresh := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max (4 : ℝ) ((e : ℝ) + 240 * ((e.totient : ℝ) * (B + Real.log e + 40)))))
  filter_upwards [hbv, absorb 1, hlog_thresh,
    eventually_ge_atTop (4 * e + 16),
    SquareScales.margin (7 + 11) (1 / 2) (by norm_num),
    SquareScales.margin 5 1 (by norm_num)]
    with X hbvX hx hlog_big hX_ge hmarg1 hmarg2 heX hcop_e
  obtain ⟨_, hl1, _⟩ := hx
  have hl4 : (4 : ℝ) ≤ Real.log X := (le_max_left _ _).trans hlog_big
  have hl_e : (e : ℝ) + 240 * ((e.totient : ℝ) * (B + Real.log e + 40)) ≤ Real.log X :=
    (le_max_right _ _).trans hlog_big
  have he_le_log : (e : ℝ) ≤ Real.log X := by
    have : 0 ≤ 240 * ((e.totient : ℝ) * (B + Real.log e + 40)) := by positivity
    linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hX4 : 4 ≤ X := by omega
  have hXr_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let yH : ℝ := (Real.log X) ^ 3
  let H : ℕ := ⌊yH⌋₊
  have hyH_ge4 : 4 ≤ yH := by
    calc (4 : ℝ) ≤ (4 : ℝ) ^ 3 := by norm_num
      _ ≤ yH := pow_le_pow_left₀ (by norm_num) hl4 3
  have hH_ge4 : 4 ≤ H := Nat.le_floor (by simpa using hyH_ge4)
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hH_le : (H : ℝ) ≤ yH := Nat.floor_le (by positivity)
  have hyH_le_2H : yH ≤ 2 * (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one yH
    have hH4r : (4 : ℝ) ≤ H := by exact_mod_cast hH_ge4
    linarith only [hlt, hH4r]
  have heH2_bv : ((e * H ^ 2 : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X) ^ ((3 : ℝ) + 8) := by
    rw [Nat.cast_mul, Nat.cast_pow, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    have hsq : (e : ℝ) * (H : ℝ) ^ 2 ≤ (Real.log X) ^ (7 : ℝ) := by
      calc (e : ℝ) * (H : ℝ) ^ 2
          ≤ Real.log X * yH ^ 2 :=
            mul_le_mul he_le_log (pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2)
              (sq_nonneg _) hlog_pos.le
        _ = (Real.log X) ^ 7 := by dsimp [yH]; ring
        _ = (Real.log X) ^ (7 : ℝ) := by
            rw [← Real.rpow_natCast (Real.log X) 7]; norm_num
    calc (e : ℝ) * (H : ℝ) ^ 2 * (Real.log X) ^ ((3 : ℝ) + 8)
        ≤ (Real.log X) ^ (7 : ℝ) * (Real.log X) ^ (11 : ℝ) := by
          rw [show (3 : ℝ) + 8 = 11 by norm_num]
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (Real.log X) ^ ((7 : ℝ) + 11) := (Real.rpow_add hlog_pos 7 11).symm
      _ ≤ Real.sqrt X := by
          have hm1 : (Real.log X) ^ ((7 : ℝ) + 11) ≤ Real.sqrt X / 2 := by
            simpa only [SquareScales.root, ← Real.sqrt_eq_rpow] using hmarg1
          exact hm1.trans (div_le_self (Real.sqrt_nonneg _) (by norm_num))
  have heH2_le_X : e * H ^ 2 ≤ X := by
    have h1 : ((e * H ^ 2 : ℕ) : ℝ) ≤ Real.sqrt X :=
      heH2_bv.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl1 (by norm_num)))
    have h2 : e * H ^ 2 ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
      exact_mod_cast hsq
    exact h2.trans (Nat.sqrt_le_self X)
  have he_le_X : e ≤ X := (Nat.le_mul_of_pos_right e (pow_pos hH1 2)).trans heH2_le_X
  have hHX : H ≤ X := by
    have h1 : H ≤ H ^ 2 := Nat.le_self_pow (by decide) H
    have h2 : H ^ 2 ≤ e * H ^ 2 := Nat.le_mul_of_pos_left _ he_pos
    exact (h1.trans h2).trans heH2_le_X
  have hbv_eH2 : (∑ d ∈ Icc 1 (e * H ^ 2), oddFamily X d) ≤ B * scale X 3 :=
    hbvX (e * H ^ 2) heH2_bv
  have hoddfam_e : oddFamily X e ≤ B * scale X 3 := by
    have hmem : e ∈ Icc 1 (e * H ^ 2) :=
      mem_Icc.mpr ⟨he_pos, Nat.le_mul_of_pos_right e (pow_pos hH1 2)⟩
    exact (single_le_sum (fun d _ => oddFamily_nonneg X d) hmem).trans hbv_eH2
  have hscale3_le : Real.log X * scale X 3 ≤ (X : ℝ) / (Real.log X) ^ 2 := by
    unfold scale
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hlog_pos 2 1,
      Real.rpow_two, Real.rpow_one]
    apply le_of_eq; field_simp [hlog_pos.ne']; ring
  have hL5_le_X : (Real.log X) ^ 5 ≤ (X : ℝ) := by
    rw [← Real.rpow_natCast (Real.log X) 5]
    have hm2 : (Real.log X) ^ (((5 : ℕ) : ℝ)) ≤ (X : ℝ) / 2 := by
      simpa only [SquareScales.root, Real.rpow_one, Nat.cast_ofNat] using hmarg2
    exact hm2.trans (div_le_self (Nat.cast_nonneg X) (by norm_num))
  have hL2_le_X : (Real.log X) ^ 2 ≤ (X : ℝ) :=
    (pow_le_pow_right₀ hl1 (by decide : 2 ≤ 5)).trans hL5_le_X
  -- Part 1: Upper bound `unsignedLayerMass X e ≤ (2 / φ(e)) * X * log X`
  have hupper : unsignedLayerMass X e ≤ (2 / (e.totient : ℝ)) * ((X : ℝ) * Real.log X) := by
    have hle_wp : unsignedLayerMass X e ≤ weightedProg X e := by
      unfold unsignedLayerMass weightedProg
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hI, hm⟩ := mem_filter.mp hn
      obtain ⟨_, hn2⟩ := mem_Icc.mp hI
      have hdvd : e ∣ X - n := (Nat.modEq_iff_dvd' (by omega)).mp hm
      have hq_pos : 1 ≤ (X - n) / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he_pos
      have hq_le : (X - n) / e ≤ X - n := Nat.div_le_self _ _
      have hlog_q_nn : 0 ≤ Real.log (((X - n) / e : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hq_pos)
      have hlog_q_le : Real.log (((X - n) / e : ℕ) : ℝ) ≤ Real.log ((X - n : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le)
      have hmu2_le : ((moebius ((X - n) / e) : ℝ) ^ 2) ≤ 1 := by
        rw [moebius_sq_eq_ite_squarefree hq_pos]; split_ifs <;> norm_num
      calc vonMangoldt n * ((moebius ((X - n) / e) : ℝ) ^ 2) * Real.log (((X - n) / e : ℕ) : ℝ)
          ≤ (vonMangoldt n * 1) * Real.log ((X - n : ℕ) : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmu2_le vonMangoldt_nonneg)
              hlog_q_le hlog_q_nn (mul_nonneg vonMangoldt_nonneg zero_le_one)
        _ = vonMangoldt n * Real.log ((X - n : ℕ) : ℝ) := by ring
    have hwp_app := (abs_le.mp (weightedProg_approx heX hl1 he_pos he_le_X)).2
    have hlf_e : localFactor X e = (e.totient : ℝ)⁻¹ := if_pos hcop_e
    have hmin_e : minProgErr X e ≤ oddFamily X e := min_le_left _ _
    have herr_e : Real.log X * minProgErr X e + (Real.log X) ^ 2 ≤ (B + 1) * (X : ℝ) := by
      have h1 : Real.log X * minProgErr X e ≤ B * (X : ℝ) := by
        calc Real.log X * minProgErr X e
            ≤ Real.log X * (B * scale X 3) :=
              mul_le_mul_of_nonneg_left (hmin_e.trans hoddfam_e) hlog_pos.le
          _ = B * (Real.log X * scale X 3) := by ring
          _ ≤ B * ((X : ℝ) / (Real.log X) ^ 2) := mul_le_mul_of_nonneg_left hscale3_le hB
          _ ≤ B * (X : ℝ) :=
              mul_le_mul_of_nonneg_left
                (div_le_self (Nat.cast_nonneg X) (one_le_pow₀ hl1)) hB
      linarith
    have hmargin_up : (B + 1) * (X : ℝ) ≤ ((X : ℝ) * Real.log X) / (e.totient : ℝ) := by
      rw [le_div_iff₀ het_pos]
      have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
      have h1 : (B + 1) * (e.totient : ℝ) ≤ Real.log X := by
        nlinarith only [hl_e, he0, het_ge1, hB, hloge_nn]
      calc (B + 1) * (X : ℝ) * (e.totient : ℝ)
          = (X : ℝ) * ((B + 1) * (e.totient : ℝ)) := by ring
        _ ≤ (X : ℝ) * Real.log X := mul_le_mul_of_nonneg_left h1 hXr_pos.le
    calc unsignedLayerMass X e
        ≤ logMainTerm X * (e.totient : ℝ)⁻¹ + (Real.log X * minProgErr X e + (Real.log X) ^ 2) := by
          rw [hlf_e] at hwp_app; linarith
      _ ≤ ((X : ℝ) * Real.log X) / (e.totient : ℝ) + (B + 1) * (X : ℝ) := by
          rw [div_eq_mul_inv]
          exact add_le_add (mul_le_mul_of_nonneg_right (logMainTerm_bounds X).2 (by positivity)) herr_e
      _ ≤ ((X : ℝ) * Real.log X) / (e.totient : ℝ) + ((X : ℝ) * Real.log X) / (e.totient : ℝ) :=
          add_le_add_left hmargin_up _
      _ = (2 / (e.totient : ℝ)) * ((X : ℝ) * Real.log X) := by ring
  -- Part 2: Lower bound `(1 / (2 * φ(e))) * X * log X ≤ unsignedLayerMass X e`
  refine ⟨?_, hupper⟩
  -- Bonferroni pointwise -> sum lower bound
  have hbonf_sum :
      (weightedProg X e - Real.log e * ProgressionBridge.prefixSum X e (X - 2)) -
        (∑ p ∈ (Icc 2 X).filter Nat.Prime, weightedProg X (e * p ^ 2)) ≤
      unsignedLayerMass X e := by
    let Se := (Icc 1 (X - 2)).filter (fun n => Nat.ModEq e n X)
    have hmain_id : (∑ n ∈ Se, vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)) =
        weightedProg X e - Real.log e * ProgressionBridge.prefixSum X e (X - 2) := by
      have hterm : ∀ n ∈ Se,
          vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ) =
            vonMangoldt n * Real.log ((X - n : ℕ) : ℝ) - Real.log e * vonMangoldt n := by
        intro n hn
        obtain ⟨hI, hm⟩ := mem_filter.mp hn
        obtain ⟨_, hn2⟩ := mem_Icc.mp hI
        have hdvd : e ∣ X - n := (Nat.modEq_iff_dvd' (by omega)).mp hm
        have hq_pos : 0 < (X - n) / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he_pos
        have hmul_eq : ((X - n : ℕ) : ℝ) = (e : ℝ) * (((X - n) / e : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [hmul_eq, Real.log_mul her_pos.ne' (by exact_mod_cast hq_pos.ne')]
        ring
      rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum]
      rfl
    have hpen_le : (∑ n ∈ Se, ∑ p ∈ (Icc 2 X).filter Nat.Prime,
        if p ^ 2 ∣ (X - n) / e then
          vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)
        else 0) ≤
        ∑ p ∈ (Icc 2 X).filter Nat.Prime, weightedProg X (e * p ^ 2) := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter]
      unfold weightedProg
      have hsub_ep : Se.filter (fun n => p ^ 2 ∣ (X - n) / e) ⊆
          (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (e * p ^ 2) n X) := by
        intro n hn
        obtain ⟨hnSe, hp2⟩ := mem_filter.mp hn
        obtain ⟨hI, hme⟩ := mem_filter.mp hnSe
        have hnX : n ≤ X := (mem_Icc.mp hI).2.trans (Nat.sub_le X 2)
        have he_dvd : e ∣ X - n := (Nat.modEq_iff_dvd' hnX).mp hme
        have hep_dvd : e * p ^ 2 ∣ X - n := by
          rw [← Nat.mul_div_cancel' he_dvd]
          exact Nat.mul_dvd_mul_left e hp2
        exact mem_filter.mpr ⟨hI, (Nat.modEq_iff_dvd' hnX).mpr hep_dvd⟩
      refine (sum_le_sum fun n hn => ?_).trans
        (sum_le_sum_of_subset_of_nonneg hsub_ep fun n hn _ => ?_)
      · obtain ⟨hnSe, _⟩ := mem_filter.mp hn
        obtain ⟨hI, hme⟩ := mem_filter.mp hnSe
        obtain ⟨_, hn2⟩ := mem_Icc.mp hI
        have he_dvd : e ∣ X - n := (Nat.modEq_iff_dvd' (by omega)).mp hme
        have hq_pos : 0 < (X - n) / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_pos
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hq_pos)
            (by exact_mod_cast Nat.div_le_self (X - n) e))
          vonMangoldt_nonneg
      · have hn2 := (mem_Icc.mp (mem_filter.mp hn).1).2
        exact mul_nonneg vonMangoldt_nonneg
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - n by omega)))
    have hpt_bonf : (∑ n ∈ Se, vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)) -
        (∑ n ∈ Se, ∑ p ∈ (Icc 2 X).filter Nat.Prime,
          if p ^ 2 ∣ (X - n) / e then
            vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)
          else 0) ≤ unsignedLayerMass X e := by
      rw [← sum_sub_distrib]
      unfold unsignedLayerMass
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hI, hme⟩ := mem_filter.mp hn
      obtain ⟨_, hn2⟩ := mem_Icc.mp hI
      have he_dvd : e ∣ X - n := (Nat.modEq_iff_dvd' (by omega)).mp hme
      have hq1 : 1 ≤ (X - n) / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_pos
      have hqX : (X - n) / e ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le X n)
      have hb := bonferroni_moebius_sq hq1 hqX
      have hw_nn : 0 ≤ vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ) :=
        mul_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast hq1))
      have hmul := mul_le_mul_of_nonneg_right hb hw_nn
      have hrew_lhs : (1 - ∑ p ∈ (Icc 2 X).filter Nat.Prime,
            if p ^ 2 ∣ (X - n) / e then (1 : ℝ) else 0) *
          (vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)) =
          vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ) -
          ∑ p ∈ (Icc 2 X).filter Nat.Prime,
            if p ^ 2 ∣ (X - n) / e then
              vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)
            else 0 := by
        rw [sub_mul, one_mul, sum_mul]
        congr 1
        refine sum_congr rfl fun p _ => by split_ifs <;> ring
      have hrew_rhs : ((moebius ((X - n) / e) : ℝ) ^ 2) *
          (vonMangoldt n * Real.log (((X - n) / e : ℕ) : ℝ)) =
          vonMangoldt n * ((moebius ((X - n) / e) : ℝ) ^ 2) *
            Real.log (((X - n) / e : ℕ) : ℝ) := by ring
      linarith
    linarith [hmain_id, hpen_le, hpt_bonf]
  -- Lower bound on `weightedProg X e - Real.log e * prefixSum X e (X - 2)`
  have hmain_lo :
      ((X : ℝ) * Real.log X - (X : ℝ) - 4 * Real.log X - 4) / (e.totient : ℝ) -
        (B + 1) * (X : ℝ) -
        (Real.log e * ((X : ℝ) / (e.totient : ℝ)) + B * (X : ℝ)) ≤
      weightedProg X e - Real.log e * ProgressionBridge.prefixSum X e (X - 2) := by
    have hwp_lo := (abs_le.mp (weightedProg_approx heX hl1 he_pos he_le_X)).1
    have hlf_e : localFactor X e = (e.totient : ℝ)⁻¹ := if_pos hcop_e
    rw [hlf_e] at hwp_lo
    have hmin_e : minProgErr X e ≤ oddFamily X e := min_le_left _ _
    have herr_e : Real.log X * minProgErr X e + (Real.log X) ^ 2 ≤ (B + 1) * (X : ℝ) := by
      have h1 : Real.log X * minProgErr X e ≤ B * (X : ℝ) := by
        calc Real.log X * minProgErr X e
            ≤ Real.log X * (B * scale X 3) :=
              mul_le_mul_of_nonneg_left (hmin_e.trans hoddfam_e) hlog_pos.le
          _ = B * (Real.log X * scale X 3) := by ring
          _ ≤ B * ((X : ℝ) / (Real.log X) ^ 2) := mul_le_mul_of_nonneg_left hscale3_le hB
          _ ≤ B * (X : ℝ) :=
              mul_le_mul_of_nonneg_left
                (div_le_self (Nat.cast_nonneg X) (one_le_pow₀ hl1)) hB
      linarith
    have hlm_lo := (abs_le.mp (logMainTerm_asymptotic hX4)).1
    have hlm_div : ((X : ℝ) * Real.log X - (X : ℝ) - 4 * Real.log X - 4) / (e.totient : ℝ) ≤
        logMainTerm X * (e.totient : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hpref_up : ProgressionBridge.prefixSum X e (X - 2) ≤
        (X : ℝ) / (e.totient : ℝ) + B * scale X 3 := by
      have hodd_e : _root_.Odd e := _he_odd
      have hbv_pt : |ProgressionBridge.prefixSum X e (X - 2) -
          ((X - 2 : ℕ) : ℝ) * localFactor X e| ≤ oddFamily X e := by
        rw [oddFamily, if_pos hodd_e]
        exact BVCharacter.estimate he_pos hcop_e (Nat.sub_le X 2)
      have h1 := (abs_le.mp hbv_pt).2
      rw [hlf_e] at h1
      have hsub_le : ((X - 2 : ℕ) : ℝ) * (e.totient : ℝ)⁻¹ ≤ (X : ℝ) / (e.totient : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X 2) (by positivity)
      linarith [hoddfam_e]
    have hsc3_loge : Real.log e * (B * scale X 3) ≤ B * (X : ℝ) := by
      unfold scale
      have hle_den : Real.log e ≤ (Real.log X) ^ (3 : ℝ) := by
        calc Real.log e ≤ (e : ℝ) :=
              (Real.log_le_sub_one_of_pos her_pos).trans (by linarith)
          _ ≤ Real.log X := he_le_log
          _ = (Real.log X) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (Real.log X) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
      calc Real.log e * (B * ((X : ℝ) / (Real.log X) ^ (3 : ℝ)))
          = B * (X : ℝ) * (Real.log e / (Real.log X) ^ (3 : ℝ)) := by ring
        _ ≤ B * (X : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hle_den) (by positivity)
        _ = B * (X : ℝ) := mul_one _
    have hloge_mul : Real.log e * ProgressionBridge.prefixSum X e (X - 2) ≤
        Real.log e * ((X : ℝ) / (e.totient : ℝ)) + B * (X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hpref_up hloge_nn
      rw [mul_add] at hm
      linarith [hsc3_loge]
    linarith
  -- Upper bound on `∑ p ∈ (Icc 2 X).filter Prime, weightedProg X (e * p^2)`
  have hpen_bound :
      (∑ p ∈ (Icc 2 X).filter Nat.Prime, weightedProg X (e * p ^ 2)) ≤
        (5 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) + (B + 4) * (X : ℝ) := by
    have hpart : (Icc 2 X).filter Nat.Prime =
        ({2} : Finset ℕ) ∪ ((Icc 3 H).filter Nat.Prime ∪ (Ioc H X).filter Nat.Prime) := by
      ext p
      simp only [mem_filter, mem_Icc, mem_union, mem_singleton, mem_Ioc]
      constructor
      · rintro ⟨⟨hp2, hpX⟩, hpr⟩
        rcases eq_or_lt_of_le hp2 with rfl | hp3
        · exact Or.inl rfl
        · rcases le_or_lt p H with hpH | hHp
          · exact Or.inr (Or.inl ⟨⟨hp3, hpH⟩, hpr⟩)
          · exact Or.inr (Or.inr ⟨⟨hHp, hpX⟩, hpr⟩)
      · rintro (rfl | ⟨⟨hp3, hpH⟩, hpr⟩ | ⟨⟨hHp, hpX⟩, hpr⟩)
        · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpH.trans hHX⟩, hpr⟩
        · exact ⟨⟨by omega, hpX⟩, hpr⟩
    have hdisj1 : Disjoint ({2} : Finset ℕ)
        ((Icc 3 H).filter Nat.Prime ∪ (Ioc H X).filter Nat.Prime) := by
      rw [disjoint_singleton_left]
      simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
      omega
    have hdisj2 : Disjoint ((Icc 3 H).filter Nat.Prime) ((Ioc H X).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p h1 h2
      have hpH := (mem_Icc.mp (mem_filter.mp h1).1).2
      have hHp := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega
    rw [hpart, sum_union hdisj1, sum_union hdisj2, sum_singleton]
    -- 1. `p = 2`
    have hp2_bound : weightedProg X (e * 2 ^ 2) ≤ (X : ℝ) := by
      have hnot_cop : ¬ Nat.Coprime (e * 2 ^ 2) X := by
        intro hc
        have h2X : 2 ∣ X := even_iff_two_dvd.mp heX
        have h2e4 : 2 ∣ e * 2 ^ 2 := ⟨e * 2, by ring⟩
        have h2g : 2 ∣ Nat.gcd (e * 2 ^ 2) X := Nat.dvd_gcd h2e4 h2X
        rw [hc.gcd_eq_one] at h2g; norm_num at h2g
      have hwp_direct : weightedProg X (e * 2 ^ 2) ≤ (Real.log X) ^ 2 := by
        unfold weightedProg
        calc (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (e * 2 ^ 2) n X),
                vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))
            ≤ (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq (e * 2 ^ 2) n X),
                vonMangoldt n) * Real.log X := by
              rw [sum_mul]
              refine sum_le_sum fun n hn => ?_
              have hn2 := (mem_Icc.mp (mem_filter.mp hn).1).2
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_log (by exact_mod_cast (show 0 < X - n by omega))
                  (by exact_mod_cast Nat.sub_le X n))
                vonMangoldt_nonneg
          _ ≤ Real.log X * Real.log X := by
              refine mul_le_mul_of_nonneg_right (BadModulus.psi_nonunit (by omega) hnot_cop _ ?_)
                hlog_pos.le
              intro n hn
              obtain ⟨hI, hm⟩ := mem_filter.mp hn
              exact ⟨(mem_Icc.mp hI).2.trans (Nat.sub_le X 2), hm⟩
          _ = (Real.log X) ^ 2 := (sq _).symm
      exact hwp_direct.trans hL2_le_X
    -- 2. `3 ≤ p ≤ H`
    have hmid_bound : (∑ p ∈ (Icc 3 H).filter Nat.Prime, weightedProg X (e * p ^ 2)) ≤
        (5 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) + (B + 1) * (X : ℝ) := by
      have hinj_ep : Set.InjOn (fun p : ℕ => e * p ^ 2) ((Icc 3 H).filter Nat.Prime) := by
        intro p₁ _ p₂ _ heq
        dsimp at heq
        have hp_sq : p₁ ^ 2 = p₂ ^ 2 := Nat.eq_of_mul_eq_mul_left he_pos heq
        nlinarith only [hp_sq]
      have himg_ep : ((Icc 3 H).filter Nat.Prime).image (fun p : ℕ => e * p ^ 2) ⊆
          Icc 1 (e * H ^ 2) := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
        obtain ⟨hp3, hpH⟩ := mem_Icc.mp (mem_filter.mp hp).1
        exact mem_Icc.mpr ⟨Nat.mul_pos he_pos (pow_pos (by omega) 2),
          Nat.mul_le_mul_left e (Nat.pow_le_pow_left hpH 2)⟩
      have hbv_mid : (∑ p ∈ (Icc 3 H).filter Nat.Prime, oddFamily X (e * p ^ 2)) ≤
          B * scale X 3 := by
        rw [← sum_image hinj_ep]
        exact (sum_le_sum_of_subset_of_nonneg himg_ep fun _ _ _ => oddFamily_nonneg X _).trans
          hbv_eH2
      calc (∑ p ∈ (Icc 3 H).filter Nat.Prime, weightedProg X (e * p ^ 2))
          ≤ ∑ p ∈ (Icc 3 H).filter Nat.Prime,
              (((X : ℝ) * Real.log X / (e.totient : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) +
                Real.log X * oddFamily X (e * p ^ 2) + (Real.log X) ^ 2) := by
            refine sum_le_sum fun p hp => ?_
            obtain ⟨hI, hpr⟩ := mem_filter.mp hp
            obtain ⟨hp3, hpH⟩ := mem_Icc.mp hI
            have hep_pos : 1 ≤ e * p ^ 2 := Nat.mul_pos he_pos (pow_pos (by omega) 2)
            have hep_le : e * p ^ 2 ≤ X :=
              (Nat.mul_le_mul_left e (Nat.pow_le_pow_left hpH 2)).trans heH2_le_X
            have hwp := (abs_le.mp (weightedProg_approx heX hl1 hep_pos hep_le)).2
            have hmin : minProgErr X (e * p ^ 2) ≤ oddFamily X (e * p ^ 2) := min_le_left _ _
            have hlf_le : localFactor X (e * p ^ 2) ≤
                (1 / (e.totient : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              unfold localFactor
              split_ifs
              · have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
                have hden_pos : 0 < (e.totient : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) := by
                  have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith only [hp3r]
                  positivity
                have htot_ge := totient_mul_prime_sq_ge he_pos hpr
                calc (((e * p ^ 2).totient : ℝ))⁻¹
                    = 1 / (((e * p ^ 2).totient : ℝ)) := (one_div _).symm
                  _ ≤ 1 / ((e.totient : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))) :=
                      one_div_le_one_div_of_le hden_pos htot_ge
                  _ = (1 / (e.totient : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
                      rw [one_div, one_div, one_div, mul_inv]
              · have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
                have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith only [hp3r]
                positivity
            have hmain_p : logMainTerm X * localFactor X (e * p ^ 2) ≤
                ((X : ℝ) * Real.log X / (e.totient : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              calc logMainTerm X * localFactor X (e * p ^ 2)
                  ≤ ((X : ℝ) * Real.log X) *
                      ((1 / (e.totient : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
                    mul_le_mul (logMainTerm_bounds X).2 hlf_le
                      (ProgressionBridge.local_unit hep_pos).1 (by positivity)
                _ = ((X : ℝ) * Real.log X / (e.totient : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
                    ring
            have hm_err := mul_le_mul_of_nonneg_left hmin hlog_pos.le
            linarith only [hwp, hmain_p, hm_err]
        _ = ((X : ℝ) * Real.log X / (e.totient : ℝ)) *
              (∑ p ∈ (Icc 3 H).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1))) +
            Real.log X * (∑ p ∈ (Icc 3 H).filter Nat.Prime, oddFamily X (e * p ^ 2)) +
            (((Icc 3 H).filter Nat.Prime).card : ℝ) * (Real.log X) ^ 2 := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
        _ ≤ ((X : ℝ) * Real.log X / (e.totient : ℝ)) * (5 / 12 : ℝ) +
            B * (X : ℝ) + (X : ℝ) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left (odd_primes_inv_p_p_sub_one_le H) (by positivity)
            · calc Real.log X * (∑ p ∈ (Icc 3 H).filter Nat.Prime, oddFamily X (e * p ^ 2))
                  ≤ Real.log X * (B * scale X 3) :=
                    mul_le_mul_of_nonneg_left hbv_mid hlog_pos.le
                _ = B * (Real.log X * scale X 3) := by ring
                _ ≤ B * ((X : ℝ) / (Real.log X) ^ 2) := mul_le_mul_of_nonneg_left hscale3_le hB
                _ ≤ B * (X : ℝ) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_self (Nat.cast_nonneg X) (one_le_pow₀ hl1)) hB
            · have hcard_H : (((Icc 3 H).filter Nat.Prime).card : ℝ) ≤ (H : ℝ) := by
                have hc : ((Icc 3 H).filter Nat.Prime).card ≤ H :=
                  (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
                exact_mod_cast hc
              calc (((Icc 3 H).filter Nat.Prime).card : ℝ) * (Real.log X) ^ 2
                  ≤ yH * (Real.log X) ^ 2 :=
                    mul_le_mul_of_nonneg_right (hcard_H.trans hH_le) (sq_nonneg _)
                _ = (Real.log X) ^ 5 := by dsimp [yH]; ring
                _ ≤ (X : ℝ) := hL5_le_X
        _ = (5 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) + (B + 1) * (X : ℝ) := by ring
    -- 3. `H < p ≤ X`
    have htail_bound : (∑ p ∈ (Ioc H X).filter Nat.Prime, weightedProg X (e * p ^ 2)) ≤
        2 * (X : ℝ) := by
      calc (∑ p ∈ (Ioc H X).filter Nat.Prime, weightedProg X (e * p ^ 2))
          ≤ ∑ p ∈ Ioc H X, weightedProg X (e * p ^ 2) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
              (weightedProg_div_bound hl1
                (Nat.mul_pos he_pos (pow_pos (hH1.trans (mem_Ioc.mp hp).1.le) 2))).1
        _ ≤ ∑ p ∈ Ioc H X, (X : ℝ) * (Real.log X) ^ 2 * (1 / (p : ℝ) ^ 2) := by
            refine sum_le_sum fun p hp => ?_
            have hp1 : 1 ≤ p := hH1.trans (mem_Ioc.mp hp).1.le
            have hle := (weightedProg_div_bound hl1 (Nat.mul_pos he_pos (pow_pos hp1 2))).2
            have hden : (p : ℝ) ^ 2 ≤ ((e * p ^ 2 : ℕ) : ℝ) := by
              push_cast
              have he1r : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
              have hp2_nn : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg (p : ℝ)
              nlinarith only [he1r, hp2_nn]
            have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
            calc weightedProg X (e * p ^ 2)
                ≤ (X : ℝ) * (Real.log X) ^ 2 / ((e * p ^ 2 : ℕ) : ℝ) := hle
              _ ≤ (X : ℝ) * (Real.log X) ^ 2 / (p : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (pow_pos hp_pos 2) hden
              _ = (X : ℝ) * (Real.log X) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
        _ = (X : ℝ) * (Real.log X) ^ 2 * ∑ p ∈ Ioc H X, 1 / (p : ℝ) ^ 2 := by rw [← mul_sum]
        _ ≤ (X : ℝ) * (Real.log X) ^ 2 * (1 / (H : ℝ)) :=
            mul_le_mul_of_nonneg_left (RootReciprocal.tail hH1 X) (by positivity)
        _ ≤ (X : ℝ) * (Real.log X) ^ 2 * (2 / yH) :=
            mul_le_mul_of_nonneg_left
              ((div_le_div_iff₀ hH_pos (by positivity)).mpr (by linarith only [hyH_le_2H]))
              (by positivity)
        _ = 2 * (X : ℝ) / Real.log X := by
            dsimp [yH]
            field_simp [hlog_pos.ne']; ring
        _ ≤ 2 * (X : ℝ) := div_le_self (by positivity) hl1
    exact (add_le_add hp2_bound (add_le_add hmid_bound htail_bound)).trans_eq (by ring)
  -- Combine `hbonf_sum`, `hmain_lo`, `hpen_bound`
  have hcomb : (7 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) -
      (((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ) +
        (3 * B + 5) * (X : ℝ)) ≤
      unsignedLayerMass X e := by
    have halg : ((X : ℝ) * Real.log X - (X : ℝ) - 4 * Real.log X - 4) / (e.totient : ℝ) -
        (B + 1) * (X : ℝ) -
        (Real.log e * ((X : ℝ) / (e.totient : ℝ)) + B * (X : ℝ)) -
        ((5 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) + (B + 4) * (X : ℝ)) =
        (7 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) -
          (((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ) +
            (3 * B + 5) * (X : ℝ)) := by
      field_simp [het_pos.ne']; ring
    calc (7 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) -
            (((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ) +
              (3 * B + 5) * (X : ℝ))
        = (((X : ℝ) * Real.log X - (X : ℝ) - 4 * Real.log X - 4) / (e.totient : ℝ) -
            (B + 1) * (X : ℝ) -
            (Real.log e * ((X : ℝ) / (e.totient : ℝ)) + B * (X : ℝ))) -
          ((5 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) + (B + 4) * (X : ℝ)) :=
          halg.symm
      _ ≤ (weightedProg X e - Real.log e * ProgressionBridge.prefixSum X e (X - 2)) -
            (∑ p ∈ (Icc 2 X).filter Nat.Prime, weightedProg X (e * p ^ 2)) :=
          sub_le_sub hmain_lo hpen_bound
      _ ≤ unsignedLayerMass X e := hbonf_sum
  have h4log_le_X : 4 * Real.log X + 4 ≤ 2 * (X : ℝ) := by
    have h1 : 4 * Real.log X + 4 ≤ 2 * (Real.log X) ^ 2 := by nlinarith only [hl4]
    exact h1.trans (mul_le_mul_of_nonneg_left hL2_le_X (by norm_num))
  have herr_sub : ((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ) +
      (3 * B + 5) * (X : ℝ) ≤
      (1 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) := by
    have hdiv_le : ((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ) ≤
        (3 + Real.log e) * (X : ℝ) := by
      calc ((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ)
          ≤ (X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ) :=
            div_le_self (by positivity) het_ge1
        _ ≤ (X : ℝ) + 2 * (X : ℝ) + Real.log e * (X : ℝ) := by
            linarith only [h4log_le_X]
        _ = (3 + Real.log e) * (X : ℝ) := by ring
    have hcoeff : (3 * B + 8 + Real.log e) ≤ (1 / 12 : ℝ) * (Real.log X / (e.totient : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ het_pos]
      have he0 : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
      nlinarith only [hl_e, he0, het_ge1, hB, hloge_nn]
    calc ((X : ℝ) + 4 * Real.log X + 4 + Real.log e * (X : ℝ)) / (e.totient : ℝ) +
            (3 * B + 5) * (X : ℝ)
        ≤ (3 + Real.log e) * (X : ℝ) + (3 * B + 5) * (X : ℝ) := add_le_add_right hdiv_le _
      _ = (3 * B + 8 + Real.log e) * (X : ℝ) := by ring
      _ ≤ ((1 / 12 : ℝ) * (Real.log X / (e.totient : ℝ))) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff hXr_pos.le
      _ = (1 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) := by ring
  have hgoal_eq : (7 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) -
      (1 / 12 : ℝ) * ((X : ℝ) * Real.log X / (e.totient : ℝ)) =
      (1 / (2 * (e.totient : ℝ))) * ((X : ℝ) * Real.log X) := by ring
  linarith only [hcomb, herr_sub, hgoal_eq]

/-- Complete unconditional ZFC assembly of all three clauses (i), (ii), (iii) of
    Paper 7, Theorem 1.3 (`thm:mirsky-gzero`). -/
theorem theorem13_complete_unconditional {A : ℝ} (hA : 0 < A) :
    ((1 / 4 : ℝ) ≤ artinConst ∧ ∀ X : ℕ, 2 * artinConst ≤ mirskyConst X) ∧
    (∃ K₁ : ℝ, 0 < K₁ ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ y : ℝ, root X (1 / 3) ≤ y → y ≤ cap X A →
        |smallSum X ⌊y⌋₊ (DeletedPowers.gzero X) - X * singular X| ≤ K₁ * scale X A ∧
        DeletedEndpoints.deltaHigh X ⌊y⌋₊ (dual X ⌊y⌋₊) ≤ 8 * Real.log 2 * (Nat.sqrt X : ℝ) * Real.log X ∧
        |CompositeExcess.comp X - (X * singular X + CompositeExcess.high X ⌊y⌋₊)| ≤ K₁ * scale X A) ∧
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ᶠ X : ℕ in atTop, Even X →
      |mirskySum X - mirskyConst X * ((X : ℝ) * Real.log X - (X : ℝ))| ≤ K₂ * scale X A) ∧
    (∀ {X e : ℕ}, 1 ≤ X → 1 ≤ Real.log X → ¬ Nat.Coprime e X → |S2 X e (X - 2)| ≤ (Real.log X) ^ 2) ∧
    (∀ {e : ℕ}, 1 ≤ e → _root_.Odd e → ∀ᶠ X : ℕ in atTop, Even X → Nat.Coprime e X →
      (1 / (2 * (e.totient : ℝ))) * ((X : ℝ) * Real.log X) ≤ unsignedLayerMass X e ∧
      unsignedLayerMass X e ≤ (2 / (e.totient : ℝ)) * ((X : ℝ) * Real.log X)) ∧
    (∃ K₃ : ℝ, 0 < K₃ ∧ ∀ᶠ X : ℕ in atTop, Even X →
      let U := vaughanCut X A
      |T_small X U U| ≤ 2 * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log X) ^ 2 ∧
      |T_I X U U| ≤ K₃ * scale X A ∧
      |S2 X 1 (X - 2) - T_II X U U| ≤ K₃ * scale X A) :=
  ⟨⟨artinConst_lower, mirskyConst_ge_two_artin⟩,
   Paper7PartICop.theorem13i_unconditional hA,
   mirsky_asymptotic hA,
   fun hx hl hc => (noncoprime_stat_bound hx hl hc).1,
   fun he ho => coprime_odd_unsigned_theta he ho,
   Paper7VaughanMu.theorem13iii_unconditional hA⟩

end

#print axioms totient_sq_eq
#print axioms prod_primes_dvd_of_subset
#print axioms sqrt_le_two_totient
#print axioms artinTerm_norm_le
#print axioms inv_b_sqrt_tail_sharp
#print axioms inv_b_sqrt_tail
#print axioms artinTerm_finset_sum_le
#print axioms artinTerm_summable
#print axioms mirskyTerm_summable
#print axioms mirskyTerm_tail
#print axioms artinTerm_mul
#print axioms mirskyTerm_mul
#print axioms artinTerm_prime_pow_tsum
#print axioms mirskyTerm_prime_pow_tsum
#print axioms artinConst_eq_tsum
#print axioms artinConst_tendsto
#print axioms artinLocal_bounds
#print axioms prod_le_of_subset_le_one
#print axioms artinConst_lower
#print axioms mirskyConst_ge_two_artin
#print axioms mirskyConst_eq_tsum
#print axioms logMainTerm_asymptotic
#print axioms moebius_sq_eq_ite_squarefree
#print axioms mirskySum_fubini
#print axioms weightedProg_div_bound
#print axioms mirsky_asymptotic
#print axioms noncoprime_stat_bound
#print axioms odd_primes_inv_p_p_sub_one_le
#print axioms totient_mul_prime_sq_ge
#print axioms bonferroni_moebius_sq
#print axioms coprime_odd_unsigned_theta
#print axioms theorem13_complete_unconditional
end GoldbachZfcReduction.Paper7MirskyLaw