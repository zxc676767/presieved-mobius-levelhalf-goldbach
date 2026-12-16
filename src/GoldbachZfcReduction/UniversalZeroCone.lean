/-
Module 6: Complete Placeholder-Free Proofs of the Universal All-k (k >= 3) Skew Zero-Cone Theorem
and Squarefree Euler-Totient Correlation Identities.
Corresponds to Paper 7 Theorem 1.4(iv) and exp165 (297,724 zero-cone integers verified).
-/
import Mathlib.NumberTheory.VonMangoldt
import GoldbachZfcReduction.DivisorTotient
import GoldbachZfcReduction.CompositeKernel

namespace GoldbachZfcReduction

open scoped BigOperators
open ArithmeticFunction

/-- Every non-trivial divisor `d != 1` of `m'` exceeds `U` whenever `U < m'.minFac`. -/
theorem minFac_gt_imp_divisor_gt {U m' : Nat} (hm'0 : 0 < m') (hU : U < m'.minFac) :
    ∀ d ∈ m'.divisors, d ≠ 1 → U < d := by
  intro d hd hd1
  have hdvd : d ∣ m' := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm'0
  have hp : Nat.Prime d.minFac := Nat.minFac_prime hd1
  have hmin_dvd_m' : d.minFac ∣ m' := dvd_trans (Nat.minFac_dvd d) hdvd
  have hle1 : m'.minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp.two_le hmin_dvd_m'
  have hle2 : d.minFac ≤ d := Nat.minFac_le hd_pos
  omega

/-- Classical Mobius inversion sum over divisors of `n`. -/
theorem sum_moebius_divisors (n : Nat) :
    ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]

/-- Multiplicativity of `moebius` at a prime `q > m'` for any divisor `d ∣ m'`. -/
theorem moebius_mul_prime_of_dvd_lt {m' d q : Nat}
    (hm'0 : 0 < m') (hd : d ∣ m') (hq : Nat.Prime q) (hlt : m' < q) :
    moebius (d * q) = - moebius d := by
  have hd_le : d ≤ m' := Nat.le_of_dvd hm'0 hd
  have hnot : ¬ (q ∣ d) := by
    intro hqd
    have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm'0) hqd
    omega
  have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hnot).symm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hq]
  ring

/-- Characterization of proper divisors `> Y` of `m' * q` when `m' <= V < Y < q` (`q` prime). -/
theorem properDivisors_mul_prime_filter_gt {V Y m' q : Nat}
    (hm'0 : 0 < m') (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    (m' * q).properDivisors.filter (fun d => Y < d) =
      m'.properDivisors.image (fun d' => d' * q) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_properDivisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hdvd, hlt⟩, hYd⟩
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdm' : d ∣ m' := hcop.dvd_of_dvd_mul_right hdvd
      have hle : d ≤ m' := Nat.le_of_dvd hm'0 hdm'
      omega
    refine ⟨d / q, ⟨?_, ?_⟩, Nat.div_mul_cancel hqd⟩
    · have hmul : (d / q) * q ∣ m' * q := by rwa [Nat.div_mul_cancel hqd]
      exact Nat.dvd_of_mul_dvd_mul_right hq.pos hmul
    · have hmul : (d / q) * q < m' * q := by rwa [Nat.div_mul_cancel hqd]
      exact (Nat.mul_lt_mul_right hq.pos).mp hmul
  · rintro ⟨d', ⟨hd'dvd, hd'lt⟩, rfl⟩
    have hd'pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'dvd hm'0
    refine ⟨⟨Nat.mul_dvd_mul_right hd'dvd q, Nat.mul_lt_mul_of_pos_right hd'lt hq.pos⟩, ?_⟩
    have hqle : q ≤ d' * q := Nat.le_mul_of_pos_left q hd'pos
    omega

/-- Characterization of divisors `> V` of `k * q` when `0 < k <= V < Y < q` (`q` prime). -/
theorem divisors_mul_prime_filter_gt {V Y k q : Nat}
    (hk0 : 0 < k) (hkV : k ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    (k * q).divisors.filter (fun v => V < v) = k.divisors.image (fun dv => dv * q) := by
  ext v
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hvdvd, _⟩, hVv⟩
    have hqv : q ∣ v := by
      by_contra hnot
      have hcop : Nat.Coprime v q := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hvk : v ∣ k := hcop.dvd_of_dvd_mul_right hvdvd
      have hle : v ≤ k := Nat.le_of_dvd hk0 hvk
      omega
    refine ⟨v / q, ⟨?_, hk0.ne'⟩, Nat.div_mul_cancel hqv⟩
    have hmul : (v / q) * q ∣ k * q := by rwa [Nat.div_mul_cancel hqv]
    exact Nat.dvd_of_mul_dvd_mul_right hq.pos hmul
  · rintro ⟨dv, ⟨hdvdvd, _⟩, rfl⟩
    have hdvpos : 0 < dv := Nat.pos_of_dvd_of_pos hdvdvd hk0
    refine ⟨⟨Nat.mul_dvd_mul_right hdvdvd q, (Nat.mul_pos hk0 hq.pos).ne'⟩, ?_⟩
    have hqle : q ≤ dv * q := Nat.le_mul_of_pos_left q hdvpos
    omega

/-- Super-`Y` proper divisor sum identity on the universal zero cone:
    `superYProperSum Y (m' * q) = -(moebius m' : Real) * log(m' * q)`. -/
theorem superYProperSum_universal_zero_cone {V Y m' q : Nat}
    (hm'1 : 1 < m') (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q)
    (hvon : ∑ d ∈ m'.divisors, (moebius d : Real) * Real.log (d : Real) = 0) :
    superYProperSum Y (m' * q) =
      -(moebius m' : Real) * Real.log ((m' * q : Nat) : Real) := by
  have hm'0 : 0 < m' := by omega
  have hm'q : m' < q := by omega
  unfold superYProperSum
  rw [properDivisors_mul_prime_filter_gt hm'0 hV hVY hq hYq]
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h)]
  have hcongr : ∑ d' ∈ m'.properDivisors,
      (moebius (d' * q) : Real) * Real.log ((d' * q : Nat) : Real) =
      ∑ d' ∈ m'.properDivisors,
        (-(moebius d' : Real)) * (Real.log (d' : Real) + Real.log (q : Real)) := by
    apply Finset.sum_congr rfl
    intro d' hd'
    have hd'dvd : d' ∣ m' := (Nat.mem_properDivisors.mp hd').1
    have hd'0 : (d' : Real) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd'dvd hm'0).ne'
    have hq0 : (q : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    rw [moebius_mul_prime_of_dvd_lt hm'0 hd'dvd hq hm'q, Nat.cast_mul, Real.log_mul hd'0 hq0]
    push_cast
    ring
  rw [hcongr]
  have hdiv_ins : insert m' m'.properDivisors = m'.divisors :=
    Nat.insert_self_properDivisors hm'0.ne'
  have hnot_mem : m' ∉ m'.properDivisors := fun h => (lt_irrefl m') (Nat.mem_properDivisors.mp h).2
  have hmu_zero : ∑ d ∈ m'.divisors, (moebius d : Real) = 0 := by
    have hz := sum_moebius_divisors m'
    have hne1 : m' ≠ 1 := by omega
    rw [if_neg hne1] at hz
    exact_mod_cast hz
  have hfull : ∑ d' ∈ m'.divisors,
      (-(moebius d' : Real)) * (Real.log (d' : Real) + Real.log (q : Real)) = 0 := by
    have hexp : ∑ d' ∈ m'.divisors,
        (-(moebius d' : Real)) * (Real.log (d' : Real) + Real.log (q : Real)) =
        -(∑ d' ∈ m'.divisors, (moebius d' : Real) * Real.log (d' : Real)) -
        Real.log (q : Real) * (∑ d' ∈ m'.divisors, (moebius d' : Real)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d' _; ring
    rw [hexp, hvon, hmu_zero]; ring
  rw [← hdiv_ins, Finset.sum_insert hnot_mem] at hfull
  have hm'R0 : (m' : Real) ≠ 0 := Nat.cast_ne_zero.mpr hm'0.ne'
  have hqR0 : (q : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [Nat.cast_mul, Real.log_mul hm'R0 hqR0]
  linarith

/-- Asymmetric Vaughan Type-II coefficient identity on the universal zero cone:
    `muIIUV U V (m' * q) = - moebius m'`. -/
theorem muIIUV_universal_zero_cone {U V Y m' q : Nat}
    (_hU : 1 ≤ U) (hm'1 : 1 < m')
    (hmin : ∀ d ∈ m'.divisors, d ≠ 1 → U < d)
    (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    muIIUV U V (m' * q) = - moebius m' := by
  have hm'0 : 0 < m' := by omega
  have hm'q : m' < q := by omega
  unfold muIIUV
  -- Drop divisors u divisible by q, since (m' * q) / u <= m' <= V forces empty inner filter
  have hrestrict :
      ∑ u ∈ (m' * q).divisors.filter (fun u => U < u),
        ∑ v ∈ ((m' * q) / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v) =
      ∑ u ∈ m'.divisors.filter (fun u => U < u),
        ∑ v ∈ ((m' * q) / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v) := by
    symm
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_filter, Nat.mem_divisors] at hu ⊢
      exact ⟨⟨dvd_mul_of_dvd_left hu.1.1 q, (Nat.mul_pos hm'0 hq.pos).ne'⟩, hu.2⟩
    · intro u hu hnot
      simp only [Finset.mem_filter, Nat.mem_divisors] at hu hnot
      have hqu : q ∣ u := by
        by_contra hnq
        have hcop : Nat.Coprime u q := (hq.coprime_iff_not_dvd.mpr hnq).symm
        exact hnot ⟨⟨hcop.dvd_of_dvd_mul_right hu.1.1, hm'0.ne'⟩, hu.2⟩
      obtain ⟨c, hc⟩ := hu.1.1
      obtain ⟨du, rfl⟩ := hqu
      have hupos : 0 < q * du := Nat.pos_of_dvd_of_pos ⟨c, hc⟩ (Nat.mul_pos hm'0 hq.pos)
      have hquot_eq : (m' * q) / (q * du) = c := by
        rw [hc]; exact Nat.mul_div_cancel_left c hupos
      have hc_dvd_m' : c ∣ m' := by
        refine ⟨du, ?_⟩
        have h1 : m' * q = (c * du) * q := by linarith
        exact Nat.eq_of_mul_eq_mul_right hq.pos h1
      have hc_le_V : c ≤ V := le_trans (Nat.le_of_dvd hm'0 hc_dvd_m') hV
      rw [hquot_eq]
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_filter, Nat.mem_divisors] at hv
      have hv_le_c : v ≤ c := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hc_dvd_m' hm'0) hv.1.1
      omega
  rw [hrestrict]
  -- Evaluate inner sum for each u in m'.divisors with U < u:
  have hinner : ∀ u ∈ m'.divisors.filter (fun u => U < u),
      (∑ v ∈ ((m' * q) / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v)) =
      if u = m' then - moebius m' else 0 := by
    intro u hu
    simp only [Finset.mem_filter, Nat.mem_divisors] at hu
    obtain ⟨k, hk⟩ := hu.1.1
    have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hm'0
    have hk_pos : 0 < k := by
      by_contra hk0; push_neg at hk0; interval_cases k; simp at hk; omega
    have hk_dvd : k ∣ m' := ⟨u, by linarith⟩
    have hk_le_V : k ≤ V := le_trans (Nat.le_of_dvd hm'0 hk_dvd) hV
    have hquot : (m' * q) / u = k * q := by
      have hmq : m' * q = u * (k * q) := by rw [hk, Nat.mul_assoc]
      rw [hmq, Nat.mul_div_cancel_left _ hu_pos]
    rw [hquot, divisors_mul_prime_filter_gt hk_pos hk_le_V hVY hq hYq]
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h)]
    have hv_congr : ∑ dv ∈ k.divisors, (moebius u) * (moebius (dv * q)) =
        -(moebius u) * (∑ dv ∈ k.divisors, moebius dv) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro dv hdv
      have hdv_m' : dv ∣ m' := dvd_trans (Nat.mem_divisors.mp hdv).1 hk_dvd
      rw [moebius_mul_prime_of_dvd_lt hm'0 hdv_m' hq hm'q]
      ring
    rw [hv_congr, sum_moebius_divisors k]
    by_cases hkeq : k = 1
    · subst hkeq; simp at hk; subst hk; simp
    · have hune : u ≠ m' := by
        intro hueq; subst hueq
        have : u * 1 = u * k := by linarith
        exact hkeq (Nat.eq_of_mul_eq_mul_left hu_pos this).symm
      rw [if_neg hkeq, if_neg hune]; ring
  rw [Finset.sum_congr rfl hinner]
  have hm'_mem : m' ∈ m'.divisors.filter (fun u => U < u) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_refl m', hm'0.ne'⟩, hmin m' (Nat.mem_divisors.mpr ⟨dvd_refl m', hm'0.ne'⟩) (by omega)⟩
  rw [Finset.sum_ite_eq' (m'.divisors.filter (fun u => U < u)) m' (fun _ => -moebius m'),
      if_pos hm'_mem]

/-- Theorem (Universal All-k Skew Zero-Cone Pointwise Vanishing, `Paper 7` Theorem 1.4(iv)):
    For every composite non-prime-power `m' > 1` with `minFac(m') > U`, `m' <= V < Y`,
    and prime `q > Y`, `K_UV U V Y (m' * q) = 0` identically. -/
theorem K_UV_universal_zero_cone_eq_zero {U V Y m' q : Nat}
    (hU : 1 ≤ U) (hm'1 : 1 < m') (hminFac : U < m'.minFac)
    (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q)
    (hvon : ∑ d ∈ m'.divisors, (moebius d : Real) * Real.log (d : Real) = 0) :
    K_UV U V Y (m' * q) = 0 := by
  have hm'0 : 0 < m' := by omega
  have hmin := minFac_gt_imp_divisor_gt hm'0 hminFac
  unfold K_UV
  rw [muIIUV_universal_zero_cone hU hm'1 hmin hV hVY hq hYq,
      superYProperSum_universal_zero_cone hm'1 hV hVY hq hYq hvon]
  push_cast
  ring

/-- De-axiomatized von Mangoldt divisor identity from Mathlib:
    for every non-prime-power `m'`, `∑_{d ∣ m'} μ(d) log d = 0` unconditionally in ZFC. -/
theorem sum_moebius_mul_log_eq_zero_of_not_isPrimePow {m' : Nat}
    (hnot : ¬ IsPrimePow m') :
    ∑ d ∈ m'.divisors, (moebius d : Real) * Real.log (d : Real) = 0 := by
  have h1 : (∑ d ∈ m'.divisors, (moebius d : Real) * Real.log (d : Real)) =
      ∑ d ∈ m'.divisors, (ArithmeticFunction.moebius d : Real) * ArithmeticFunction.log d := rfl
  rw [h1, ArithmeticFunction.sum_moebius_mul_log_eq,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot, neg_zero]

/-- Every squarefree integer `m' > 1` that is not prime satisfies `¬ IsPrimePow m'`. -/
theorem not_isPrimePow_of_squarefree_not_prime {m' : Nat}
    (hsqf : Squarefree m') (hnotp : ¬ Nat.Prime m') :
    ¬ IsPrimePow m' := by
  intro hpp
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff m').mp hpp
  rcases k with _ | _ | k'
  · omega
  · rw [pow_one] at hpk
    subst hpk
    exact hnotp hp
  · have hdvd : p * p ∣ m' := by
      rw [← hpk]
      exact ⟨p ^ k', by ring⟩
    exact hp.not_unit (hsqf p hdvd)

/-- De-axiomatized Universal All-k Skew Zero-Cone Theorem (`Paper 7` Theorem 1.4(iv)):
    requires ZERO external `hvon` hypothesis; deduced directly from `¬ IsPrimePow m'`. -/
theorem K_UV_universal_zero_cone_of_not_isPrimePow {U V Y m' q : Nat}
    (hU : 1 ≤ U) (hm'1 : 1 < m') (hnot : ¬ IsPrimePow m') (hminFac : U < m'.minFac)
    (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    K_UV U V Y (m' * q) = 0 :=
  K_UV_universal_zero_cone_eq_zero hU hm'1 hminFac hV hVY hq hYq
    (sum_moebius_mul_log_eq_zero_of_not_isPrimePow hnot)

/-- De-axiomatized Squarefree-Composite Universal Skew Zero-Cone Theorem:
    for every squarefree composite `m' > 1` with `U < m'.minFac`, `m' <= V < Y < q` (`q` prime),
    `K_UV U V Y (m' * q) = 0` unconditionally in ZFC with zero auxiliary hypotheses. -/
theorem K_UV_universal_zero_cone_squarefree_composite {U V Y m' q : Nat}
    (hU : 1 ≤ U) (hm'1 : 1 < m') (hsqf : Squarefree m') (hnotp : ¬ Nat.Prime m')
    (hminFac : U < m'.minFac) (hV : m' ≤ V) (hVY : V < Y) (hq : Nat.Prime q) (hYq : Y < q) :
    K_UV U V Y (m' * q) = 0 :=
  K_UV_universal_zero_cone_of_not_isPrimePow hU hm'1
    (not_isPrimePow_of_squarefree_not_prime hsqf hnotp) hminFac hV hVY hq hYq

/-- Pointwise Radical Collapse Identity (`Paper 7` Theorem 1.2(i), Eq. (1.9)):
    for any integer `R > 1` (e.g. `R = rad(s)`) and any `d1 > 0` coprime to `R`,
    `- ∑_{r ∣ R} μ(r * d1) log(r * d1) = μ(d1) * Λ(R)`. -/
theorem radical_collapse_identity {R d1 : Nat}
    (hR1 : 1 < R) (hd1 : 0 < d1) (hcop : Nat.Coprime d1 R) :
    - (∑ r ∈ R.divisors, (moebius (r * d1) : Real) * Real.log ((r * d1 : Nat) : Real)) =
      (moebius d1 : Real) * ArithmeticFunction.vonMangoldt R := by
  have hR0 : 0 < R := by omega
  have hd1R : (d1 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
  have hcongr : ∑ r ∈ R.divisors, (moebius (r * d1) : Real) * Real.log ((r * d1 : Nat) : Real) =
      ∑ r ∈ R.divisors,
        ((moebius d1 : Real) * ((moebius r : Real) * Real.log (r : Real)) +
         ((moebius d1 : Real) * Real.log (d1 : Real)) * (moebius r : Real)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrdvd : r ∣ R := (Nat.mem_divisors.mp hr).1
    have hr0 : (r : Real) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hrdvd hR0).ne'
    have hcop_r : Nat.Coprime r d1 := (hcop.coprime_dvd_right hrdvd).symm
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_r,
        Nat.cast_mul, Real.log_mul hr0 hd1R]
    push_cast
    ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmu0 : ∑ r ∈ R.divisors, (moebius r : Real) = 0 := by
    have hz := sum_moebius_divisors R
    have hne1 : R ≠ 1 := by omega
    rw [if_neg hne1] at hz
    exact_mod_cast hz
  have hvonR : ∑ r ∈ R.divisors, (moebius r : Real) * Real.log (r : Real) =
      - ArithmeticFunction.vonMangoldt R := by
    exact ArithmeticFunction.sum_moebius_mul_log_eq
  rw [hmu0, hvonR]
  ring

/-- Squarefree Euler-totient correlation identity on coprime pairs (`Paper 7` Eq. (3.6)). -/
theorem totientRatio_eq_of_coprime {a b : Nat}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    totientRatioLHS a b = totientRatioRHS a b := by
  unfold totientRatioLHS totientRatioRHS
  rw [Nat.totient_mul hcop, hcop.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton]
  have hpos : (0 : Rat) < ((Nat.totient a * Nat.totient b : Nat) : Rat) := by
    exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr ha) (Nat.totient_pos.mpr hb)
  rw [div_self (ne_of_gt hpos), ArithmeticFunction.moebius_apply_one]
  norm_num

/-- Squarefree Euler-totient correlation identity at shared prime factor `(p, p)`:
    `totient(p)^2 / totient(p^2) = 1 - 1 / p`. -/
theorem totientRatio_prime_self {p : Nat} (hp : Nat.Prime p) :
    totientRatioLHS p p = totientRatioRHS p p := by
  unfold totientRatioLHS totientRatioRHS
  have hsq : p * p = p ^ 2 := (sq p).symm
  rw [Nat.gcd_self, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  rw [hsq, Nat.totient_prime_pow hp (by decide : 0 < 2), Nat.totient_prime hp]
  simp only [Nat.add_sub_cancel, pow_one, ArithmeticFunction.moebius_apply_one,
             ArithmeticFunction.moebius_apply_prime hp]
  have hpR : (p : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : ((p - 1 : Nat) : Rat) ≠ 0 := by
    have : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact Nat.cast_ne_zero.mpr this.ne'
  have hcast : ((p - 1 : Nat) : Rat) = (p : Rat) - 1 := Nat.cast_sub hp.pos
  push_cast
  rw [pow_one, mul_comm (p : Rat) ((p - 1 : Nat) : Rat),
      mul_div_mul_left ((p - 1 : Nat) : Rat) (p : Rat) hpm1, hcast]
  field_simp [hpR]
  ring

end GoldbachZfcReduction
