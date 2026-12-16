import RootReciprocal
import ChebyshevBudget

set_option autoImplicit false
namespace GoldbachZfcReduction.P4SquarefulPart
noncomputable section
open Finset Real RootReciprocal ChebyshevBudget
open scoped Classical

def heavyPrimes (q : ℕ) : Finset ℕ :=
  q.primeFactors.filter fun p => 2 ≤ q.factorization p

def ea (e : ℕ) : ℕ := if e % 2 = 0 then e / 2 else (e - 3) / 2

def eb (e : ℕ) : ℕ := if e % 2 = 0 then 0 else 1

def sqPart (q : ℕ) : ℕ := ∏ p ∈ heavyPrimes q, p ^ (q.factorization p)

def sqA (q : ℕ) : ℕ := ∏ p ∈ heavyPrimes q, p ^ (ea (q.factorization p))

def sqB (q : ℕ) : ℕ := ∏ p ∈ heavyPrimes q, p ^ (eb (q.factorization p))

theorem exp_decomp {e : ℕ} (he : 2 ≤ e) : 2 * ea e + 3 * eb e = e := by
  unfold ea eb
  split_ifs <;> omega

theorem sqPart_ab (q : ℕ) : (sqA q) ^ 2 * (sqB q) ^ 3 = sqPart q := by
  unfold sqA sqB sqPart
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ 2, mul_comm _ 3,
    exp_decomp (mem_filter.mp hp).2]

theorem sqAB_pos (q : ℕ) : 0 < sqA q ∧ 0 < sqB q ∧ 0 < sqPart q := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sqA
    exact prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  · unfold sqB
    exact prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  · unfold sqPart
    exact prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem sqPart_dvd (q : ℕ) : sqPart q ∣ q := by
  have haux : ∀ S : Finset ℕ, S ⊆ heavyPrimes q →
      (∏ p ∈ S, p ^ (q.factorization p)) ∣ q := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact one_dvd q
    | @insert p s hps ih =>
      intro hsub
      have hp_mem : p ∈ heavyPrimes q := hsub (mem_insert_self p s)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp_mem).1
      have hs_sub : s ⊆ heavyPrimes q := fun r hr => hsub (mem_insert_of_mem hr)
      have hp_dvd : p ^ (q.factorization p) ∣ q := Nat.ordProj_dvd q p
      have hcop : Nat.Coprime (p ^ (q.factorization p)) (∏ r ∈ s, r ^ (q.factorization r)) := by
        rw [Nat.coprime_prod_right_iff]
        intro r hr
        have hr_pr : r.Prime :=
          Nat.prime_of_mem_primeFactors (mem_filter.mp (hs_sub hr)).1
        have hne : p ≠ r := fun heq => hps (heq ▸ hr)
        exact ((Nat.coprime_primes hp hr_pr).mpr hne).pow _ _
      rw [prod_insert hps]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hs_sub)
  exact haux (heavyPrimes q) (Subset.refl _)

theorem sqAB_le {q : ℕ} (hq : 0 < q) :
    1 ≤ sqA q ∧ sqA q ≤ q ∧ 1 ≤ sqB q ∧ sqB q ≤ q := by
  obtain ⟨ha0, hb0, _⟩ := sqAB_pos q
  have hdvd : (sqA q) ^ 2 * (sqB q) ^ 3 ∣ q := by
    rw [sqPart_ab]; exact sqPart_dvd q
  have ha_dvd : sqA q ∣ q := by
    refine dvd_trans ?_ hdvd
    exact ⟨sqA q * (sqB q) ^ 3, by ring⟩
  have hb_dvd : sqB q ∣ q := by
    refine dvd_trans ?_ hdvd
    exact ⟨(sqA q) ^ 2 * (sqB q) ^ 2, by ring⟩
  exact ⟨ha0, Nat.le_of_dvd hq ha_dvd, hb0, Nat.le_of_dvd hq hb_dvd⟩

theorem inv_b_sqrt_sum (M : ℕ) :
    (∑ b ∈ Icc 1 M, 1 / ((b : ℝ) * √(b : ℝ))) ≤ 3 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hsharp : ∀ n : ℕ, 1 ≤ n →
      (∑ b ∈ Icc 1 n, 1 / ((b : ℝ) * √(b : ℝ))) + 2 / √(n : ℝ) ≤ 3 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      let x := √(k : ℝ)
      let y := √((k + 1 : ℕ) : ℝ)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hx_pos : 0 < x := Real.sqrt_pos.mpr hk_pos
      have hy_pos : 0 < y := Real.sqrt_pos.mpr hk1_pos
      have hxy_le : x ≤ y := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hx2 : x ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      have hy2 : y ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
      have hdiff : (y - x) * (y + x) = 1 := by
        calc (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
          _ = ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by rw [hy2, hx2]
          _ = 1 := by push_cast; ring
      have hstep : 1 / (((k + 1 : ℕ) : ℝ) * y) ≤ 2 / x - 2 / y := by
        rw [← hy2]
        have hden1 : 0 < y ^ 2 * y := by positivity
        have hden2 : 0 < x * y := by positivity
        have hsub : 2 / x - 2 / y = (2 * (y - x)) / (x * y) := by
          field_simp [hx_pos.ne', hy_pos.ne']; ring
        rw [hsub, div_le_div_iff₀ hden1 hden2]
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
        have hyx_pos : 0 < y + x := by positivity
        exact le_of_mul_le_mul_right (by linarith only [hmul, hub]) hyx_pos
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      change (∑ b ∈ Icc 1 k, 1 / ((b : ℝ) * √(b : ℝ))) +
        1 / (((k + 1 : ℕ) : ℝ) * y) + 2 / y ≤ 3
      change (∑ b ∈ Icc 1 k, 1 / ((b : ℝ) * √(b : ℝ))) + 2 / x ≤ 3 at ih
      linarith only [ih, hstep]
  exact (le_add_of_nonneg_right (by positivity)).trans (hsharp M hM1)

theorem inner_a_tail {M b : ℕ} {Z : ℝ} (hb : 1 ≤ b) (hZ : 1 ≤ Z) :
    (∑ a ∈ (Icc 1 M).filter (fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)),
      1 / (((a ^ 2 * b ^ 3 : ℕ) : ℝ))) ≤
      2 / (√Z * ((b : ℝ) * √(b : ℝ))) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hsb_pos : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb_pos
  have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ
  have hsZ_pos : 0 < √Z := Real.sqrt_pos.mpr hZ_pos
  have hb3_eq : ((b : ℝ) * √(b : ℝ)) ^ 2 = (b : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hb_pos.le]; ring
  have hsb3 : √((b : ℝ) ^ 3) = (b : ℝ) * √(b : ℝ) := by
    rw [← hb3_eq, Real.sqrt_sq (by positivity)]
  have hpull : (∑ a ∈ (Icc 1 M).filter (fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)),
      1 / (((a ^ 2 * b ^ 3 : ℕ) : ℝ))) =
      (1 / (b : ℝ) ^ 3) * ∑ a ∈ (Icc 1 M).filter (fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)),
        1 / (a : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    push_cast
    ring
  rw [hpull]
  rcases le_or_lt ((b : ℝ) ^ 3) Z with hbZ | hZb
  · let R := √(Z / (b : ℝ) ^ 3)
    let H := ⌊R⌋₊
    have hR1 : 1 ≤ R := by
      unfold R
      rw [Real.le_sqrt zero_le_one (by positivity)]
      rw [one_pow, le_div_iff₀ (by positivity), one_mul]
      exact hbZ
    have hH1 : 1 ≤ H := Nat.le_floor (by simpa using hR1)
    have hH_pos : 0 < H := hH1
    have hR_le : R ≤ 2 * (H : ℝ) := by
      have hlt : R < (H : ℝ) + 1 := Nat.lt_floor_add_one R
      have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
      linarith
    have hsub : (Icc 1 M).filter (fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)) ⊆ Ioc H M := by
      intro a ha
      obtain ⟨haM, hgt⟩ := mem_filter.mp ha
      refine mem_Ioc.mpr ⟨?_, (mem_Icc.mp haM).2⟩
      by_contra hle
      have haH : (a : ℝ) ≤ R :=
        (show (a : ℝ) ≤ H by exact_mod_cast not_lt.mp hle).trans (Nat.floor_le (by positivity))
      have ha2 : (a : ℝ) ^ 2 ≤ Z / (b : ℝ) ^ 3 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg a) haH 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hleZ : ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ Z := by
        push_cast
        exact (le_div_iff₀ (by positivity)).mp ha2
      linarith
    have hsum_a : (∑ a ∈ (Icc 1 M).filter (fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)),
        1 / (a : ℝ) ^ 2) ≤ 2 / R := by
      apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      apply (RootReciprocal.tail hH_pos M).trans
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hH_rpos : (0 : ℝ) < H := by exact_mod_cast hH_pos
      rw [div_le_div_iff₀ hH_rpos hR_pos]
      linarith
    refine (mul_le_mul_of_nonneg_left hsum_a (by positivity)).trans_eq ?_
    have hR_eq : R = √Z / ((b : ℝ) * √(b : ℝ)) := by
      unfold R
      rw [Real.sqrt_div hZ_pos.le, hsb3]
    rw [hR_eq, ← hb3_eq]
    field_simp [hsZ_pos.ne', hb_pos.ne', hsb_pos.ne']
    ring
  · have hsum_a : (∑ a ∈ (Icc 1 M).filter (fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)),
        1 / (a : ℝ) ^ 2) ≤ 2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (RootReciprocal.total M)
    apply (mul_le_mul_of_nonneg_left hsum_a (by positivity)).trans
    have hs_le : √Z ≤ (b : ℝ) * √(b : ℝ) := by
      rw [← hsb3]
      exact Real.sqrt_le_sqrt hZb.le
    have hden_le : √Z * ((b : ℝ) * √(b : ℝ)) ≤ (b : ℝ) ^ 3 := by
      rw [← hb3_eq, sq]
      exact mul_le_mul_of_nonneg_right hs_le (by positivity)
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le

theorem squareful_tail_count (M : ℕ) {Z : ℝ} (hZ : 1 ≤ Z) :
    (((Icc 1 M).filter (fun q => Z < (sqPart q : ℝ))).card : ℝ) * √Z ≤ 6 * (M : ℝ) := by
  have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ
  have hsZ_pos : 0 < √Z := Real.sqrt_pos.mpr hZ_pos
  let S := (Icc 1 M).filter fun q => Z < (sqPart q : ℝ)
  let Aset (b : ℕ) := (Icc 1 M).filter fun a => Z < ((a ^ 2 * b ^ 3 : ℕ) : ℝ)
  have hpt : ∀ q ∈ Icc 1 M,
      (if Z < (sqPart q : ℝ) then (1 : ℝ) else 0) ≤
        ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b, if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0 := by
    intro q hq
    have hnn : 0 ≤ ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b, if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hgt : Z < (sqPart q : ℝ)
    · rw [if_pos hgt]
      obtain ⟨hq1, hqM⟩ := mem_Icc.mp hq
      obtain ⟨ha1, haq, hb1, hbq⟩ := sqAB_le hq1
      have hb_mem : sqB q ∈ Icc 1 M := mem_Icc.mpr ⟨hb1, hbq.trans hqM⟩
      have ha_mem : sqA q ∈ Aset (sqB q) := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, haq.trans hqM⟩, ?_⟩
        rwa [sqPart_ab]
      have hdvd : (sqA q) ^ 2 * (sqB q) ^ 3 ∣ q := by
        rw [sqPart_ab]; exact sqPart_dvd q
      have h1 : (1 : ℝ) ≤ ∑ a ∈ Aset (sqB q), if a ^ 2 * (sqB q) ^ 3 ∣ q then (1 : ℝ) else 0 := by
        have hle := single_le_sum
          (f := fun a => if a ^ 2 * (sqB q) ^ 3 ∣ q then (1 : ℝ) else 0)
          (fun _ _ => by dsimp; split_ifs <;> norm_num) ha_mem
        simpa only [if_pos hdvd] using hle
      have h2 : (∑ a ∈ Aset (sqB q), if a ^ 2 * (sqB q) ^ 3 ∣ q then (1 : ℝ) else 0) ≤
          ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b, if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0 :=
        single_le_sum
          (f := fun b => ∑ a ∈ Aset b, if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0)
          (fun _ _ => by dsimp; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num) hb_mem
      exact h1.trans h2
    · rw [if_neg hgt]; exact hnn
  have hcard : (S.card : ℝ) = ∑ q ∈ Icc 1 M, if Z < (sqPart q : ℝ) then (1 : ℝ) else 0 := by
    simp [S, ← sum_filter]
  have hmult : ∀ b ∈ Icc 1 M, ∀ a ∈ Aset b,
      (∑ q ∈ Icc 1 M, if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0) ≤
        (M : ℝ) * (1 / (((a ^ 2 * b ^ 3 : ℕ) : ℝ))) := by
    intro b hb a ha
    have hd_pos : 0 < a ^ 2 * b ^ 3 :=
      Nat.mul_pos (pow_pos (mem_Icc.mp (mem_filter.mp ha).1).1 2) (pow_pos (mem_Icc.mp hb).1 3)
    have hmc : (∑ q ∈ Icc 1 M, if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0) =
        ((M / (a ^ 2 * b ^ 3) : ℕ) : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        ChebyshevBudget.multiple_count M _ hd_pos]
    rw [hmc, mul_one_div, le_div_iff₀ (by exact_mod_cast hd_pos)]
    exact_mod_cast Nat.div_mul_le_self M (a ^ 2 * b ^ 3)
  have hbound : (S.card : ℝ) ≤ (M : ℝ) * (6 / √Z) := by
    rw [hcard]
    calc (∑ q ∈ Icc 1 M, if Z < (sqPart q : ℝ) then (1 : ℝ) else 0)
        ≤ ∑ q ∈ Icc 1 M, ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b,
            if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0 := sum_le_sum hpt
      _ = ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b, ∑ q ∈ Icc 1 M,
            if a ^ 2 * b ^ 3 ∣ q then (1 : ℝ) else 0 := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b, (M : ℝ) * (1 / (((a ^ 2 * b ^ 3 : ℕ) : ℝ))) :=
          sum_le_sum fun b hb => sum_le_sum fun a ha => hmult b hb a ha
      _ = (M : ℝ) * ∑ b ∈ Icc 1 M, ∑ a ∈ Aset b, 1 / (((a ^ 2 * b ^ 3 : ℕ) : ℝ)) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * ∑ b ∈ Icc 1 M, (2 / √Z) * (1 / ((b : ℝ) * √(b : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => ?_) (Nat.cast_nonneg M)
          refine (inner_a_tail (mem_Icc.mp hb).1 hZ).trans_eq ?_
          ring
      _ = (M : ℝ) * ((2 / √Z) * ∑ b ∈ Icc 1 M, 1 / ((b : ℝ) * √(b : ℝ))) := by
          rw [← mul_sum]
      _ ≤ (M : ℝ) * ((2 / √Z) * 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (inv_b_sqrt_sum M) (by positivity))
            (Nat.cast_nonneg M)
      _ = (M : ℝ) * (6 / √Z) := by ring
  calc (S.card : ℝ) * √Z
      ≤ ((M : ℝ) * (6 / √Z)) * √Z := mul_le_mul_of_nonneg_right hbound hsZ_pos.le
    _ = 6 * (M : ℝ) := by field_simp [hsZ_pos.ne']; ring

end

#print axioms exp_decomp
#print axioms sqPart_ab
#print axioms sqAB_pos
#print axioms sqPart_dvd
#print axioms sqAB_le
#print axioms inv_b_sqrt_sum
#print axioms inner_a_tail
#print axioms squareful_tail_count
end GoldbachZfcReduction.P4SquarefulPart
