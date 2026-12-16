import OddProgressions
import OrdinaryUniform
import VaughanDivisors
import RootCauchy

/- Paper 7, Theorem 1.3(iii) & Theorem 1.4(iv) Type-I mechanism:
   Unconditional Vaughan decomposition of `μ` and unconditional Type-I
   self-annihilation at `e = 1` in ZFC (`|T_I(X; U, V)| ≪_A X / (log X)^A`
   and `|S_{2,1}^{stat}(X) - T_{II}(X; U, U)| ≪_A X / (log X)^A`). -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7VaughanMu
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales VaughanIdentity VaughanDivisors
open DivisorTail BVCharacter BVArithmetic BVAbel
open OddProgressions OrdinaryUniform Paper7Square RootCauchy
open scoped ArithmeticFunction Classical

def muSmall (U V m : ℕ) : ℝ := smallMu U m + smallMu V m

def gammaUV (U V d : ℕ) : ℝ := (smallMu U * smallMu V) d

def muTypeI (U V m : ℕ) : ℝ :=
  -∑ d ∈ m.divisors.filter (fun d => d ≤ U * V), gammaUV U V d

def muTypeII (U V m : ℕ) : ℝ := (VaughanIdentity.high U (μ : AF) * longMu V) m

theorem muSmall_symm (U m : ℕ) :
    muSmall U U m = 2 * (moebius m : ℝ) * (if m ≤ U then 1 else 0) := by
  unfold muSmall smallMu
  rw [low_apply]
  split_ifs <;> simp [two_mul]

theorem gammaUV_apply (U V d : ℕ) :
    gammaUV U V d = ∑ p ∈ d.divisorsAntidiagonal, smallMu U p.1 * smallMu V p.2 := rfl

theorem gammaUV_support {U V d : ℕ} (hd : U * V < d) : gammaUV U V d = 0 := by
  rw [gammaUV_apply]
  refine sum_eq_zero fun z hz => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
  unfold smallMu
  rw [low_apply, low_apply]
  split_ifs with h1 h2
  · exact False.elim (hd.not_le (he ▸ Nat.mul_le_mul h1 h2))
  · ring
  · ring
  · ring

theorem gammaUV_abs_le_tau (U V d : ℕ) : |gammaUV U V d| ≤ tau d := by
  rw [gammaUV_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ p ∈ d.divisorsAntidiagonal, |smallMu U p.1 * smallMu V p.2|)
      ≤ ∑ _p ∈ d.divisorsAntidiagonal, (1 : ℝ) := by
        refine sum_le_sum fun p _ => ?_
        rw [abs_mul]
        exact mul_le_one₀ (VaughanReduction.smallmu_le U p.1) (abs_nonneg _)
          (VaughanReduction.smallmu_le V p.2)
    _ = ∑ _a ∈ d.divisors, (1 : ℝ) :=
        Nat.sum_divisorsAntidiagonal fun _ _ => (1 : ℝ)
    _ = tau d := by simp [tau]

theorem af_vaughan_mu (U V : ℕ) :
    (μ : AF) = smallMu U + smallMu V - (smallMu U * smallMu V) * (ζ : AF) +
      VaughanIdentity.high U (μ : AF) * longMu V := by
  have h1 : (μ : AF) * (ζ : AF) = 1 := coe_moebius_mul_coe_zeta
  unfold longMu smallMu
  unfold VaughanIdentity.high
  linear_combination -((μ : AF) - low U (μ : AF) - low V (μ : AF)) * h1

theorem vaughan_mu_identity (U V m : ℕ) :
    (moebius m : ℝ) = muSmall U V m + muTypeI U V m + muTypeII U V m := by
  have he := congrArg (fun f : AF => f m) (af_vaughan_mu U V)
  change (moebius m : ℝ) = (smallMu U m + smallMu V m) -
    ((smallMu U * smallMu V) * (ζ : AF)) m +
    (VaughanIdentity.high U (μ : AF) * longMu V) m at he
  rw [coe_mul_zeta_apply] at he
  have hdom : (∑ d ∈ m.divisors, gammaUV U V d) =
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U * V), gammaUV U V d := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have hgt : U * V < d := not_le.mp fun hle => hnot (mem_filter.mpr ⟨hd, hle⟩)
    exact gammaUV_support hgt
  change (∑ d ∈ m.divisors, (smallMu U * smallMu V) d) = _ at hdom
  rw [hdom] at he
  unfold muSmall muTypeI muTypeII
  linarith

def T_small (X U V : ℕ) : ℝ :=
  -∑ n ∈ Icc 1 (X - 2), vonMangoldt n * muSmall U V (X - n) * Real.log ((X - n : ℕ) : ℝ)

def T_I (X U V : ℕ) : ℝ :=
  -∑ n ∈ Icc 1 (X - 2), vonMangoldt n * muTypeI U V (X - n) * Real.log ((X - n : ℕ) : ℝ)

def T_II (X U V : ℕ) : ℝ :=
  -∑ n ∈ Icc 1 (X - 2), vonMangoldt n * muTypeII U V (X - n) * Real.log ((X - n : ℕ) : ℝ)

theorem S2_one_eq (X : ℕ) :
    S2 X 1 (X - 2) =
      -∑ n ∈ Icc 1 (X - 2), vonMangoldt n * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ) := by
  have hfilt : (Icc 1 (X - 2)).filter (fun n => Nat.ModEq 1 n X) = Icc 1 (X - 2) :=
    filter_true_of_mem fun _ _ => Nat.modEq_one
  change (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq 1 n X),
    vonMangoldt n * Paper7Cut.weight ((X - n) / 1)) = _
  rw [hfilt, ← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.div_one, Paper7Cut.weight]
  ring

theorem S2_one_split (X U V : ℕ) :
    S2 X 1 (X - 2) = T_small X U V + T_I X U V + T_II X U V := by
  rw [S2_one_eq]
  unfold T_small T_I T_II
  simp only [← neg_add_rev, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [vaughan_mu_identity U V (X - n)]
  ring

theorem low_branch_bound (X U : ℕ) :
    |∑ n ∈ Icc 1 (X - 2), vonMangoldt n * smallMu U (X - n) * Real.log ((X - n : ℕ) : ℝ)| ≤
      (U : ℝ) * (Real.log X) ^ 2 := by
  have hl_nn : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  let S := (Icc 1 (X - 2)).filter fun n => X - n ≤ U
  have hcard : S.card ≤ U := by
    have hinj : Set.InjOn (fun n => X - n) S := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp at heq
      have h1 := (mem_Icc.mp (mem_filter.mp hn₁).1).2
      have h2 := (mem_Icc.mp (mem_filter.mp hn₂).1).2
      omega
    have himg : S.image (fun n => X - n) ⊆ Icc 1 U := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨hI, hle⟩ := mem_filter.mp hn
      obtain ⟨_, hn2⟩ := mem_Icc.mp hI
      exact mem_Icc.mpr ⟨by omega, hle⟩
    simpa [card_image_of_injOn hinj] using card_le_card himg
  have heq : (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * smallMu U (X - n) * Real.log ((X - n : ℕ) : ℝ)) =
      ∑ n ∈ S, vonMangoldt n * (moebius (X - n) : ℝ) * Real.log ((X - n : ℕ) : ℝ) := by
    symm
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    unfold smallMu
    rw [low_apply]
    split_ifs <;> simp [intCoe_apply]
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((Real.log X) ^ 2) ?_).trans ?_
  · intro n hn
    obtain ⟨hI, _⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hI
    have hm1 : 1 ≤ X - n := by omega
    have hmX : X - n ≤ X := Nat.sub_le X n
    have hnX : n ≤ X := by omega
    have hL1 : vonMangoldt n ≤ Real.log X :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX))
    have hL2 : Real.log ((X - n : ℕ) : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX)
    have hL2_nn : 0 ≤ Real.log ((X - n : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hm1)
    have hmu : |(moebius (X - n) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg hL2_nn, sq]
    calc vonMangoldt n * |(moebius (X - n) : ℝ)| * Real.log ((X - n : ℕ) : ℝ)
        ≤ Real.log X * 1 * Real.log X :=
          mul_le_mul (mul_le_mul hL1 hmu (abs_nonneg _) hl_nn) hL2 hL2_nn (by positivity)
      _ = Real.log X * Real.log X := by ring
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

theorem T_small_bound (X U V : ℕ) :
    |T_small X U V| ≤ ((U : ℝ) + V) * (Real.log X) ^ 2 := by
  unfold T_small muSmall
  rw [abs_neg]
  have hsplit : (∑ n ∈ Icc 1 (X - 2),
      vonMangoldt n * (smallMu U (X - n) + smallMu V (X - n)) * Real.log ((X - n : ℕ) : ℝ)) =
      (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * smallMu U (X - n) * Real.log ((X - n : ℕ) : ℝ)) +
      (∑ n ∈ Icc 1 (X - 2), vonMangoldt n * smallMu V (X - n) * Real.log ((X - n : ℕ) : ℝ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsplit, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (low_branch_bound X U) (low_branch_bound X V))

theorem T_small_symm_bound (X U : ℕ) :
    |T_small X U U| ≤ 2 * (U : ℝ) * (Real.log X) ^ 2 := by
  simpa [two_mul] using T_small_bound X U U

def weightedProg (X d : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
    vonMangoldt n * Real.log ((X - n : ℕ) : ℝ)

def logMainTerm (X : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (X - 2), Real.log ((X - n : ℕ) : ℝ)

theorem logMainTerm_bounds (X : ℕ) :
    0 ≤ logMainTerm X ∧ logMainTerm X ≤ (X : ℝ) * Real.log X := by
  unfold logMainTerm
  have hl_nn : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  constructor
  · refine sum_nonneg fun n hn => ?_
    obtain ⟨_, hn2⟩ := mem_Icc.mp hn
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - n by omega))
  · refine (sum_le_card_nsmul _ _ (Real.log X) fun n hn => ?_).trans ?_
    · obtain ⟨_, hn2⟩ := mem_Icc.mp hn
      exact Real.log_le_log (by exact_mod_cast (show 0 < X - n by omega))
        (by exact_mod_cast Nat.sub_le X n)
    · rw [Nat.card_Icc, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show X - 2 + 1 - 1 ≤ X by omega)) hl_nn

theorem T_I_fubini (X U V : ℕ) :
    T_I X U V = ∑ d ∈ Icc 1 (U * V), gammaUV U V d * weightedProg X d := by
  unfold T_I muTypeI weightedProg
  simp only [mul_neg, neg_mul, sum_neg_distrib, neg_neg]
  calc (∑ n ∈ Icc 1 (X - 2),
          vonMangoldt n * (∑ d ∈ (X - n).divisors.filter (fun d => d ≤ U * V), gammaUV U V d) *
            Real.log ((X - n : ℕ) : ℝ))
      = ∑ n ∈ Icc 1 (X - 2), ∑ d ∈ Icc 1 (U * V),
          if Nat.ModEq d n X then gammaUV U V d * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ)) else 0 := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨_, hn2⟩ := mem_Icc.mp hn
        have hm_pos : 0 < X - n := by omega
        have hset : (X - n).divisors.filter (fun d => d ≤ U * V) =
            (Icc 1 (U * V)).filter (fun d => Nat.ModEq d n X) := by
          ext d
          simp only [mem_filter, Nat.mem_divisors, mem_Icc,
            Nat.modEq_iff_dvd' (show n ≤ X by omega)]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm_pos, h.2⟩, h.1.1⟩,
            fun h => ⟨⟨h.2, hm_pos.ne'⟩, h.1.2⟩⟩
        rw [hset, mul_sum, sum_mul, ← sum_filter]
        exact sum_congr rfl fun d _ => by ring
    _ = ∑ d ∈ Icc 1 (U * V), ∑ n ∈ Icc 1 (X - 2),
          if Nat.ModEq d n X then gammaUV U V d * (vonMangoldt n * Real.log ((X - n : ℕ) : ℝ)) else 0 :=
        sum_comm
    _ = ∑ d ∈ Icc 1 (U * V), gammaUV U V d *
          ∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
            vonMangoldt n * Real.log ((X - n : ℕ) : ℝ) := by
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, sum_filter]

theorem abel_reflected_log {X : ℕ} (a : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hpref : ∀ t ∈ Icc 1 (X - 2), |∑ n ∈ Icc 1 t, a n| ≤ E) :
    |∑ n ∈ Icc 1 (X - 2), a n * Real.log ((X - n : ℕ) : ℝ)| ≤ E * Real.log X := by
  by_cases hX : X < 3
  · have hemp : Icc 1 (X - 2) = ∅ := Icc_eq_empty (by omega)
    rw [hemp, sum_empty, abs_zero]
    exact mul_nonneg hE (Real.log_natCast_nonneg X)
  have hX3 : 3 ≤ X := not_lt.mp hX
  let A (t : ℕ) : ℝ := ∑ n ∈ Icc 1 t, a n
  have hlog_tel : ∀ n ∈ Icc 1 (X - 2),
      Real.log ((X - n : ℕ) : ℝ) = Real.log 2 +
        ∑ t ∈ Icc n (X - 3), (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    have haux : ∀ m : ℕ, n ≤ m → m ≤ X - 2 →
        Real.log ((X - n : ℕ) : ℝ) = Real.log ((X - m : ℕ) : ℝ) +
          ∑ t ∈ Icc n (m - 1), (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) := by
      intro m hnm
      induction m, hnm using Nat.le_induction with
      | base =>
        intro _
        rw [Icc_eq_empty (by omega), sum_empty, add_zero]
      | succ k hnk ih =>
        intro hk2
        have hstep := ih (by omega)
        rw [show k + 1 - 1 = k by omega]
        by_cases hnk_eq : n = k
        · subst hnk_eq
          have hsub : Icc n (n - 1) = ∅ := Icc_eq_empty (by omega)
          rw [hsub, sum_empty, add_zero] at hstep
          rw [Icc_self, sum_singleton, show X - 1 - n = X - (n + 1) by omega]
          ring
        · have hIcc : Icc n k = insert k (Icc n (k - 1)) := by
            ext t; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp; omega)]
          rw [show X - 1 - k = X - (k + 1) by omega, hstep]
          ring
    have hfin := haux (X - 2) hn2 le_rfl
    rwa [show X - (X - 2) = 2 by omega, show X - 2 - 1 = X - 3 by omega, Nat.cast_ofNat] at hfin
  have hid : (∑ n ∈ Icc 1 (X - 2), a n * Real.log ((X - n : ℕ) : ℝ)) =
      A (X - 2) * Real.log 2 +
        ∑ t ∈ Icc 1 (X - 3), A t * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) := by
    calc (∑ n ∈ Icc 1 (X - 2), a n * Real.log ((X - n : ℕ) : ℝ))
        = ∑ n ∈ Icc 1 (X - 2), a n * (Real.log 2 +
            ∑ t ∈ Icc n (X - 3), (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ))) :=
          sum_congr rfl fun n hn => by rw [hlog_tel n hn]
      _ = A (X - 2) * Real.log 2 +
            ∑ n ∈ Icc 1 (X - 2), ∑ t ∈ Icc 1 (X - 3),
              if n ≤ t then a n * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) else 0 := by
          simp_rw [mul_add]
          rw [sum_add_distrib, ← sum_mul]
          congr 1
          refine sum_congr rfl fun n hn => ?_
          obtain ⟨hn1, _⟩ := mem_Icc.mp hn
          rw [mul_sum, ← sum_filter]
          refine sum_congr ?_ (fun _ _ => rfl)
          ext t
          simp only [mem_Icc, mem_filter]
          exact ⟨fun h => ⟨⟨hn1.trans h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
      _ = A (X - 2) * Real.log 2 +
            ∑ t ∈ Icc 1 (X - 3), ∑ n ∈ Icc 1 (X - 2),
              if n ≤ t then a n * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) else 0 := by
          rw [sum_comm]
      _ = A (X - 2) * Real.log 2 +
            ∑ t ∈ Icc 1 (X - 3), A t * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) := by
          congr 1
          refine sum_congr rfl fun t ht => ?_
          obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
          rw [← sum_filter]
          have hfilt : (Icc 1 (X - 2)).filter (fun n => n ≤ t) = Icc 1 t := by
            ext n; simp only [mem_filter, mem_Icc]; omega
          rw [hfilt, ← sum_mul]
  rw [hid]
  have h2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA_end : |A (X - 2)| ≤ E := hpref (X - 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsum_abs : |∑ t ∈ Icc 1 (X - 3),
      A t * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ))| ≤
      E * ∑ t ∈ Icc 1 (X - 3), (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    have hdiff_nn : 0 ≤ Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ) := by
      apply sub_nonneg.mpr
      exact Real.log_le_log (by exact_mod_cast (show 0 < X - 1 - t by omega))
        (by exact_mod_cast (show X - 1 - t ≤ X - t by omega))
    rw [abs_mul, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_right (hpref t (mem_Icc.mpr ⟨ht1, by omega⟩)) hdiff_nn
  have htel_one := hlog_tel 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hlogX1 : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast (show 0 < X - 1 by omega))
      (by exact_mod_cast Nat.sub_le X 1)
  calc |A (X - 2) * Real.log 2 +
          ∑ t ∈ Icc 1 (X - 3), A t * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ))|
      ≤ |A (X - 2) * Real.log 2| +
          |∑ t ∈ Icc 1 (X - 3), A t * (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ))| :=
        abs_add_le _ _
    _ ≤ E * Real.log 2 +
          E * ∑ t ∈ Icc 1 (X - 3), (Real.log ((X - t : ℕ) : ℝ) - Real.log ((X - 1 - t : ℕ) : ℝ)) := by
        refine add_le_add ?_ hsum_abs
        rw [abs_mul, abs_of_nonneg h2_nn]
        exact mul_le_mul_of_nonneg_right hA_end h2_nn
    _ = E * Real.log ((X - 1 : ℕ) : ℝ) := by rw [← mul_add, ← htel_one]
    _ ≤ E * Real.log X := mul_le_mul_of_nonneg_left hlogX1 hE

def minProgErr (X d : ℕ) : ℝ :=
  min (oddFamily X d) (5 * (X : ℝ) * Real.log X / d)

theorem minProgErr_nonneg {X : ℕ} (hl : 1 ≤ Real.log X) (d : ℕ) :
    0 ≤ minProgErr X d := by
  unfold minProgErr
  exact le_min (oddFamily_nonneg X d) (by positivity)

theorem trivial_prefix_err {X d t : ℕ} (hl : 1 ≤ Real.log X) (hd1 : 1 ≤ d) (hdX : d ≤ X)
    (ht : t ≤ X) :
    |ProgressionBridge.prefixSum X d t - (t : ℝ) * localFactor X d| ≤
      5 * (X : ℝ) * Real.log X / d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hl_nn : 0 ≤ Real.log X := by linarith
  have h1 : 0 ≤ ProgressionBridge.prefixSum X d t := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have h2 : ProgressionBridge.prefixSum X d t ≤ 2 * (X : ℝ) * Real.log X / d := by
    let S := (Icc 1 t).filter (fun n => Nat.ModEq d n X)
    have hcard : S.card ≤ X / d + 1 := by
      have hinj : Set.InjOn (fun n => (X - n) / d) S := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp at heq
        obtain ⟨hI₁, hm₁⟩ := mem_filter.mp hn₁
        obtain ⟨hI₂, hm₂⟩ := mem_filter.mp hn₂
        have hn₁X : n₁ ≤ X := (mem_Icc.mp hI₁).2.trans ht
        have hn₂X : n₂ ≤ X := (mem_Icc.mp hI₂).2.trans ht
        have hdvd₁ : d ∣ X - n₁ := (Nat.modEq_iff_dvd' hn₁X).mp hm₁
        have hdvd₂ : d ∣ X - n₂ := (Nat.modEq_iff_dvd' hn₂X).mp hm₂
        have hsub_eq : X - n₁ = X - n₂ := by
          rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, heq]
        omega
      have himg : S.image (fun n => (X - n) / d) ⊆ range (X / d + 1) := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
        rw [mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right (Nat.sub_le X n)
      simpa [card_image_of_injOn hinj] using card_le_card himg
    calc ProgressionBridge.prefixSum X d t
        ≤ S.card • Real.log X := by
          refine sum_le_card_nsmul _ _ (Real.log X) fun n hn => ?_
          obtain ⟨hI, _⟩ := mem_filter.mp hn
          obtain ⟨hn1, hnt⟩ := mem_Icc.mp hI
          exact vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnt.trans ht))
      _ ≤ ((X / d + 1 : ℕ) : ℝ) * Real.log X := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hl_nn
      _ ≤ ((X : ℝ) / d + (X : ℝ) / d) * Real.log X := by
          refine mul_le_mul_of_nonneg_right ?_ hl_nn
          push_cast
          have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
          have hone : (1 : ℝ) ≤ (X : ℝ) / d := (one_le_div hd_pos).mpr (by exact_mod_cast hdX)
          linarith
      _ = 2 * (X : ℝ) * Real.log X / d := by ring
  have h3 : 0 ≤ (t : ℝ) * localFactor X d :=
    mul_nonneg (Nat.cast_nonneg t) (ProgressionBridge.local_unit hd1).1
  have h4 : (t : ℝ) * localFactor X d ≤ 3 * (X : ℝ) * Real.log X / d := by
    unfold localFactor
    split_ifs
    · have hrec := BVArithmetic.reciprocal hl hd1 hdX
      calc (t : ℝ) * (d.totient : ℝ)⁻¹
          ≤ (X : ℝ) * (3 * Real.log X * (d : ℝ)⁻¹) :=
            mul_le_mul (by exact_mod_cast ht) hrec (by positivity) (Nat.cast_nonneg X)
        _ = 3 * (X : ℝ) * Real.log X / d := by ring
    · rw [mul_zero]; positivity
  rw [abs_le]
  constructor <;> linarith [show 2 * (X : ℝ) * Real.log X / d + 3 * (X : ℝ) * Real.log X / d =
    5 * (X : ℝ) * Real.log X / d by ring,
    show (0 : ℝ) ≤ 2 * (X : ℝ) * Real.log X / d by positivity,
    show (0 : ℝ) ≤ 3 * (X : ℝ) * Real.log X / d by positivity]

theorem weightedProg_approx {X d : ℕ} (he : Even X) (hl : 1 ≤ Real.log X)
    (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    |weightedProg X d - logMainTerm X * localFactor X d| ≤
      Real.log X * minProgErr X d + (Real.log X) ^ 2 := by
  have hx1 : 1 ≤ X := hd1.trans hdX
  have hl_nn : 0 ≤ Real.log X := by linarith
  by_cases hc : Nat.Coprime d X
  · have hodd : _root_.Odd d := odd_of_coprime_even hc he
    have hpref : ∀ t ∈ Icc 1 (X - 2),
        |∑ n ∈ Icc 1 t, ((if Nat.ModEq d n X then vonMangoldt n else 0) - localFactor X d)| ≤
          minProgErr X d := by
      intro t ht
      have htX : t ≤ X := (mem_Icc.mp ht).2.trans (Nat.sub_le X 2)
      have hrew : (∑ n ∈ Icc 1 t, ((if Nat.ModEq d n X then vonMangoldt n else 0) - localFactor X d)) =
          ProgressionBridge.prefixSum X d t - (t : ℝ) * localFactor X d := by
        rw [sum_sub_distrib, ← sum_filter, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rfl
      rw [hrew]
      refine le_min ?_ (trivial_prefix_err hl hd1 hdX htX)
      rw [oddFamily, if_pos hodd]
      exact BVCharacter.estimate hd1 hc htX
    have hrew_main : weightedProg X d - logMainTerm X * localFactor X d =
        ∑ n ∈ Icc 1 (X - 2),
          ((if Nat.ModEq d n X then vonMangoldt n else 0) - localFactor X d) *
            Real.log ((X - n : ℕ) : ℝ) := by
      unfold weightedProg logMainTerm
      rw [sum_filter, sum_mul]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hrew_main]
    have hab := abel_reflected_log _ (minProgErr_nonneg hl d) hpref
    linarith [sq_nonneg (Real.log X), show minProgErr X d * Real.log X = Real.log X * minProgErr X d by ring]
  · have hlf : localFactor X d = 0 := if_neg hc
    rw [hlf, mul_zero, sub_zero]
    have hwp_nn : 0 ≤ weightedProg X d := by
      unfold weightedProg
      refine sum_nonneg fun n hn => mul_nonneg vonMangoldt_nonneg ?_
      have hn2 := (mem_Icc.mp (mem_filter.mp hn).1).2
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ X - n by omega))
    have hwp_le : weightedProg X d ≤ (Real.log X) ^ 2 := by
      unfold weightedProg
      calc (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X),
              vonMangoldt n * Real.log ((X - n : ℕ) : ℝ))
          ≤ (∑ n ∈ (Icc 1 (X - 2)).filter (fun n => Nat.ModEq d n X), vonMangoldt n) * Real.log X := by
            rw [sum_mul]
            refine sum_le_sum fun n hn => ?_
            have hn2 := (mem_Icc.mp (mem_filter.mp hn).1).2
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast (show 0 < X - n by omega))
                (by exact_mod_cast Nat.sub_le X n)) vonMangoldt_nonneg
        _ ≤ Real.log X * Real.log X := by
            refine mul_le_mul_of_nonneg_right (BadModulus.psi_nonunit hx1 hc _ ?_) hl_nn
            intro n hn
            obtain ⟨hI, hm⟩ := mem_filter.mp hn
            exact ⟨(mem_Icc.mp hI).2.trans (Nat.sub_le X 2), hm⟩
        _ = (Real.log X) ^ 2 := (sq _).symm
    rw [abs_of_nonneg hwp_nn]
    linarith [mul_nonneg hl_nn (minProgErr_nonneg hl d)]

theorem tau_sq_over_d_sum {Q X : ℕ} (hl : 1 ≤ Real.log X) (hQX : Q ≤ X) :
    (∑ d ∈ Icc 1 Q, (tau d) ^ 2 / (d : ℝ)) ≤ 24 * (Real.log X) ^ 4 := by
  let f (d : ℕ) : ℝ := (tau d) ^ 2 / (d : ℝ)
  let K : ℝ := (H X) ^ 3
  have hK : 0 ≤ K := pow_nonneg (hpos X) 3
  have hmom : ∀ j ∈ Icc 1 Q, BVAbel.moment f j ≤ K * j := by
    intro j hj
    obtain ⟨_, hjQ⟩ := mem_Icc.mp hj
    have hmom_eq : BVAbel.moment f j = ∑ r ∈ Icc 1 j, (tau r) ^ 2 := by
      unfold BVAbel.moment f
      refine sum_congr rfl fun r hr => ?_
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.mp hr).1
      field_simp [hr_pos.ne']
    rw [hmom_eq]
    calc (∑ r ∈ Icc 1 j, (tau r) ^ 2)
        ≤ (j : ℝ) * (H j) ^ 3 := VaughanDivisors.square j
      _ ≤ (j : ℝ) * (H X) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hpos j) (hmono (hjQ.trans hQX)) 3)
            (Nat.cast_nonneg j)
      _ = K * j := by dsimp [K]; ring
  have hab := BVAbel.partial_sum hK hQX hl hmom
  have hHX : H X ≤ 2 * Real.log X := by unfold H; linarith
  calc (∑ d ∈ Icc 1 Q, (tau d) ^ 2 / (d : ℝ))
      ≤ 3 * (H X) ^ 3 * Real.log X := hab
    _ ≤ 3 * (2 * Real.log X) ^ 3 * Real.log X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos X) hHX 3) (by norm_num))
          (by linarith)
    _ = 24 * (Real.log X) ^ 4 := by ring

theorem tau_minProgErr_cauchy {Q X : ℕ} (hl : 1 ≤ Real.log X) (hQX : Q ≤ X) :
    (∑ d ∈ Icc 1 Q, tau d * minProgErr X d) ^ 2 ≤
      120 * (X : ℝ) * (Real.log X) ^ 5 * ∑ d ∈ Icc 1 Q, oddFamily X d := by
  let u (d : ℕ) : ℝ := tau d / √(d : ℝ)
  let v (d : ℕ) : ℝ := √(d : ℝ) * minProgErr X d
  have hprod : ∀ d ∈ Icc 1 Q, tau d * minProgErr X d = u d * v d := by
    intro d hd
    have hsq_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast (mem_Icc.mp hd).1)
    dsimp [u, v]; field_simp [hsq_ne]; ring
  have hu2 : (∑ d ∈ Icc 1 Q, (u d) ^ 2) ≤ 24 * (Real.log X) ^ 4 := by
    have heq : ∀ d ∈ Icc 1 Q, (u d) ^ 2 = (tau d) ^ 2 / (d : ℝ) := by
      intro d _
      dsimp [u]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    rw [sum_congr rfl heq]
    exact tau_sq_over_d_sum hl hQX
  have hv2 : (∑ d ∈ Icc 1 Q, (v d) ^ 2) ≤
      5 * (X : ℝ) * Real.log X * ∑ d ∈ Icc 1 Q, oddFamily X d := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hmin1 : minProgErr X d ≤ oddFamily X d := min_le_left _ _
    have hmin2 : (d : ℝ) * minProgErr X d ≤ 5 * (X : ℝ) * Real.log X :=
      (le_div_iff₀' hd_pos).mp (min_le_right _ _)
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq, ← mul_assoc]
    calc (d : ℝ) * minProgErr X d * minProgErr X d
        ≤ (5 * (X : ℝ) * Real.log X) * minProgErr X d :=
          mul_le_mul_of_nonneg_right hmin2 (minProgErr_nonneg hl d)
      _ ≤ (5 * (X : ℝ) * Real.log X) * oddFamily X d :=
          mul_le_mul_of_nonneg_left hmin1 (by positivity)
  rw [sum_congr rfl hprod]
  refine (RootCauchy.finset_cauchy_schwarz _ u v).trans ?_
  calc (∑ d ∈ Icc 1 Q, (u d) ^ 2) * (∑ d ∈ Icc 1 Q, (v d) ^ 2)
      ≤ (24 * (Real.log X) ^ 4) * (5 * (X : ℝ) * Real.log X * ∑ d ∈ Icc 1 Q, oddFamily X d) :=
        mul_le_mul hu2 hv2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 120 * (X : ℝ) * (Real.log X) ^ 5 * ∑ d ∈ Icc 1 Q, oddFamily X d := by ring

theorem totient_mul_gcd_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a * b).totient : ℝ) * ((Nat.gcd a b).totient : ℝ) =
      (a.totient : ℝ) * (b.totient : ℝ) * (Nat.gcd a b : ℝ) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hunion : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha.ne' hb.ne'
  have hinter : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, mem_inter, Nat.dvd_gcd_iff, ne_eq, ha.ne', hb.ne',
      hg.ne', not_false_eq_true, and_true]
    tauto
  have hrel : ∀ k : ℕ, (k.totient : ℝ) * (∏ p ∈ k.primeFactors, (p : ℝ)) =
      (k : ℝ) * (∏ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ)) := by
    intro k
    have hk := congrArg (Nat.cast (R := ℝ)) (Nat.totient_mul_prod_primeFactors k)
    simpa only [Nat.cast_mul, Nat.cast_prod] using hk
  have hp_union : (∏ p ∈ a.primeFactors ∪ b.primeFactors, (p : ℝ)) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, (p : ℝ)) =
      (∏ p ∈ a.primeFactors, (p : ℝ)) * (∏ p ∈ b.primeFactors, (p : ℝ)) :=
    Finset.prod_union_inter
  have hp1_union : (∏ p ∈ a.primeFactors ∪ b.primeFactors, ((p - 1 : ℕ) : ℝ)) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      (∏ p ∈ a.primeFactors, ((p - 1 : ℕ) : ℝ)) *
        (∏ p ∈ b.primeFactors, ((p - 1 : ℕ) : ℝ)) :=
    Finset.prod_union_inter
  have hP_pos : 0 < (∏ p ∈ (a * b).primeFactors, (p : ℝ)) *
      (∏ p ∈ (Nat.gcd a b).primeFactors, (p : ℝ)) := by
    refine mul_pos (prod_pos fun p hp => ?_) (prod_pos fun p hp => ?_)
    · exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    · exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  apply mul_right_cancel₀ hP_pos.ne'
  calc ((a * b).totient : ℝ) * ((Nat.gcd a b).totient : ℝ) *
          ((∏ p ∈ (a * b).primeFactors, (p : ℝ)) * (∏ p ∈ (Nat.gcd a b).primeFactors, (p : ℝ)))
      = (((a * b).totient : ℝ) * (∏ p ∈ (a * b).primeFactors, (p : ℝ))) *
          (((Nat.gcd a b).totient : ℝ) * (∏ p ∈ (Nat.gcd a b).primeFactors, (p : ℝ))) := by ring
    _ = ((a * b : ℕ) : ℝ) * (∏ p ∈ a.primeFactors ∪ b.primeFactors, ((p - 1 : ℕ) : ℝ)) *
          ((Nat.gcd a b : ℝ) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, ((p - 1 : ℕ) : ℝ))) := by
        rw [hrel (a * b), hrel (Nat.gcd a b), hunion, hinter]
    _ = (a : ℝ) * (b : ℝ) * (Nat.gcd a b : ℝ) *
          ((∏ p ∈ a.primeFactors ∪ b.primeFactors, ((p - 1 : ℕ) : ℝ)) *
            (∏ p ∈ a.primeFactors ∩ b.primeFactors, ((p - 1 : ℕ) : ℝ))) := by
        push_cast; ring
    _ = ((a : ℝ) * ∏ p ∈ a.primeFactors, ((p - 1 : ℕ) : ℝ)) *
          ((b : ℝ) * ∏ p ∈ b.primeFactors, ((p - 1 : ℕ) : ℝ)) * (Nat.gcd a b : ℝ) := by
        rw [hp1_union]; ring
    _ = ((a.totient : ℝ) * ∏ p ∈ a.primeFactors, (p : ℝ)) *
          ((b.totient : ℝ) * ∏ p ∈ b.primeFactors, (p : ℝ)) * (Nat.gcd a b : ℝ) := by
        rw [← hrel a, ← hrel b]
    _ = (a.totient : ℝ) * (b.totient : ℝ) * (Nat.gcd a b : ℝ) *
          ((∏ p ∈ (a * b).primeFactors, (p : ℝ)) * (∏ p ∈ (Nat.gcd a b).primeFactors, (p : ℝ))) := by
        rw [hunion, hinter, hp_union]; ring

theorem totient_over_self_eq_moebius_sum {g : ℕ} (hg : 0 < g) :
    (g.totient : ℝ) / (g : ℝ) = ∑ r ∈ g.divisors, (moebius r : ℝ) / (r : ℝ) := by
  let T : AF := ⟨fun n => (n.totient : ℝ), by simp⟩
  let Id : AF := ⟨fun n => (n : ℝ), by simp⟩
  have hTZ : T * (ζ : AF) = Id := by
    ext n
    rw [coe_mul_zeta_apply]
    change (∑ d ∈ n.divisors, (d.totient : ℝ)) = (n : ℝ)
    exact_mod_cast Nat.sum_totient n
  have hTM : T = Id * (μ : AF) := by
    calc T = T * ((ζ : AF) * (μ : AF)) := by rw [coe_zeta_mul_coe_moebius, mul_one]
      _ = (T * (ζ : AF)) * (μ : AF) := (mul_assoc _ _ _).symm
      _ = Id * (μ : AF) := by rw [hTZ]
  have he := congrArg (fun f : AF => f g) hTM
  dsimp [T, Id] at he
  rw [Nat.sum_divisorsAntidiagonal' (fun d r => (d : ℝ) * (moebius r : ℝ))] at he
  have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [he, sum_div]
  refine sum_congr rfl fun r hr => ?_
  have hdvd : r ∣ g := (Nat.mem_divisors.mp hr).1
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hdvd hg
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  field_simp [hg_ne, hr_ne]
  ring

theorem inv_totient_mul_moebius {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((a * b).totient : ℝ)⁻¹ =
      ((a.totient : ℝ)⁻¹ * (b.totient : ℝ)⁻¹) *
        ∑ r ∈ (Nat.gcd a b).divisors, (moebius r : ℝ) / (r : ℝ) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hab_t : (0 : ℝ) < (a * b).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos ha hb)
  have ha_t : (0 : ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hb_t : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hg_r : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast hg
  rw [← totient_over_self_eq_moebius_sum hg]
  have hrel := totient_mul_gcd_eq ha hb
  field_simp [hab_t.ne', ha_t.ne', hb_t.ne', hg_r.ne']
  linarith

theorem multiple_plain_factor (X U r : ℕ) (hr : 1 ≤ r) (hsf : Squarefree r)
    (hcop : Nat.Coprime r X) :
    (∑ a ∈ (Icc 1 U).filter (fun a => r ∣ a ∧ Nat.Coprime a X),
      (moebius a : ℝ) / (a.totient : ℝ)) =
      ((moebius r : ℝ) / (r.totient : ℝ)) * plain (r * X) (U / r) := by
  rw [plain, mul_sum]
  let S₁ := ((Icc 1 U).filter (fun a => r ∣ a ∧ Nat.Coprime a X)).filter Squarefree
  let S₂ := ((Icc 1 (U / r)).filter (fun k => Nat.Coprime k (r * X))).filter Squarefree
  have hs1 : (∑ a ∈ (Icc 1 U).filter (fun a => r ∣ a ∧ Nat.Coprime a X),
      (moebius a : ℝ) / (a.totient : ℝ)) =
      ∑ a ∈ S₁, (moebius a : ℝ) / (a.totient : ℝ) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro a _ hns
    have hnsf : ¬ Squarefree a := fun h => hns (mem_filter.mpr ⟨by assumption, h⟩)
    simp [moebius_eq_zero_of_not_squarefree hnsf]
  have hs2 : (∑ k ∈ (Icc 1 (U / r)).filter (fun k => Nat.Coprime k (r * X)),
      ((moebius r : ℝ) / (r.totient : ℝ)) * ((moebius k : ℝ) / (k.totient : ℝ))) =
      ∑ k ∈ S₂, ((moebius r : ℝ) / (r.totient : ℝ)) * ((moebius k : ℝ) / (k.totient : ℝ)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k _ hns
    have hnsf : ¬ Squarefree k := fun h => hns (mem_filter.mpr ⟨by assumption, h⟩)
    simp [moebius_eq_zero_of_not_squarefree hnsf]
  rw [hs1, hs2]
  symm
  refine sum_bij (fun k _ => r * k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkI, hksf⟩ := mem_filter.mp hk
    obtain ⟨hk_range, hk_cop⟩ := mem_filter.mp hkI
    obtain ⟨hk1, hkU⟩ := mem_Icc.mp hk_range
    have hrk_cop_r : Nat.Coprime k r := (Nat.coprime_mul_iff_right.mp hk_cop).1
    have hrk_cop_X : Nat.Coprime k X := (Nat.coprime_mul_iff_right.mp hk_cop).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr hk1, ?_⟩,
      dvd_mul_right r k, Nat.coprime_mul_iff_left.mpr ⟨hcop, hrk_cop_X⟩⟩, ?_⟩
    · dsimp; rw [mul_comm]; exact (Nat.le_div_iff_mul_le hr).mp hkU
    · exact (Nat.squarefree_mul hrk_cop_r.symm).mpr ⟨hsf, hksf⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hr heq
  · intro a ha
    obtain ⟨haI, hasf⟩ := mem_filter.mp ha
    obtain ⟨ha_range, hr_dvd, ha_cop⟩ := mem_filter.mp haI
    obtain ⟨ha1, haU⟩ := mem_Icc.mp ha_range
    let k := a / r
    have hrk : r * k = a := Nat.mul_div_cancel' hr_dvd
    have hasf' : Squarefree (r * k) := hrk.symm ▸ hasf
    have hcop_rk : Nat.Coprime r k := Nat.coprime_of_squarefree_mul hasf'
    have hksf : Squarefree k := fun x hx => hasf x (dvd_trans hx ⟨r, by rw [mul_comm, hrk]⟩)
    have hk_copX : Nat.Coprime k X := ha_cop.of_dvd_left ⟨r, by rw [mul_comm, hrk]⟩
    have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd ha1 hr_dvd) hr
    have hkU : k ≤ U / r := Nat.div_le_div_right haU
    refine ⟨k, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, hkU⟩,
      Nat.coprime_mul_iff_right.mpr ⟨hcop_rk.symm, hk_copX⟩⟩, hksf⟩, hrk⟩
  · intro k hk
    obtain ⟨hkI, _⟩ := mem_filter.mp hk
    obtain ⟨_, hk_cop⟩ := mem_filter.mp hkI
    have hcop_rk : Nat.Coprime r k := (Nat.coprime_mul_iff_right.mp hk_cop).1.symm
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop_rk,
      Nat.totient_mul hcop_rk, Int.cast_mul, Nat.cast_mul]
    ring

theorem gammaUV_main_identity (X U V : ℕ) :
    (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X d) =
      ∑ r ∈ (Icc 1 (min U V)).filter (fun r => Squarefree r ∧ Nat.Coprime r X),
        ((moebius r : ℝ) / ((r : ℝ) * ((r.totient : ℝ) ^ 2))) *
          plain (r * X) (U / r) * plain (r * X) (V / r) := by
  let AU := (Icc 1 U).filter fun a => Nat.Coprime a X
  let BV := (Icc 1 V).filter fun b => Nat.Coprime b X
  have hstep1 : (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X d) =
      ∑ a ∈ AU, ∑ b ∈ BV, (moebius a : ℝ) * (moebius b : ℝ) * ((a * b).totient : ℝ)⁻¹ := by
    calc (∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X d)
        = ∑ z ∈ (Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal,
            smallMu U z.2.1 * smallMu V z.2.2 * localFactor X z.1 := by
          simp_rw [gammaUV_apply, sum_mul]
          rw [sum_sigma]
      _ = ∑ p ∈ Icc 1 U ×ˢ Icc 1 V,
            smallMu U p.1 * smallMu V p.2 * localFactor X (p.1 * p.2) := by
          let R := (Icc 1 U ×ˢ Icc 1 V)
          let D := (Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal
          have hsub : D.image (fun z => z.2) ⊆ R → True := fun _ => trivial
          -- Partition D into inside R and outside R (where smallMu U p.1 * smallMu V p.2 = 0)
          let D_in := D.filter fun z => z.2.1 ≤ U ∧ z.2.2 ≤ V
          have hD_eq : (∑ z ∈ D, smallMu U z.2.1 * smallMu V z.2.2 * localFactor X z.1) =
              ∑ z ∈ D_in, smallMu U z.2.1 * smallMu V z.2.2 * localFactor X z.1 := by
            symm
            apply sum_subset (filter_subset _ _)
            intro z _ hnot
            rw [mem_filter] at hnot
            unfold smallMu
            rw [low_apply, low_apply]
            by_cases h1 : z.2.1 ≤ U
            · have h2 : ¬ z.2.2 ≤ V := fun h2 => hnot ⟨by assumption, h1, h2⟩
              simp [h1, h2]
            · simp [h1]
          rw [hD_eq]
          refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
          · intro z hz
            obtain ⟨hzD, h1, h2⟩ := mem_filter.mp hz
            obtain ⟨hdI, hanti⟩ := mem_sigma.mp hzD
            obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
            have ha0 : 0 < z.2.1 := Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.pos_of_ne_zero hne)
            have hb0 : 0 < z.2.2 := Nat.pos_of_mul_pos_left (hmul.symm ▸ Nat.pos_of_ne_zero hne)
            exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha0, h1⟩, mem_Icc.mpr ⟨hb0, h2⟩⟩
          · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ (h : p₁ = p₂)
            have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
            have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₂).1).2).1
            dsimp at hm₁ hm₂
            subst p₂
            rw [← hm₁, ← hm₂]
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
            smallMu U a * smallMu V b * localFactor X (a * b) := by rw [sum_product]
      _ = ∑ a ∈ AU, ∑ b ∈ BV, (moebius a : ℝ) * (moebius b : ℝ) * ((a * b).totient : ℝ)⁻¹ := by
          simp only [AU, BV, sum_filter]
          refine sum_congr rfl fun a ha => ?_
          have haU : a ≤ U := (mem_Icc.mp ha).2
          by_cases hca : Nat.Coprime a X
          · rw [if_pos hca]
            refine sum_congr rfl fun b hb => ?_
            have hbV : b ≤ V := (mem_Icc.mp hb).2
            unfold smallMu localFactor
            rw [low_apply, low_apply, if_pos haU, if_pos hbV, intCoe_apply, intCoe_apply]
            by_cases hcb : Nat.Coprime b X
            · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hca, hcb⟩), if_pos hcb]
            · rw [if_neg (fun h => hcb (Nat.coprime_mul_iff_left.mp h).2), if_neg hcb, mul_zero]
          · rw [if_neg hca]
            refine sum_eq_zero fun b _ => ?_
            unfold localFactor
            rw [if_neg (fun h => hca (Nat.coprime_mul_iff_left.mp h).1), mul_zero]
  rw [hstep1]
  calc (∑ a ∈ AU, ∑ b ∈ BV, (moebius a : ℝ) * (moebius b : ℝ) * ((a * b).totient : ℝ)⁻¹)
      = ∑ a ∈ AU, ∑ b ∈ BV, ∑ r ∈ Icc 1 (min U V),
          if r ∣ a ∧ r ∣ b then
            ((moebius r : ℝ) / (r : ℝ)) *
              (((moebius a : ℝ) / (a.totient : ℝ)) * ((moebius b : ℝ) / (b.totient : ℝ)))
          else 0 := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        have ha1 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
        have haU : a ≤ U := (mem_Icc.mp (mem_filter.mp ha).1).2
        have hb1 : 0 < b := (mem_Icc.mp (mem_filter.mp hb).1).1
        have hbV : b ≤ V := (mem_Icc.mp (mem_filter.mp hb).1).2
        have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
        rw [inv_totient_mul_moebius ha1 hb1]
        have hset : (Nat.gcd a b).divisors =
            (Icc 1 (min U V)).filter (fun r => r ∣ a ∧ r ∣ b) := by
          ext r
          simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff, le_min_iff]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos (Nat.dvd_gcd h.1.1 h.1.2) hg_pos,
            (Nat.le_of_dvd ha1 h.1.1).trans haU, (Nat.le_of_dvd hb1 h.1.2).trans hbV⟩, h.1⟩,
            fun h => ⟨h.2, hg_pos.ne'⟩⟩
        rw [hset, ← sum_filter]
        calc (moebius a : ℝ) * (moebius b : ℝ) *
                (((a.totient : ℝ)⁻¹ * (b.totient : ℝ)⁻¹) *
                  ∑ r ∈ (Icc 1 (min U V)).filter (fun r => r ∣ a ∧ r ∣ b), (moebius r : ℝ) / (r : ℝ))
            = (∑ r ∈ (Icc 1 (min U V)).filter (fun r => r ∣ a ∧ r ∣ b), (moebius r : ℝ) / (r : ℝ)) *
                (((moebius a : ℝ) / (a.totient : ℝ)) * ((moebius b : ℝ) / (b.totient : ℝ))) := by ring
          _ = _ := by rw [sum_mul]
    _ = ∑ r ∈ Icc 1 (min U V),
          ((moebius r : ℝ) / (r : ℝ)) *
            (∑ a ∈ AU.filter (fun a => r ∣ a), (moebius a : ℝ) / (a.totient : ℝ)) *
            (∑ b ∈ BV.filter (fun b => r ∣ b), (moebius b : ℝ) / (b.totient : ℝ)) := by
        conv_lhs => arg 2; ext a; rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        simp only [sum_filter, sum_mul, mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        split_ifs <;> first | tauto | ring
    _ = ∑ r ∈ (Icc 1 (min U V)).filter (fun r => Squarefree r ∧ Nat.Coprime r X),
          ((moebius r : ℝ) / (r : ℝ)) *
            (∑ a ∈ AU.filter (fun a => r ∣ a), (moebius a : ℝ) / (a.totient : ℝ)) *
            (∑ b ∈ BV.filter (fun b => r ∣ b), (moebius b : ℝ) / (b.totient : ℝ)) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro r hrI hnot
        rw [mem_filter] at hnot
        by_cases hsf : Squarefree r
        · have hnc : ¬ Nat.Coprime r X := fun hc => hnot ⟨hrI, hsf, hc⟩
          have hemp : AU.filter (fun a => r ∣ a) = ∅ := by
            rw [eq_empty_iff_forall_not_mem]
            intro a ha
            obtain ⟨haAU, hra⟩ := mem_filter.mp ha
            exact hnc ((mem_filter.mp haAU).2.of_dvd_left hra)
          simp [hemp]
        · simp [moebius_eq_zero_of_not_squarefree hsf]
    _ = ∑ r ∈ (Icc 1 (min U V)).filter (fun r => Squarefree r ∧ Nat.Coprime r X),
          ((moebius r : ℝ) / ((r : ℝ) * ((r.totient : ℝ) ^ 2))) *
            plain (r * X) (U / r) * plain (r * X) (V / r) := by
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨hrI, hsf, hcop⟩ := mem_filter.mp hr
        have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
        have hAU : AU.filter (fun a => r ∣ a) =
            (Icc 1 U).filter (fun a => r ∣ a ∧ Nat.Coprime a X) := by
          ext a; simp only [AU, mem_filter]; tauto
        have hBV : BV.filter (fun b => r ∣ b) =
            (Icc 1 V).filter (fun b => r ∣ b ∧ Nat.Coprime b X) := by
          ext b; simp only [BV, mem_filter]; tauto
        rw [hAU, hBV, multiple_plain_factor X U r hr1 hsf hcop,
          multiple_plain_factor X V r hr1 hsf hcop]
        have hmu_sq : (moebius r : ℝ) ^ 2 = 1 := by
          have hsq_int : (moebius r) ^ 2 = 1 := by
            rw [moebius_sq]
            simp [hsf]
          exact_mod_cast hsq_int
        have hmu_cube : (moebius r : ℝ) * (moebius r : ℝ) * (moebius r : ℝ) = (moebius r : ℝ) := by
          calc (moebius r : ℝ) * (moebius r : ℝ) * (moebius r : ℝ)
              = (moebius r : ℝ) ^ 2 * (moebius r : ℝ) := by ring
            _ = (moebius r : ℝ) := by rw [hmu_sq, one_mul]
        calc ((moebius r : ℝ) / (r : ℝ)) *
                (((moebius r : ℝ) / (r.totient : ℝ)) * plain (r * X) (U / r)) *
                (((moebius r : ℝ) / (r.totient : ℝ)) * plain (r * X) (V / r))
            = (((moebius r : ℝ) * (moebius r : ℝ) * (moebius r : ℝ)) /
                ((r : ℝ) * ((r.totient : ℝ) ^ 2))) *
                plain (r * X) (U / r) * plain (r * X) (V / r) := by ring
          _ = ((moebius r : ℝ) / ((r : ℝ) * ((r.totient : ℝ) ^ 2))) *
                plain (r * X) (U / r) * plain (r * X) (V / r) := by rw [hmu_cube]

theorem plain_trivial_bound {X : ℕ} (hl : 1 ≤ Real.log X) (m : ℕ) {u : ℕ} (hu : u ≤ X) :
    |plain m u| ≤ 6 * (Real.log X) ^ 2 := by
  unfold plain
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ b ∈ (Icc 1 u).filter (fun b => Nat.Coprime b m), |(moebius b : ℝ) / (b.totient : ℝ)|)
      ≤ ∑ b ∈ (Icc 1 u).filter (fun b => Nat.Coprime b m), (b.totient : ℝ)⁻¹ := by
        refine sum_le_sum fun b hb => ?_
        have hb1 : 0 < b := (mem_Icc.mp (mem_filter.mp hb).1).1
        have hbt_pos : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb1
        have hmu : |(moebius b : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [abs_div, abs_of_pos hbt_pos, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hbt_pos.le) hmu
    _ ≤ ∑ b ∈ Icc 1 u, (b.totient : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ 6 * (Real.log X) ^ 2 := BVArithmetic.totient_sum hl hu

theorem inv_r_totient_sq_le {X r : ℕ} (hl : 1 ≤ Real.log X) (hr1 : 1 ≤ r) (hrX : r ≤ X) :
    1 / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) ≤ 9 * (Real.log X) ^ 2 / (r : ℝ) ^ 3 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrec := BVArithmetic.reciprocal hl hr1 hrX
  have hsq : ((r.totient : ℝ)⁻¹) ^ 2 ≤ (3 * Real.log X * (r : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrec 2
  calc 1 / ((r : ℝ) * ((r.totient : ℝ) ^ 2))
      = (r : ℝ)⁻¹ * ((r.totient : ℝ)⁻¹) ^ 2 := by field_simp
    _ ≤ (r : ℝ)⁻¹ * (3 * Real.log X * (r : ℝ)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 9 * (Real.log X) ^ 2 / (r : ℝ) ^ 3 := by field_simp [hr_pos.ne']; ring

theorem gammaUV_main_decay {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ U V : ℕ, root X (1 / 6) ≤ (U : ℝ) → U ≤ X →
        root X (1 / 6) ≤ (V : ℝ) → V ≤ X →
        |∑ d ∈ Icc 1 (U * V), gammaUV U V d * localFactor X d| ≤
          K / (Real.log X) ^ (A + 2) := by
  obtain ⟨M, hM0, hM⟩ := OrdinaryUniform.uniform PerronDecay.ordinary_decay ha
  refine ⟨18 * M ^ 2 + 1296 + 1, by positivity, ?_⟩
  have hrpow4 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hM, absorb A, margin (A + 8) (1 / 12) (by norm_num), hrpow4]
    with X hplain hx hmarg hr4 U V hUlo hUhi hVlo hVhi
  obtain ⟨h9, hl, _⟩ := hx
  have hp : 0 < Real.log X := by linarith
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let R0 := ⌊(Real.log X) ^ (A + 8)⌋₊
  have hR0_pos : 1 ≤ R0 := Nat.le_floor (by simpa using Real.one_le_rpow hl (by linarith))
  have hR0_le : (R0 : ℝ) ≤ (Real.log X) ^ (A + 8) := Nat.floor_le (by positivity)
  have hR0_gt : (Real.log X) ^ (A + 8) ≤ 2 * (R0 : ℝ) := by
    have hlt : (Real.log X) ^ (A + 8) < (R0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ R0 := by exact_mod_cast hR0_pos
    linarith
  rw [gammaUV_main_identity X U V]
  let S := (Icc 1 (min U V)).filter (fun r => Squarefree r ∧ Nat.Coprime r X)
  let S_low := S.filter (fun r => r ≤ R0)
  let S_high := S.filter (fun r => ¬ r ≤ R0)
  let term (r : ℕ) : ℝ :=
    ((moebius r : ℝ) / ((r : ℝ) * ((r.totient : ℝ) ^ 2))) *
      plain (r * X) (U / r) * plain (r * X) (V / r)
  have hpart : (∑ r ∈ S, term r) = (∑ r ∈ S_low, term r) + (∑ r ∈ S_high, term r) :=
    (sum_filter_add_sum_filter_not S (fun r => r ≤ R0) term).symm
  rw [hpart]
  have hlow : |∑ r ∈ S_low, term r| ≤ 18 * M ^ 2 / (Real.log X) ^ (A + 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm_low : ∀ r ∈ S_low, |term r| ≤
        (9 * M ^ 2 / (Real.log X) ^ (2 * A + 4)) * (1 / (r : ℝ) ^ 2) := by
      intro r hr
      obtain ⟨hrS, hrR0⟩ := mem_filter.mp hr
      obtain ⟨hrI, _, _⟩ := mem_filter.mp hrS
      obtain ⟨hr1, hrmin⟩ := mem_Icc.mp hrI
      have hrX : r ≤ X := hrmin.trans ((min_le_left U V).trans hUhi)
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hr_half : (r : ℝ) ≤ root X (1 / 12) / 2 :=
        ((show (r : ℝ) ≤ R0 by exact_mod_cast hrR0).trans hR0_le).trans hmarg
      have hroot_split : root X (1 / 6) = root X (1 / 12) * root X (1 / 12) := by
        unfold root
        rw [← Real.rpow_add hX_pos]
        norm_num
      have hdiv_lo : ∀ W : ℕ, root X (1 / 6) ≤ (W : ℝ) → root X (1 / 12) ≤ ((W / r : ℕ) : ℝ) := by
        intro W hW
        have h2r : 2 * root X (1 / 12) ≤ (W : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hr_pos]
          calc 2 * root X (1 / 12) * (r : ℝ)
              ≤ 2 * root X (1 / 12) * (root X (1 / 12) / 2) :=
                mul_le_mul_of_nonneg_left hr_half (by unfold root; positivity)
            _ = root X (1 / 6) := by rw [hroot_split]; ring
            _ ≤ (W : ℝ) := hW
        have hfl : (W : ℝ) / (r : ℝ) < ((W / r : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hr_pos]
          have hnat : W < (W / r + 1) * r := by
            rw [add_mul, one_mul]
            exact Nat.lt_div_mul_add (show 0 < r from hr1)
          exact_mod_cast hnat
        have h4 : (4 : ℝ) ≤ root X (1 / 12) := hr4
        linarith
      have hm_pos : 0 < r * X := Nat.mul_pos hr1 (by omega)
      have hm_hi : r * X ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right X hrX
      have hpU := hplain (r * X) (U / r) hm_pos hm_hi (hdiv_lo U hUlo)
        ((Nat.div_le_self U r).trans hUhi)
      have hpV := hplain (r * X) (V / r) hm_pos hm_hi (hdiv_lo V hVlo)
        ((Nat.div_le_self V r).trans hVhi)
      have hmu : |(moebius r : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hinv := inv_r_totient_sq_le hl hr1 hrX
      have hr1_real : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hinv2 : 1 / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) ≤
          9 * (Real.log X) ^ 2 * (1 / (r : ℝ) ^ 2) := by
        refine hinv.trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hr2_le_r3 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1_real (by decide)
        exact mul_le_mul_of_nonneg_left hr2_le_r3 (by positivity)
      dsimp [term]
      have hrt_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * (r.totient : ℝ) ^ 2)]
      have hcoeff : |(moebius r : ℝ)| / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) ≤
          9 * (Real.log X) ^ 2 * (1 / (r : ℝ) ^ 2) := by
        calc |(moebius r : ℝ)| / ((r : ℝ) * ((r.totient : ℝ) ^ 2))
            ≤ 1 / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_right hmu (by positivity)
          _ ≤ 9 * (Real.log X) ^ 2 * (1 / (r : ℝ) ^ 2) := hinv2
      calc |(moebius r : ℝ)| / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) *
              |plain (r * X) (U / r)| * |plain (r * X) (V / r)|
          ≤ (9 * (Real.log X) ^ 2 * (1 / (r : ℝ) ^ 2)) *
              (M / (Real.log X) ^ (A + 3)) * (M / (Real.log X) ^ (A + 3)) := by
            have h12 := mul_le_mul hcoeff hpU (abs_nonneg _) (by positivity)
            exact mul_le_mul h12 hpV (abs_nonneg _) (by positivity)
        _ = (9 * M ^ 2 / (Real.log X) ^ (2 * A + 4)) * (1 / (r : ℝ) ^ 2) := by
            have hpow : (Real.log X) ^ (A + 3) * (Real.log X) ^ (A + 3) =
                (Real.log X) ^ (2 * A + 4) * (Real.log X) ^ 2 := by
              rw [← Real.rpow_add hp, ← Real.rpow_two, ← Real.rpow_add hp]
              congr 1; ring
            have hLA3 := Real.rpow_pos_of_pos hp (A + 3)
            have hL2A4 := Real.rpow_pos_of_pos hp (2 * A + 4)
            field_simp [hp.ne', hLA3.ne', hL2A4.ne', hr_pos.ne']
            linear_combination -9 * M ^ 2 * (r : ℝ) ^ 2 * hpow
    have hsubX : S_low ⊆ Icc 1 X := by
      intro r hr
      obtain ⟨hrI, _⟩ := mem_filter.mp (mem_filter.mp hr).1
      exact mem_Icc.mpr ⟨(mem_Icc.mp hrI).1, (mem_Icc.mp hrI).2.trans ((min_le_left U V).trans hUhi)⟩
    calc (∑ r ∈ S_low, |term r|)
        ≤ ∑ r ∈ S_low, (9 * M ^ 2 / (Real.log X) ^ (2 * A + 4)) * (1 / (r : ℝ) ^ 2) :=
          sum_le_sum hterm_low
      _ ≤ ∑ r ∈ Icc 1 X, (9 * M ^ 2 / (Real.log X) ^ (2 * A + 4)) * (1 / (r : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ => by positivity
      _ ≤ (9 * M ^ 2 / (Real.log X) ^ (2 * A + 4)) * 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (RootReciprocal.total X) (by positivity)
      _ = 18 * M ^ 2 / (Real.log X) ^ (2 * A + 4) := by ring
      _ ≤ 18 * M ^ 2 / (Real.log X) ^ (A + 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp _)
            (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have hhigh : |∑ r ∈ S_high, term r| ≤ 1296 / (Real.log X) ^ (A + 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hR0_rpos : (0 : ℝ) < R0 := by exact_mod_cast hR0_pos
    have hterm_high : ∀ r ∈ S_high, |term r| ≤
        (324 * (Real.log X) ^ 6 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2) := by
      intro r hr
      obtain ⟨hrS, hrgt⟩ := mem_filter.mp hr
      obtain ⟨hrI, _, _⟩ := mem_filter.mp hrS
      obtain ⟨hr1, hrmin⟩ := mem_Icc.mp hrI
      have hrX : r ≤ X := hrmin.trans ((min_le_left U V).trans hUhi)
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hR0_le_r : (R0 : ℝ) ≤ r := by exact_mod_cast (show R0 ≤ r by omega)
      have hpU := plain_trivial_bound hl (r * X) ((Nat.div_le_self U r).trans hUhi)
      have hpV := plain_trivial_bound hl (r * X) ((Nat.div_le_self V r).trans hVhi)
      have hmu : |(moebius r : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hinv := inv_r_totient_sq_le hl hr1 hrX
      have hinv_R0 : 1 / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) ≤
          (9 * (Real.log X) ^ 2 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2) := by
        refine hinv.trans ?_
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (R0 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := by
          calc (R0 : ℝ) * (r : ℝ) ^ 2 ≤ (r : ℝ) * (r : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hR0_le_r (sq_nonneg _)
            _ = (r : ℝ) ^ 3 := by ring
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      dsimp [term]
      have hrt_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (r : ℝ) * (r.totient : ℝ) ^ 2)]
      have hcoeff : |(moebius r : ℝ)| / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) ≤
          (9 * (Real.log X) ^ 2 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2) :=
        (div_le_div_of_nonneg_right hmu (by positivity)).trans hinv_R0
      calc |(moebius r : ℝ)| / ((r : ℝ) * ((r.totient : ℝ) ^ 2)) *
              |plain (r * X) (U / r)| * |plain (r * X) (V / r)|
          ≤ ((9 * (Real.log X) ^ 2 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2)) *
              (6 * (Real.log X) ^ 2) * (6 * (Real.log X) ^ 2) := by
            have h12 := mul_le_mul hcoeff hpU (abs_nonneg _) (by positivity)
            exact mul_le_mul h12 hpV (abs_nonneg _) (by positivity)
        _ = (324 * (Real.log X) ^ 6 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2) := by ring
    have hsubX : S_high ⊆ Icc 1 X := by
      intro r hr
      obtain ⟨hrI, _⟩ := mem_filter.mp (mem_filter.mp hr).1
      exact mem_Icc.mpr ⟨(mem_Icc.mp hrI).1, (mem_Icc.mp hrI).2.trans ((min_le_left U V).trans hUhi)⟩
    calc (∑ r ∈ S_high, |term r|)
        ≤ ∑ r ∈ S_high, (324 * (Real.log X) ^ 6 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2) :=
          sum_le_sum hterm_high
      _ ≤ ∑ r ∈ Icc 1 X, (324 * (Real.log X) ^ 6 / (R0 : ℝ)) * (1 / (r : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ => by positivity
      _ ≤ (324 * (Real.log X) ^ 6 / (R0 : ℝ)) * 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (RootReciprocal.total X) (by positivity)
      _ = 1296 * (Real.log X) ^ 6 / (2 * (R0 : ℝ)) := by field_simp [hR0_rpos.ne']; ring
      _ ≤ 1296 * (Real.log X) ^ 6 / (Real.log X) ^ (A + 8) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp _) hR0_gt
      _ = 1296 / (Real.log X) ^ (A + 2) := by
          have hpow : (Real.log X) ^ (A + 8) = (Real.log X) ^ (A + 2) * (Real.log X) ^ 6 := by
            rw [show A + 8 = (A + 2) + ((6 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_add hp, Real.rpow_natCast]
          rw [hpow]
          have hLA2 := Real.rpow_pos_of_pos hp (A + 2)
          field_simp [hp.ne', hLA2.ne']; ring
  calc |(∑ r ∈ S_low, term r) + (∑ r ∈ S_high, term r)|
      ≤ |∑ r ∈ S_low, term r| + |∑ r ∈ S_high, term r| := abs_add_le _ _
    _ ≤ 18 * M ^ 2 / (Real.log X) ^ (A + 2) + 1296 / (Real.log X) ^ (A + 2) :=
        add_le_add hlow hhigh
    _ ≤ (18 * M ^ 2 + 1296 + 1) / (Real.log X) ^ (A + 2) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Unconditional Vaughan Type-I self-annihilation at `e = 1` for both symmetric
    and asymmetric `(U, V)` cutoffs (`Paper 7`, Theorems 1.3(iii) & 1.4(iv)). -/
theorem vaughan_typeI_annihilation {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      ∀ U V : ℕ, root X (1 / 6) ≤ (U : ℝ) → root X (1 / 6) ≤ (V : ℝ) →
        ((U * V : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 16) →
        |T_I X U V| ≤ K * scale X A := by
  obtain ⟨B, hB0, hBV⟩ := OddProgressions.odd_family_bv (b := 2 * A + 8) (by linarith)
  obtain ⟨Km, hKm0, hmain⟩ := gammaUV_main_decay ha
  refine ⟨Km + √(120 * B) + 2, by positivity, ?_⟩
  filter_upwards [hBV, hmain, absorb (A + 1), absorb A]
    with X hbv hm hx1 hx he U V hUlo hVlo hUV
  obtain ⟨h9, hl, hcost1⟩ := hx1
  have hp : 0 < Real.log X := by linarith
  let Q := U * V
  have hQ_sqrt : (Q : ℝ) ≤ Real.sqrt X :=
    hUV.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
  have hQ_nsqrt : Q ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    have hsq := mul_le_mul hQ_sqrt hQ_sqrt (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hQX : Q ≤ X := hQ_nsqrt.trans (Nat.sqrt_le_self X)
  have hU_pos : 1 ≤ U := by
    have h1 : (1 : ℝ) ≤ root X (1 / 6) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    exact_mod_cast (h1.trans hUlo)
  have hV_pos : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ root X (1 / 6) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    exact_mod_cast (h1.trans hVlo)
  have hUX : U ≤ X := (Nat.le_mul_of_pos_right U hV_pos).trans hQX
  have hVX : V ≤ X := (Nat.le_mul_of_pos_left V hU_pos).trans hQX
  rw [T_I_fubini]
  have hsplit : (∑ d ∈ Icc 1 Q, gammaUV U V d * weightedProg X d) =
      logMainTerm X * (∑ d ∈ Icc 1 Q, gammaUV U V d * localFactor X d) +
      (∑ d ∈ Icc 1 Q, gammaUV U V d * (weightedProg X d - logMainTerm X * localFactor X d)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [hsplit]
  have hterm_main : |logMainTerm X * (∑ d ∈ Icc 1 Q, gammaUV U V d * localFactor X d)| ≤
      Km * scale X A := by
    obtain ⟨hM0, hMhi⟩ := logMainTerm_bounds X
    rw [abs_mul, abs_of_nonneg hM0]
    calc logMainTerm X * |∑ d ∈ Icc 1 Q, gammaUV U V d * localFactor X d|
        ≤ ((X : ℝ) * Real.log X) * (Km / (Real.log X) ^ (A + 2)) :=
          mul_le_mul hMhi (hm U V hUlo hUX hVlo hVX) (abs_nonneg _) (by positivity)
      _ ≤ ((X : ℝ) * Real.log X) * (Km / (Real.log X) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hKm0.le (Real.rpow_pos_of_pos hp _)
              (Real.rpow_le_rpow_of_exponent_le hl (by linarith)))
            (by positivity)
      _ = Km * scale X A := by
          unfold scale
          rw [Real.rpow_add hp, Real.rpow_one]
          have hLA := Real.rpow_pos_of_pos hp A
          field_simp [hp.ne', hLA.ne']; ring
  have hterm_err : |∑ d ∈ Icc 1 Q, gammaUV U V d *
      (weightedProg X d - logMainTerm X * localFactor X d)| ≤
      (√(120 * B) + 2) * scale X A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ d ∈ Icc 1 Q,
        |gammaUV U V d * (weightedProg X d - logMainTerm X * localFactor X d)| ≤
          Real.log X * (tau d * minProgErr X d) + (Real.log X) ^ 2 * tau d := by
      intro d hd
      obtain ⟨hd1, hdQ⟩ := mem_Icc.mp hd
      rw [abs_mul]
      have h1 := gammaUV_abs_le_tau U V d
      have h2 := weightedProg_approx he hl hd1 (hdQ.trans hQX)
      calc |gammaUV U V d| * |weightedProg X d - logMainTerm X * localFactor X d|
          ≤ tau d * (Real.log X * minProgErr X d + (Real.log X) ^ 2) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by unfold tau; positivity)
        _ = Real.log X * (tau d * minProgErr X d) + (Real.log X) ^ 2 * tau d := by ring
    apply (sum_le_sum hpt).trans
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have herr1 : Real.log X * (∑ d ∈ Icc 1 Q, tau d * minProgErr X d) ≤
        √(120 * B) * scale X A := by
      have hbv_Q : (∑ d ∈ Icc 1 Q, oddFamily X d) ≤ B * scale X (2 * A + 8) := by
        rw [show 2 * A + 8 + 8 = 2 * A + 16 by ring] at hbv
        exact hbv Q hUV
      have hcs := tau_minProgErr_cauchy hl hQX
      have hsum_nn : 0 ≤ ∑ d ∈ Icc 1 Q, tau d * minProgErr X d :=
        sum_nonneg fun d _ => mul_nonneg (by unfold tau; positivity) (minProgErr_nonneg hl d)
      have hsq_le : (Real.log X * ∑ d ∈ Icc 1 Q, tau d * minProgErr X d) ^ 2 ≤
          (√(120 * B) * scale X A) ^ 2 := by
        calc (Real.log X * ∑ d ∈ Icc 1 Q, tau d * minProgErr X d) ^ 2
            = (Real.log X) ^ 2 * (∑ d ∈ Icc 1 Q, tau d * minProgErr X d) ^ 2 := by ring
          _ ≤ (Real.log X) ^ 2 * (120 * (X : ℝ) * (Real.log X) ^ 5 * ∑ d ∈ Icc 1 Q, oddFamily X d) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ ≤ (Real.log X) ^ 2 * (120 * (X : ℝ) * (Real.log X) ^ 5 * (B * scale X (2 * A + 8))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbv_Q (by positivity)) (sq_nonneg _)
          _ ≤ (√(120 * B) * scale X A) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              unfold scale
              have hpow : (Real.log X) ^ (2 * A + 8) =
                  ((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 7 * Real.log X := by
                rw [← Real.rpow_two, ← Real.rpow_mul hp.le, mul_comm A 2,
                  show 2 * A + 8 = 2 * A + ((7 : ℕ) : ℝ) + 1 by push_cast; ring,
                  Real.rpow_add hp, Real.rpow_one, Real.rpow_add hp, Real.rpow_natCast]
              have hLA := Real.rpow_pos_of_pos hp A
              have hL2A8 := Real.rpow_pos_of_pos hp (2 * A + 8)
              have hge1 : 1 ≤ Real.log X := hl
              have hstep : 120 * B * (X : ℝ) ^ 2 * (Real.log X) ^ 7 / (Real.log X) ^ (2 * A + 8) ≤
                  120 * B * ((X : ℝ) / (Real.log X) ^ A) ^ 2 := by
                rw [hpow, div_pow]
                have hcancel : 120 * B * (X : ℝ) ^ 2 * (Real.log X) ^ 7 /
                    (((Real.log X) ^ A) ^ 2 * (Real.log X) ^ 7 * Real.log X) =
                    (120 * B * ((X : ℝ) ^ 2 / ((Real.log X) ^ A) ^ 2)) / Real.log X := by
                  field_simp [hp.ne', hLA.ne']; ring
                rw [hcancel]
                exact div_le_self (by positivity) hl
              calc (Real.log X) ^ 2 * (120 * (X : ℝ) * (Real.log X) ^ 5 *
                      (B * ((X : ℝ) / (Real.log X) ^ (2 * A + 8))))
                  = 120 * B * (X : ℝ) ^ 2 * (Real.log X) ^ 7 / (Real.log X) ^ (2 * A + 8) := by
                    field_simp [hL2A8.ne']; ring
                _ ≤ 120 * B * ((X : ℝ) / (Real.log X) ^ A) ^ 2 := hstep
      have hrhs_nn : 0 ≤ √(120 * B) * scale X A := by unfold scale; positivity
      rw [← Real.sqrt_sq (mul_nonneg hp.le hsum_nn), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_le
    have herr2 : (Real.log X) ^ 2 * (∑ d ∈ Icc 1 Q, tau d) ≤ 2 * scale X A := by
      have hHQ : H Q ≤ 2 * Real.log X :=
        (hmono hQX).trans (by unfold H; linarith)
      calc (Real.log X) ^ 2 * (∑ d ∈ Icc 1 Q, tau d)
          ≤ (Real.log X) ^ 2 * ((Q : ℝ) * H Q) :=
            mul_le_mul_of_nonneg_left (VaughanDivisors.first Q) (sq_nonneg _)
        _ ≤ (Real.log X) ^ 2 * ((Nat.sqrt X : ℝ) * (2 * Real.log X)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by exact_mod_cast hQ_nsqrt) hHQ (hpos Q) (Nat.cast_nonneg _))
              (sq_nonneg _)
        _ = 2 * ((Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * Real.log X) := by ring
        _ ≤ 32 * ((Nat.sqrt X : ℝ) * (Real.log X) ^ 2 * Real.log X) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 2 * (minorCost X * Real.log X) := by unfold minorCost; ring
        _ ≤ 2 * (scale X (A + 1) * Real.log X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost1 hp.le) (by norm_num)
        _ = 2 * scale X A := by
            unfold scale
            rw [Real.rpow_add hp, Real.rpow_one]
            have hLA := Real.rpow_pos_of_pos hp A
            field_simp [hp.ne', hLA.ne']; ring
    exact (add_le_add herr1 herr2).trans_eq (by ring)
  calc |logMainTerm X * (∑ d ∈ Icc 1 Q, gammaUV U V d * localFactor X d) +
          (∑ d ∈ Icc 1 Q, gammaUV U V d * (weightedProg X d - logMainTerm X * localFactor X d))|
      ≤ |logMainTerm X * (∑ d ∈ Icc 1 Q, gammaUV U V d * localFactor X d)| +
          |∑ d ∈ Icc 1 Q, gammaUV U V d * (weightedProg X d - logMainTerm X * localFactor X d)| :=
        abs_add_le _ _
    _ ≤ Km * scale X A + (√(120 * B) + 2) * scale X A := add_le_add hterm_main hterm_err
    _ = (Km + √(120 * B) + 2) * scale X A := by ring

def vaughanCut (X : ℕ) (A : ℝ) : ℕ :=
  ⌊(X : ℝ) ^ (1 / 4 : ℝ) / (Real.log X) ^ (A + 20)⌋₊

/-- Complete unconditional proof of Paper 7, Theorem 1.3(iii) in ZFC
    (`B_2 := 2A + 40`, `U := ⌊X^(1/4) (log X)^(-B_2/2)⌋_+`):
    1. `|T_small(X; U, U)| ≤ 2 * X^(1/4) * (log X)^2`,
    2. `|T_I(X; U, U)| ≤ K * X / (log X)^A`,
    3. `|S_{2,1}^{stat}(X) - T_{II}(X; U, U)| ≤ K * X / (log X)^A`. -/
theorem theorem13iii_unconditional {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, Even X →
      let U := vaughanCut X A
      |T_small X U U| ≤ 2 * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log X) ^ 2 ∧
      |T_I X U U| ≤ K * scale X A ∧
      |S2 X 1 (X - 2) - T_II X U U| ≤ K * scale X A := by
  obtain ⟨K₁, hK₁, hTI⟩ := vaughan_typeI_annihilation ha
  refine ⟨K₁ + 1, by positivity, ?_⟩
  have h12_ge2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  filter_upwards [hTI, absorb A, margin (A + 20) (1 / 12) (by norm_num), h12_ge2]
    with X hI hx hmarg hr4 he
  obtain ⟨h9, hl, hcost⟩ := hx
  have hp : 0 < Real.log X := by linarith
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let U := vaughanCut X A
  have hU_le : (U : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) / (Real.log X) ^ (A + 20) :=
    Nat.floor_le (by positivity)
  have hU_quarter : (U : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    hU_le.trans (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))
  have hU_lo : root X (1 / 6) ≤ (U : ℝ) := by
    have hdiv_ge : 2 * root X (1 / 6) ≤ (X : ℝ) ^ (1 / 4 : ℝ) / (Real.log X) ^ (A + 20) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
      calc 2 * root X (1 / 6) * (Real.log X) ^ (A + 20)
          ≤ 2 * root X (1 / 6) * (root X (1 / 12) / 2) :=
            mul_le_mul_of_nonneg_left hmarg (by unfold root; positivity)
        _ = (X : ℝ) ^ (1 / 4 : ℝ) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ (1 / 6 : ℝ) * ((X : ℝ) ^ (1 / 12 : ℝ) / 2) =
              (X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 / 12 : ℝ) by ring,
              ← Real.rpow_add hX_pos]
            norm_num
    have hfl : (X : ℝ) ^ (1 / 4 : ℝ) / (Real.log X) ^ (A + 20) < (U : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hge1 : 1 ≤ root X (1 / 6) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    linarith
  have hUU_hi : ((U * U : ℕ) : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 16) := by
    push_cast
    calc (U : ℝ) * (U : ℝ)
        ≤ ((X : ℝ) ^ (1 / 4 : ℝ) / (Real.log X) ^ (A + 20)) ^ 2 := by
          rw [← sq]
          exact pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le 2
      _ = Real.sqrt X / (Real.log X) ^ (2 * A + 40) := by
          rw [div_pow, ← Real.rpow_two, ← Real.rpow_mul hX_pos.le,
            ← Real.rpow_two, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow]
          congr 1 <;> ring
      _ ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 16) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hp _)
            (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have h1 : |T_small X U U| ≤ 2 * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log X) ^ 2 :=
    (T_small_symm_bound X U).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_quarter (by norm_num)) (sq_nonneg _))
  have h2_raw : |T_I X U U| ≤ K₁ * scale X A := hI he U U hU_lo hU_lo hUU_hi
  have hs_nn : 0 ≤ scale X A := by unfold scale; positivity
  have h2 : |T_I X U U| ≤ (K₁ + 1) * scale X A :=
    h2_raw.trans (mul_le_mul_of_nonneg_right (by linarith) hs_nn)
  have hsmall_scale : |T_small X U U| ≤ scale X A := by
    refine h1.trans (le_trans ?_ hcost)
    unfold minorCost
    have hq_le_sqrt : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Nat.sqrt X : ℝ) := by
      have hns : (X : ℝ) ^ (1 / 2 : ℝ) < (Nat.sqrt X : ℝ) + 1 := by
        have hlt : X < (Nat.sqrt X + 1) ^ 2 := Nat.lt_succ_sqrt' X
        have hlt_r : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt_sqrt (Nat.cast_nonneg X) hlt_r).trans_eq
          (Real.sqrt_sq (by positivity))
      have h4_le : 4 * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        calc 4 * (X : ℝ) ^ (1 / 4 : ℝ)
            ≤ (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hr4 (by positivity)
          _ = (X : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
      have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 : |S2 X 1 (X - 2) - T_II X U U| ≤ (K₁ + 1) * scale X A := by
    have hdiff : S2 X 1 (X - 2) - T_II X U U = T_I X U U + T_small X U U := by
      rw [S2_one_split X U U]; ring
    rw [hdiff, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add h2_raw hsmall_scale)
  exact ⟨h1, h2, h3⟩

end

#print axioms muSmall_symm
#print axioms gammaUV_apply
#print axioms gammaUV_support
#print axioms gammaUV_abs_le_tau
#print axioms af_vaughan_mu
#print axioms vaughan_mu_identity
#print axioms S2_one_eq
#print axioms S2_one_split
#print axioms low_branch_bound
#print axioms T_small_bound
#print axioms T_small_symm_bound
#print axioms logMainTerm_bounds
#print axioms T_I_fubini
#print axioms abel_reflected_log
#print axioms minProgErr_nonneg
#print axioms trivial_prefix_err
#print axioms weightedProg_approx
#print axioms tau_sq_over_d_sum
#print axioms tau_minProgErr_cauchy
#print axioms totient_mul_gcd_eq
#print axioms totient_over_self_eq_moebius_sum
#print axioms inv_totient_mul_moebius
#print axioms multiple_plain_factor
#print axioms gammaUV_main_identity
#print axioms plain_trivial_bound
#print axioms inv_r_totient_sq_le
#print axioms gammaUV_main_decay
#print axioms vaughan_typeI_annihilation
#print axioms theorem13iii_unconditional
end GoldbachZfcReduction.Paper7VaughanMu
