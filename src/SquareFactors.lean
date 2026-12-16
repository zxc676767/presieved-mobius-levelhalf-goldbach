import Paper7Progressions
import Mathlib.Data.Nat.Factorization.PrimePow

/- Paper 7, thm:sqful (i), and the square-divisor inclusion-exclusion in (ii). -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareFactors
noncomputable section
open Finset ArithmeticFunction

def rad (s : ℕ) := ∏ p ∈ s.primeFactors, p

theorem factors_rad (s : ℕ) : (rad s).primeFactors = s.primeFactors :=
  Nat.primeFactors_prod fun _ h => (Nat.mem_primeFactors.mp h).1

theorem radical_formula {s d : ℕ} (hs : 1 < s) (hd : Squarefree d) (hc : Nat.Coprime d s) :
    -(∑ r ∈ (rad s).divisors, (moebius (r*d) : ℝ) * Real.log (r*d : ℕ)) =
      (moebius d : ℝ) * vonMangoldt (rad s) := by
  have h1 : 1 < rad s := by
    rw [← Nat.nonempty_primeFactors, factors_rad, Nat.nonempty_primeFactors]
    exact hs
  exact radical_collapse_identity h1 (Nat.pos_of_ne_zero hd.ne_zero)
    (hc.symm.of_dvd_left (Nat.prod_primeFactors_dvd s)).symm

theorem two_prime_factors {s d : ℕ} (hs : 1 < s) (hd : Squarefree d) (hc : Nat.Coprime d s)
    (hw : 2 ≤ s.primeFactors.card) :
    -(∑ r ∈ (rad s).divisors, (moebius (r*d) : ℝ) * Real.log (r*d : ℕ)) = 0 := by
  have hn : ¬ IsPrimePow (rad s) := by
    rw [isPrimePow_iff_card_primeFactors_eq_one, factors_rad]
    omega
  rw [radical_formula hs hd hc, vonMangoldt_eq_zero_iff.mpr hn, mul_zero]

theorem one_prime_factor {p k d : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : Squarefree d)
    (hc : Nat.Coprime d (p^k)) :
    -(∑ r ∈ (rad (p^k)).divisors, (moebius (r*d) : ℝ) * Real.log (r*d : ℕ)) =
      (moebius d : ℝ) * Real.log p := by
  have h : 1 < p^k := hp.one_lt.trans_le (Nat.le_self_pow hk.ne' p)
  rw [radical_formula h hd hc,rad,Nat.primeFactors_prime_pow hk.ne' hp,
    prod_singleton,vonMangoldt_apply_prime hp]

theorem square_lcm {a b m : ℕ} (hm : 0 < m) (ha : a^2 ∣ m) (hb : b^2 ∣ m) :
    (Nat.lcm a b)^2 ∣ m := by
  have ha0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_pow_dvd (by decide) ha) hm).ne'
  have hb0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_pow_dvd (by decide) hb) hm).ne'
  have ha' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha0) hm.ne').mpr ha
  have hb' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb0) hm.ne').mpr hb
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.lcm_ne_zero ha0 hb0)) hm.ne',
    Nat.factorization_pow,Nat.factorization_lcm ha0 hb0]
  rw [Nat.factorization_pow] at ha' hb'
  intro p
  specialize ha' p
  specialize hb' p
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.sup_apply] at ha' hb' ⊢
  rcases le_total (a.factorization p) (b.factorization p) with h|h
  · rwa [sup_eq_right.mpr h]
  · rwa [sup_eq_left.mpr h]

def squareRoots (m : ℕ) := m.divisors.filter (fun a => a^2 ∣ m)

theorem roots_iff {m a : ℕ} (hm : 0 < m) :
    a ∈ squareRoots m ↔ a^2 ∣ m := by
  rw [squareRoots,mem_filter,Nat.mem_divisors]
  exact ⟨fun h => h.2,fun h => ⟨⟨Nat.dvd_of_pow_dvd (by decide) h,hm.ne'⟩,h⟩⟩

theorem roots_principal {m : ℕ} (hm : 0 < m) :
    ∃ b : ℕ, 0 < b ∧ squareRoots m = b.divisors ∧ (Squarefree m ↔ b = 1) := by
  let D := squareRoots m
  have h1 : 1 ∈ D := (roots_iff hm).mpr (by simp)
  have hne : D.Nonempty := ⟨1,h1⟩
  let b := D.max' hne
  have hb : b ∈ D := D.max'_mem hne
  have hb2 := (roots_iff hm).mp hb
  have hp : 0 < b := D.le_max' 1 h1
  have he : squareRoots m = b.divisors := by
    ext a
    rw [roots_iff hm,Nat.mem_divisors]
    constructor
    · intro ha
      have hl := square_lcm hm ha hb2
      have hu : Nat.lcm a b ≤ b := D.le_max' _ ((roots_iff hm).mpr hl)
      have hpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_pow_dvd (by decide) hl) hm
      have eq := le_antisymm hu (Nat.le_of_dvd hpos (Nat.dvd_lcm_right a b))
      exact ⟨eq ▸ Nat.dvd_lcm_left a b,hp.ne'⟩
    · exact fun h => dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr h.1) hb2
  refine ⟨b,hp,he,?_⟩
  constructor
  · intro hs
    have hu := hs b (by simpa [pow_two] using hb2)
    exact Nat.isUnit_iff.mp hu
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hpr hd
    have hx := (roots_iff hm).mpr (show p^2 ∣ m by simpa [pow_two] using hd)
    rw [he,h,Nat.mem_divisors] at hx
    exact hpr.not_dvd_one hx.1

/-- The minus sign is crucial here. Indexing all the way to X is harmless. -/
theorem nonsquare_indicator {m X : ℕ} (hm : 0 < m) (hx : m ≤ X) :
    (if Squarefree m then (0:ℝ) else 1) =
    -∑ a ∈ Icc 2 X, if a^2 ∣ m then (moebius a : ℝ) else 0 := by
  obtain ⟨b,_,he,hb⟩ := roots_principal hm
  have hsets : insert 1 ((Icc 2 X).filter fun a => a^2 ∣ m) = b.divisors := by
    rw [← he]
    ext a
    rw [mem_insert,mem_filter,mem_Icc,roots_iff hm]
    constructor
    · rintro (rfl | h)
      · simp
      · exact h.2
    · intro h
      have hd := Nat.dvd_of_pow_dvd (by decide) h
      have := Nat.le_of_dvd hm hd
      have := Nat.pos_of_dvd_of_pos hd hm
      by_cases ha : a = 1
      · exact Or.inl ha
      · exact Or.inr ⟨by omega,h⟩
  have hsum : ∑ a ∈ b.divisors, (moebius a : ℝ) = if b = 1 then 1 else 0 := by
    have h := sum_moebius_divisors b
    split <;> rename_i hh
    · rw [if_pos hh] at h; exact_mod_cast h
    · rw [if_neg hh] at h; exact_mod_cast h
  rw [← hsets,sum_insert (by simp),moebius_apply_one,Int.cast_one] at hsum
  rw [← sum_filter]
  by_cases h : b = 1
  · rw [if_pos h] at hsum
    rw [if_pos (hb.mpr h)]
    linarith
  · rw [if_neg h] at hsum
    rw [if_neg (mt hb.mp h)]
    linarith

end

#print axioms factors_rad
#print axioms radical_formula
#print axioms two_prime_factors
#print axioms one_prime_factor
#print axioms square_lcm
#print axioms roots_iff
#print axioms roots_principal
#print axioms nonsquare_indicator
end GoldbachZfcReduction.SquareFactors
