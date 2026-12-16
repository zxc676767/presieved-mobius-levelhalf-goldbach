import PresieveSharp

/- Paper 7, presieved (vii), on the stated coprime support. The integer
   presieve cutoff equals the first cutoff of K_UV. L is the real log scale. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7SieveLaw
noncomputable section
open Finset ArithmeticFunction DivisorDifference PresieveDegree

def restricted (T X n : ℕ) (L : ℝ) (P : ℝ → ℝ) :=
  ∑ u ∈ n.divisors.filter (fun d => d ≤ T ∧ Nat.Coprime d X),
    (moebius u:ℝ) * P (x L u)

def weighted (U V Y X n : ℕ) (L : ℝ) (P : ℝ → ℝ) :=
  (restricted U X n L P)^2 * K_UV U V Y n

theorem support {m r T X : ℕ} (hm : 0 < m) (hr : 0 < r) (ht : m ≤ T)
    (hc : Nat.Coprime m X) (hf : Nat.Coprime r T.factorial) (L : ℝ) (P : ℝ → ℝ) :
    restricted T X (m*r) L P = amp L m P := by
  have hz := Nat.mul_pos hm hr
  have he : (m*r).divisors.filter (fun d => d ≤ T ∧ Nat.Coprime d X) = m.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hu,_⟩
      have hp := Nat.pos_of_dvd_of_pos hd hz
      have h := hf.symm.of_dvd_left (Nat.dvd_factorial hp hu)
      exact ⟨h.dvd_of_dvd_mul_right hd,hm.ne'⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨dvd_mul_of_dvd_left hd r,hz.ne'⟩,(Nat.le_of_dvd hm hd).trans ht,hc.of_dvd_left hd⟩
  rw [restricted,he,amp]

theorem prime_support {m q T X : ℕ} (hm : 0 < m) (hq : q.Prime) (ht : m ≤ T)
    (hc : Nat.Coprime m X) (hu : T < q) (L : ℝ) (P : ℝ → ℝ) :
    restricted T X (m*q) L P = amp L m P := by
  exact support hm hq.pos ht hc (hq.coprime_iff_not_dvd.mpr
    (fun h => hu.not_le ((hq.dvd_factorial).mp h))) L P

theorem annihilate {m q U V Y X : ℕ} (hu : 1 ≤ U) (huy : U ≤ Y)
    (hv : m ≤ V) (hy : V < Y) (hq : q.Prime) (hyq : Y < q)
    (hk : 2 ≤ m.primeFactors.card) (hc : Nat.Coprime m X) (L : ℝ) (P : ℝ → ℝ)
    (hz : Squarefree m → amp L m P = 0) :
    weighted U V Y X (m*q) L P = 0 := by
  have hn : ¬ IsPrimePow m := by rw [isPrimePow_iff_card_primeFactors_eq_one]; omega
  have hm : 1 < m := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  rw [weighted,K_UV_roughness_free_skew_dichotomy hu hm hn hv hy hq hyq]
  by_cases ht : m ≤ U
  · rw [if_pos ht,prime_support (by omega) hq ht hc (huy.trans_lt hyq)]
    by_cases hs : Squarefree m
    · simp [hz hs]
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · simp [ht]

theorem polynomial_law {m q U V Y X : ℕ} (hu : 1 ≤ U) (huy : U ≤ Y)
    (hv : m ≤ V) (hy : V < Y) (hq : q.Prime) (hyq : Y < q)
    (hk : 2 ≤ m.primeFactors.card) (hc : Nat.Coprime m X) (L : ℝ) (P : Polynomial ℝ)
    (hd : P.natDegree < m.primeFactors.card) :
    weighted U V Y X (m*q) L (fun z => P.eval z) = 0 :=
  annihilate hu huy hv hy hq hyq hk hc L _ (fun hs => polynomial L P hs hd)

theorem paper_law {m q U V Y X d : ℕ} (hu : 1 ≤ U) (huy : U ≤ Y)
    (hv : m ≤ V) (hy : V < Y) (hq : q.Prime) (hyq : Y < q)
    (hd : 1 ≤ d) (hk : d < m.primeFactors.card) (hc : Nat.Coprime m X) (L : ℝ) :
    weighted U V Y X (m*q) L (fun z => 1-z^d) = 0 :=
  annihilate hu huy hv hy hq hyq (by omega) hc L _ (fun hs => one_minus L hs hk)

theorem sharp {m q U V Y X : ℕ} (hm : Squarefree m) (ht : m ≤ U) (huy : U ≤ Y)
    (hv : m ≤ V) (hy : V < Y) (hq : q.Prime) (hyq : Y < q)
    (hk : 2 ≤ m.primeFactors.card) (hc : Nat.Coprime m X) {L : ℝ} (hl : L ≠ 0) :
    weighted U V Y X (m*q) L (fun z => 1-z^m.primeFactors.card) ≠ 0 := by
  have hn : ¬ IsPrimePow m := by rw [isPrimePow_iff_card_primeFactors_eq_one]; omega
  have h1 : 1 < m := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  have hm1 : ((moebius m):ℝ) ≠ 0 := by exact_mod_cast moebius_ne_zero_iff_squarefree.mpr hm
  have ht' : 1 < m*q := h1.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hg := Real.log_pos (show (1:ℝ) < (↑(m*q:ℕ):ℝ) by exact_mod_cast ht')
  rw [weighted,K_UV_roughness_free_skew_dichotomy (by omega) h1 hn hv hy hq hyq,if_pos ht,
    prime_support (by omega) hq ht hc (huy.trans_lt hyq)]
  exact mul_ne_zero (pow_ne_zero _ (PresieveSharp.nonzero hm h1 hl))
    (mul_ne_zero (neg_ne_zero.mpr hm1) hg.ne')

end

#print axioms support
#print axioms prime_support
#print axioms annihilate
#print axioms polynomial_law
#print axioms paper_law
#print axioms sharp
end GoldbachZfcReduction.Paper7SieveLaw
