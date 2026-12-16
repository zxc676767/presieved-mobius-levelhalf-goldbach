import UniformTransfer
import Mathlib.NumberTheory.Harmonic.Bounds

/- Paper 7, Theorem 1.2(ii). A squarefree d has a unique decomposition
   d = b*r with r dividing a and b coprime to a. The new modulus is a² b. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.SquareCoordinates
noncomputable section
open Finset Paper7Cut WeightedPan
open ArithmeticFunction (moebius moebius_eq_zero_of_not_squarefree)

def indexes (a Y : ℕ) :=
  (a.divisors ×ˢ Icc 1 Y).filter (fun z => z.2.Coprime a ∧ z.2*z.1 ≤ Y)
def splitD (a d : ℕ) := (d.gcd a, d / d.gcd a)

theorem lcm_value {a r b : ℕ} (hr : r ∈ a.divisors) (hb : b.Coprime a) :
    Nat.lcm (b*r) (a^2) = a^2*b := by
  have hr' : r ∣ a^2 := dvd_trans (Nat.mem_divisors.mp hr).1 (dvd_pow_self _ (by decide))
  have he := Nat.gcd_mul_of_coprime_of_dvd (hb.pow_right 2) hr'
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hr)
  have hm := Nat.gcd_mul_lcm (b*r) (a^2)
  rw [he] at hm
  rw [hm]
  ring

theorem split_mem {a Y d : ℕ} (ha : 0 < a) (h : d ∈ Icc 1 Y) (hd : Squarefree d) :
    splitD a d ∈ indexes a Y ∧ (splitD a d).2*(splitD a d).1 = d := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  have ht := Nat.gcd_dvd_left d a
  have hp := Nat.gcd_pos_of_pos_left a hl
  have hv := Nat.div_mul_cancel ht
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,ha.ne'⟩,
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl ht) hp,(Nat.div_le_self _ _).trans hu⟩⟩,
    Nat.coprime_div_gcd_of_squarefree hd ha.ne',?_⟩,hv⟩
  simpa only [splitD,hv] using hu

theorem merge {a Y : ℕ} {z : ℕ × ℕ} (hz : z ∈ indexes a Y) :
    z.2*z.1 ∈ Icc 1 Y ∧ splitD a (z.2*z.1) = z ∧
    Nat.lcm (z.2*z.1) (a^2) = a^2*z.2 := by
  obtain ⟨hs,hb,hu⟩ := mem_filter.mp hz
  obtain ⟨hr,hk⟩ := mem_product.mp hs
  have hp := Nat.pos_of_mem_divisors hr
  have he := Nat.gcd_mul_of_coprime_of_dvd hb (Nat.mem_divisors.mp hr).1
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hk).1 hp,hu⟩,?_,lcm_value hr hb⟩
  simp only [splitD,he,Nat.mul_div_cancel _ hp]

theorem reindex {a : ℕ} (ha : 0 < a) (Y : ℕ) (f : ℕ → ℕ → ℝ)
    (hz : ∀ d q, ¬ Squarefree d → f d q = 0) (h1 : ∀ q, f 1 q = 0) :
    (∑ d ∈ Icc 2 Y, f d (Nat.lcm d (a^2))) =
      ∑ z ∈ indexes a Y, f (z.2*z.1) (a^2*z.2) := by
  classical
  calc
    _ = ∑ d ∈ (Icc 1 Y).filter Squarefree, f d (Nat.lcm d (a^2)) := by
      rw [sum_filter]
      have he : ∀ d q, (if Squarefree d then f d q else 0) = f d q := by
        intro d q
        split
        · rfl
        · exact (hz d q (by assumption)).symm
      simp_rw [he]
      apply sum_subset
      · exact Icc_subset_Icc (by decide) le_rfl
      · intro d hd hn
        simp only [mem_Icc] at hd hn
        rw [show d=1 by omega,h1]
    _ = ∑ z ∈ (indexes a Y).filter (fun z => Squarefree (z.2*z.1)),
          f (z.2*z.1) (a^2*z.2) := by
      refine sum_bij' (fun d _ => splitD a d) (fun z _ => z.2*z.1) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hm,hs⟩ := mem_filter.mp hd
        obtain ⟨hi,he⟩ := split_mem ha hm hs
        exact mem_filter.mpr ⟨hi,by rw [he]; exact hs⟩
      · intro z hz'
        obtain ⟨hi,hs⟩ := mem_filter.mp hz'
        exact mem_filter.mpr ⟨(merge hi).1,hs⟩
      · intro d hd
        exact (split_mem ha (mem_filter.mp hd).1 (mem_filter.mp hd).2).2
      · exact fun _ h => (merge (mem_filter.mp h).1).2.1
      · intro d hd
        obtain ⟨hi,he⟩ := split_mem ha (mem_filter.mp hd).1 (mem_filter.mp hd).2
        have hl := (merge hi).2.2
        rw [he] at hl
        rw [he,hl]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      exact fun z h hn => hz _ _ (fun hs => hn (mem_filter.mpr ⟨h,hs⟩))

def block (Y a : ℕ) (P : ℕ → ℝ) :=
  ∑ d ∈ Icc 2 Y, (moebius a : ℝ)*weight d*P (Nat.lcm d (a^2))

theorem block_eq {a : ℕ} (ha : 0 < a) (Y : ℕ) (P : ℕ → ℝ) :
    block Y a P = ∑ z ∈ indexes a Y, (moebius a : ℝ)*weight (z.2*z.1)*P (a^2*z.2) := by
  unfold block
  exact reindex ha Y (fun d q => (moebius a : ℝ)*weight d*P q)
    (fun d q h => by simp [weight,moebius_eq_zero_of_not_squarefree h])
    (fun q => by simp [weight_one])

theorem sum_rows (a Y : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ z ∈ indexes a Y, f z.1 z.2) =
      ∑ r ∈ a.divisors, ∑ b ∈ (Icc 1 (Y/r)).filter (fun b => b.Coprime a), f r b := by
  rw [indexes,sum_filter,sum_product]
  refine sum_congr rfl fun r hr => ?_
  simp only
  rw [← sum_filter]
  have hi : (Icc 1 Y).filter (fun b => b.Coprime a ∧ b*r ≤ Y) =
      (Icc 1 (Y/r)).filter (fun b => b.Coprime a) := by
    ext b
    simp only [mem_filter,mem_Icc,← Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hr)]
    have := Nat.div_le_self Y r
    exact ⟨fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1⟩,fun h => ⟨⟨h.1.1,h.1.2.trans this⟩,h.2,h.1.2⟩⟩
  rw [hi]

end

#print axioms sum_rows
#print axioms lcm_value
#print axioms split_mem
#print axioms merge
#print axioms reindex
#print axioms block_eq
end GoldbachZfcReduction.SquareCoordinates
