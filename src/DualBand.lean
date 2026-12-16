import DualPairs
import DualTranslate

set_option autoImplicit false
namespace GoldbachZfcReduction.DualBand
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange DualPairs
open CollarPower DualTranslate RoughTail
open scoped Classical

def kernel (T : ℕ) (ε : ℝ) (z : Pair) (X : ℕ) :=
    if band ε z.1 z.2 X then entry (start T) z.1 z.2 X * log z.2 else 0

def lifted (T X : ℕ) (ε : ℝ) :=
    if Even X then RoughPrimeSum.pure X (cut X ε) (fun _ => start T) else 0

variable {ε : ℝ} {T L X p m : ℕ}

theorem mono (he : ε ≤ 1/6) : Monotone (fun X : ℕ => cut X ε) := by
  intro a b h
  exact Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h)
    (by linarith : 0 ≤ (1:ℝ)/2-ε))

theorem interval (he : ε ≤ 1/6) (L T p m : ℕ) :
    ∃ a b : ℕ, b ≤ T ∧ (Ioc L T).filter (band ε p m) = Ioc a b := by
  let S := (Ioc L T).filter (band ε p m)
  by_cases hs : S.Nonempty
  · let b := S.max' hs
    have hh : b ∈ S := S.max'_mem hs
    obtain ⟨hb,hp,hm,hb'⟩ := mem_filter.mp hh
    refine ⟨max L (p*m+1),b,(mem_Ioc.mp hb).2,?_⟩
    ext X
    constructor
    · intro h
      have hu : X ≤ b := S.le_max' X h
      obtain ⟨hh,_,_,hn⟩ := mem_filter.mp h
      exact mem_Ioc.mpr ⟨max_lt (mem_Ioc.mp hh).1 (by omega),hu⟩
    · intro h
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h
      obtain ⟨hl,hl'⟩ := max_lt_iff.mp hl
      have ht : cut X ε ≤ cut b ε := mono he hu
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (mem_Ioc.mp hb).2⟩,ht.trans_lt hp,
        ht.trans_lt hm,by omega⟩
  refine ⟨0,0,Nat.zero_le _,?_⟩
  rw [Ioc_eq_empty_of_le le_rfl]
  exact not_nonempty_iff_eq_empty.mp hs

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, ε ≤ 1/6 →
      ∀ L : ℕ, ∀ z ∈ domain T, |∑ X ∈ Ioc L T, kernel T ε z X| ≤ K * scale T A := by
  obtain ⟨K,hk,hK⟩ := DualTranslate.uniform (A:=A+1) (by linarith)
  refine ⟨K,hk,?_⟩
  filter_upwards [hK,absorb A] with T h ht
  intro ε he L z hz
  have hl : 0 < log T := by linarith [ht.2.1]
  obtain ⟨a,b,hb,hs⟩ := interval he L T z.1 z.2
  obtain ⟨_,_,hm,_,_,hp',hm'⟩ := mem_filter.mp hz
  have hh := h z.1 z.2 hp' hm' a b hb
  simp only [kernel]
  rw [← sum_filter,hs,← sum_mul,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
  apply (mul_le_mul hh (log_le_log (by exact_mod_cast hm.pos)
    (by exact_mod_cast second z hz : (z.2:ℝ) ≤ T)) (log_natCast_nonneg _)
    (by unfold scale; positivity)).trans
  rw [scale,scale,rpow_add_one hl.ne']
  exact le_of_eq (by field_simp; ring)

end

#print axioms mono
#print axioms interval
#print axioms uniform
end GoldbachZfcReduction.DualBand
