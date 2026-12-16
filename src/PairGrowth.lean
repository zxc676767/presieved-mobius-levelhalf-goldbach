import PairRectangle

/- Only a fixed-modulus lower estimate is needed for this obstruction. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PairGrowth
noncomputable section
open Finset Filter Paper7Cut PairRectangle
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def Rich : Prop := ∀ w : ℕ, 2 ≤ w → Odd w → ∀ᶠ N : ℕ in atTop,
  ∀ a ∈ units w, (N:ℝ)/(2*w.totient) ≤ mass w a N

def Linear : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, Even s → R s ≤ C*s

theorem opposite {w a : ℕ} (hw : 2 ≤ w) (ha : a ∈ units w) : w-a ∈ units w := by
  obtain ⟨hr,hc⟩ := mem_filter.mp ha
  have ht := mem_range.mp hr
  have hn : a ≠ 0 := by
    intro he
    subst a
    simp [Nat.Coprime] at hc
    omega
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.coprime_self_sub_right ht.le).mpr hc⟩

theorem below {w N : ℕ} (hw : 2 ≤ w)
    (h : ∀ a ∈ units w, (N:ℝ)/(2*w.totient) ≤ mass w a N) :
    (N:ℝ)^2/(4*w.totient) ≤ ∑ s ∈ targets w N, R s := by
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < w)
  apply le_trans _ regroup
  calc
    _ = ∑ _a ∈ units w, ((N:ℝ)/(2*w.totient))*((N:ℝ)/(2*w.totient)) := by
      rw [sum_const,nsmul_eq_mul,show (units w).card = w.totient by rfl]
      field_simp
      ring
    _ ≤ _ := sum_le_sum fun a ha => mul_le_mul (h a ha) (h _ (opposite hw ha))
      (by positivity) ((by positivity : 0 ≤ (N:ℝ)/(2*w.totient)).trans (h a ha))

theorem above {w N : ℕ} (hw : 0 < w) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s : ℕ, Even s → R s ≤ C*s) :
    (∑ s ∈ targets w N, R s) ≤ 4*C*(N:ℝ)^2/w := by
  let B := C*(2*(N:ℝ))
  have hb : 0 ≤ B := by unfold B; positivity
  have hs : targets w N ⊆ (Icc (0+1) (2*N)).filter (fun s => w ∣ s) := by
    intro s h'
    obtain ⟨h1,h2,_⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨h1,h2⟩
  calc
    _ ≤ ∑ _s ∈ targets w N, B := by
      refine sum_le_sum fun s h' => ?_
      obtain ⟨h1,_,he⟩ := mem_filter.mp h'
      exact (h s he).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (mem_Icc.mp h1).2 : (s:ℝ) ≤ 2*N) hc)
    _ ≤ ∑ _s ∈ (Icc (0+1) (2*N)).filter (fun s => w ∣ s), B :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hb
    _ ≤ _ := by
      rw [DivisorTail.multiples 0 (2*N) hw (fun _ => B),sum_const,nsmul_eq_mul,Nat.card_Ico,
        Nat.zero_div,zero_add,Nat.add_sub_cancel]
      apply le_trans (mul_le_mul_of_nonneg_right (MertensBounds.quotient_le (2*N) w) hb)
      rw [Nat.cast_mul,Nat.cast_ofNat]
      unfold B
      exact le_of_eq (by ring)

theorem incompatible (h : Rich) : ¬ Linear := by
  rintro ⟨C,hc,hu⟩
  obtain ⟨w,hw,ho,hg⟩ := OddModuli.unbounded (16*C)
  obtain ⟨N,hl,hn⟩ := ((h w hw ho).and (eventually_ge_atTop 1)).exists
  have hw' : 0 < w := by omega
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw'
  have hx : (0:ℝ) < N := by exact_mod_cast hn
  have hv := (below hw hl).trans (above hw' hc hu)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hv
  linarith only [hv,mul_lt_mul_of_pos_right hg (sq_pos_of_pos hx)]

end

#print axioms opposite
#print axioms below
#print axioms above
#print axioms incompatible
end GoldbachZfcReduction.PairGrowth
