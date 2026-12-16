import BVOutcome

set_option autoImplicit false
namespace GoldbachZfcReduction.BVMaximum
noncomputable section
open Filter Finset ProgressionBridge UniformTransfer SquareScales

/- Insert the zero prefix to make a total definition, even at q = 0.
   For q > 0 this is the finite maximum over all reduced classes. -/
def samples (X q : ℕ) :=
  insert (1,0) (((range q).filter (fun a => Nat.Coprime q a)) ×ˢ range (X+1))

def deviation (q : ℕ) (p : ℕ × ℕ) :=
  |prefixSum p.1 q p.2 - (p.2:ℝ)/q.totient|

def worst (X q : ℕ) :=
  (samples X q).sup' (insert_nonempty _ _) (deviation q)

theorem nonneg (X q : ℕ) : 0 ≤ worst X q :=
  (abs_nonneg _).trans (le_sup' (deviation q) (mem_insert_self (1,0) _))

theorem residue (a q t : ℕ) :
    prefixSum (a%q) q t = prefixSum a q t := by
  simp only [prefixSum,Nat.ModEq,Nat.mod_mod]

theorem envelope (X Q : ℕ) : Envelope X Q (worst X) := by
  refine ⟨fun q _ => nonneg X q,?_⟩
  intro q hq hc t ht
  have hp : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hq).1
  have hg : Nat.Coprime q (X%q) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
    exact hc
  have hm : (X%q,t) ∈ samples X q :=
    mem_insert_of_mem (mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt X hp),hg⟩,mem_range.mpr (Nat.lt_succ_of_le ht)⟩)
  have hs : deviation q (X%q,t) ≤ worst X q := le_sup' _ hm
  simpa only [deviation,residue,LevelHalf.localFactor,if_pos hc,div_eq_mul_inv] using hs

theorem characters (X : ℕ) {q : ℕ} (hq : 0 < q) :
    worst X q ≤ BVCharacter.family X q := by
  apply sup'_le
  intro p hp
  rcases mem_insert.mp hp with rfl | h
  · simpa [deviation,prefixSum] using BVCharacter.family_nonneg X q
  obtain ⟨ha,ht⟩ := mem_product.mp h
  have hc := (mem_filter.mp ha).2
  simpa only [deviation,LevelHalf.localFactor,if_pos hc,div_eq_mul_inv] using
    BVCharacter.estimate (a:=p.1) hq hc (Nat.le_of_lt_succ (mem_range.mp ht))

theorem maximal (sw : BVSmall.SiegelWalfisz) (bm : BVMean.BasicMean)
    {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8) →
      (∑ q ∈ Icc 1 Q, worst X q) ≤ B*scale X b := by
  obtain ⟨B,hb',ht⟩ := BVOutcome.uniform_bv sw bm hb
  refine ⟨B,hb',?_⟩
  filter_upwards [ht] with X h
  intro Q hq
  exact (sum_le_sum (fun q hq' => characters X (q:=q) (mem_Icc.mp hq').1)).trans (h Q hq)

end

#print axioms nonneg
#print axioms residue
#print axioms envelope
#print axioms characters
#print axioms maximal
end GoldbachZfcReduction.BVMaximum
