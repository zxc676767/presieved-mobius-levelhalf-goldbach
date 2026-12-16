import BadModulus

/- Only ordinary coprime prefix errors are needed, for both endpoints. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ProgressionBridge
noncomputable section
open Finset Paper7Cut LevelHalf WeightedPan BadModulus
open ArithmeticFunction (vonMangoldt)

def prefixSum (X d t : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 t).filter (fun n => Nat.ModEq d n X), vonMangoldt n

structure Envelope (X Y : ℕ) (F : ℕ → ℝ) : Prop where
  nonneg : ∀ d ∈ Icc 2 Y, 0 ≤ F d
  coprime : ∀ d ∈ Icc 2 Y, Nat.Coprime d X → ∀ t ≤ X,
    |prefixSum X d t - t * localFactor X d| ≤ F d

def cost (X Y : ℕ) (F : ℕ → ℝ) : ℝ :=
  2*Real.log X * (∑ d ∈ Icc 2 Y, F d) + 2*Y*(Real.log X)^2

theorem difference {X L : ℕ} (hl : 1 ≤ L) (hu : L ≤ X-1) (d : ℕ) :
    prog X d L = prefixSum X d (X-2) - prefixSum X d (L-1) := by
  have he : Icc 1 (X-2) = Icc 1 (L-1) ∪ Icc L (X-2) := by
    ext n
    simp only [mem_Icc,mem_union]
    omega
  have hd : Disjoint (Icc 1 (L-1)) (Icc L (X-2)) := by
    rw [disjoint_left]
    intro n hn hm
    simp only [mem_Icc] at hn hm
    omega
  unfold prog prefixSum
  simp only [sum_filter]
  rw [he,sum_union hd,add_sub_cancel_left]

theorem local_unit {X d : ℕ} (hd : 0 < d) :
    0 ≤ localFactor X d ∧ localFactor X d ≤ 1 := by
  have ht : (1:ℝ) ≤ Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
  unfold localFactor
  split
  · refine ⟨by positivity,?_⟩
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ht
  · norm_num

/-- M is the length used in the paper. k=1 or 2 records the endpoint discrepancy. -/
theorem interval_error {X Y d L M k : ℕ} {F : ℕ → ℝ}
    (hx : 1 ≤ X) (hL : 1 ≤ Real.log X) (hf : Envelope X Y F)
    (hd : d ∈ Icc 2 Y) (hl : 1 ≤ L) (hu : L ≤ X-1)
    (hk : k ≤ 2) (hlen : X-2+k = M+(L-1)) :
    |prog X d L - M * localFactor X d| ≤ 2*F d + 2*Real.log X := by
  by_cases hc : Nat.Coprime d X
  · have h1 := abs_le.mp (hf.coprime d hd hc (X-2) (Nat.sub_le _ _))
    have h2 := abs_le.mp (hf.coprime d hd hc (L-1) (by omega))
    have h3 : ((X-2:ℕ):ℝ) + k = (M:ℝ) + ((L-1:ℕ):ℝ) := by exact_mod_cast hlen
    have h4 := congrArg (fun z : ℝ => z * localFactor X d) h3
    dsimp only at h4
    have hd0 := (mem_Icc.mp hd).1
    obtain ⟨h0,h5⟩ := local_unit (X:=X) (show 0 < d by omega)
    have h6 : (k:ℝ) * localFactor X d ≤ 2 :=
      (mul_le_of_le_one_right (Nat.cast_nonneg k) h5).trans (by exact_mod_cast hk)
    have h7 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h0
    rw [difference hl hu,abs_le]
    constructor <;> linarith
  · have he : localFactor X d = 0 := if_neg hc
    rw [he,mul_zero,sub_zero]
    exact (prog_nonunit hx hc L).trans (by linarith [hf.nonneg d hd])

theorem aggregate {X Y : ℕ} {F : ℕ → ℝ} (hy : Y ≤ X) (hL : 1 ≤ Real.log X)
    (v w : ℕ → ℝ) (hp : ∀ d ∈ Icc 2 Y, |v d-w d| ≤ 2*F d+2*Real.log X) :
    approxError Y v w ≤ cost X Y F := by
  calc
    _ ≤ ∑ d ∈ Icc 2 Y, (2*Real.log X * F d + 2*(Real.log X)^2) := by
      refine sum_le_sum fun d hd => ?_
      have hh := mem_Icc.mp hd
      have h1 := weight_bound (show 1 ≤ d by omega) (hh.2.trans hy)
      have hu := mul_le_mul h1 (hp d hd) (abs_nonneg _) (by linarith : 0 ≤ Real.log X)
      exact hu.trans (le_of_eq (by ring))
    _ ≤ _ := by
      have hc : ((Icc 2 Y).card:ℝ) ≤ Y := by
        exact_mod_cast (show (Icc 2 Y).card ≤ Y by rw [Nat.card_Icc]; omega)
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,cost]
      apply add_le_add le_rfl
      rw [← mul_assoc,mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem both {X Y : ℕ} {F : ℕ → ℝ} (hx : 9 ≤ X) (hL : 1 ≤ Real.log X)
    (hy : Y ≤ Nat.sqrt X) (hf : Envelope X Y F) :
    approxError Y (fun d => prog X d 1) (full X) ≤ cost X Y F ∧
    approxError Y (fun d => prog X d (cut X Y d)) (short X Y) ≤ cost X Y F := by
  have hyx := hy.trans (Nat.sqrt_le_self X)
  constructor
  · apply aggregate hyx hL
    intro d hd
    exact interval_error (k:=2) (by omega) hL hf hd le_rfl (by omega) le_rfl (by omega)
  · apply aggregate hyx hL
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have he := CompositeExcess.dual_pos hx hy
    have hlo : 2 ≤ d*dual X Y := by nlinarith
    have hhi : d*dual X Y ≤ X-2 := by
      calc
        _ ≤ (Y+1)*dual X Y := Nat.mul_le_mul_right _ (by omega)
        _ ≤ X-2 := Nat.mul_div_le _ _
    have hc : cut X Y d = X-d*dual X Y := max_eq_right (by omega)
    have ht := interval_error (M:=d*dual X Y) (k:=1) (by omega) hL hf hd
      (show 1 ≤ cut X Y d by omega) (by omega) (by decide) (by omega)
    rw [Nat.cast_mul, mul_comm (d:ℝ),mul_assoc] at ht
    exact ht

end

#print axioms difference
#print axioms local_unit
#print axioms interval_error
#print axioms aggregate
#print axioms both
end GoldbachZfcReduction.ProgressionBridge
