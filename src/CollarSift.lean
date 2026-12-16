import CollarRoots

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarSift
noncomputable section
open Filter Finset Real CollarMass CollarRoots CollarVolume Paper7PrimeRows SquareScales Paper7Series

variable {X Y z p : ℕ}

def clean (X Y p z : ℕ) := (mates X Y p).filter fun m => z < X-p*m

theorem losses (hp : p.Prime) (X Y z : ℕ) :
    (mates X Y p).card ≤ (clean X Y p z).card + z := by
  let T := (mates X Y p).filter fun m => ¬z < X-p*m
  have hh (m : ℕ) (h : m ∈ T) : 1 ≤ X-p*m := (mem_filter.mp (mem_filter.mp h).1).2.2.pos
  have ht : T.card ≤ (Icc 1 z).card := by
    apply card_le_card_of_injOn (fun m => X-p*m)
    · exact fun m h => mem_Icc.mpr ⟨hh m h,le_of_not_gt (mem_filter.mp h).2⟩
    intro m hm n hn he
    have h1 := hh m hm
    have h2 := hh n hn
    change X-p*m = X-p*n at he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  have he : mates X Y p ⊆ clean X Y p z ∪ T := by
    intro m h
    by_cases hw : z < X-p*m
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hw⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hw⟩)
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

theorem apply_sieve (hx : 0 < X) (hp : p.Prime) (hz : z < p) (hy : z ≤ Y)
    (hz2 : 2 ≤ z) (hl : 1 ≤ log z) :
    (clean X Y p z).card * (log z)^2 ≤
      8*(↑((X-2)/p+1:ℕ)+(z:ℝ)^768)*singular X := by
  have hs : clean X Y p z ⊆ range ((X-2)/p+1) := by
    intro m h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
  have hv := CollarVariance.sieve (local_data X hp hz)
    (one_le_pow₀ (show 1 ≤ z by omega) : 1 ≤ z^128) hs
    (fun _ h _ hr => survivor hp hz (mem_filter.mp h).1 hy (mem_filter.mp h).2 hr)
  rw [Nat.cast_pow,← pow_mul,show 128*6=768 by norm_num] at hv
  apply (mul_le_mul_of_nonneg_left (volume hx hl hz2) (Nat.cast_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_right hv (zero_le_one.trans (Paper7Series.positive X))]

theorem finite (hx : 0 < X) (hp : p ∈ active X Y) (hz : z^768 ≤ Y)
    (hz2 : 2 ≤ z) (hl : 1 ≤ log z) :
    (mates X Y p).card * (log z)^2 ≤ 25*singular X * ((X:ℝ)/(p-1:ℝ)) := by
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
  obtain ⟨hy,he⟩ := mem_Ioc.mp hi
  have hzy : z ≤ Y := (le_self_pow₀ (show 1 ≤ z by omega) (by decide : 768 ≠ 0)).trans hz
  have hh := apply_sieve hx hpr (hzy.trans_lt hy) hzy hz2 hl
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have h0 : 0 < (p:ℝ)-1 := by linarith
  have h2 : (2:ℝ) ≤ z := by exact_mod_cast hz2
  have hy' : (z:ℝ)^768 ≤ (X:ℝ)/(p-1:ℝ) := by
    have hu := (Nat.le_div_iff_mul_le (by omega : 0 < Y+1)).mp he
    have hb : z^768*p ≤ X := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ (by omega : z^768 ≤ Y+1)).trans (hu.trans (Nat.sub_le _ _))
    rw [le_div_iff₀ h0]
    exact (mul_le_mul_of_nonneg_left (by linarith : (p:ℝ)-1 ≤ p) (by positivity)).trans
      (by exact_mod_cast hb)
  have hd : (↑((X-2)/p:ℕ):ℝ) ≤ (X:ℝ)/(p-1:ℝ) := by
    rw [le_div_iff₀ h0]
    exact (mul_le_mul_of_nonneg_left (by linarith : (p:ℝ)-1 ≤ p) (by positivity)).trans
      (by exact_mod_cast (Nat.div_mul_le_self (X-2) p).trans (Nat.sub_le X 2))
  have h3 : (z:ℝ)*(log z)^2 ≤ (X:ℝ)/(p-1:ℝ) := by
    have ha : log z ≤ (z:ℝ) := by linarith [log_le_sub_one_of_pos (by linarith : (0:ℝ)<z)]
    apply le_trans _ hy'
    have hb := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ z) (by decide : 3 ≤ 768)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg z) ha 2)
      (Nat.cast_nonneg z)).trans (by linarith only [hb])
  have hm : (1:ℝ) ≤ (X:ℝ)/(p-1:ℝ) := (one_le_pow₀ (by linarith : (1:ℝ) ≤ z)).trans hy'
  have hs := Paper7Series.positive X
  have h4 : (↑((X-2)/p+1:ℕ):ℝ)+(z:ℝ)^768 ≤ 3*((X:ℝ)/(p-1:ℝ)) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hd,hy',hm]
  have hc : ((mates X Y p).card:ℝ) ≤ (clean X Y p z).card+(z:ℝ) := by exact_mod_cast losses hpr X Y z
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (log z)),hh,h3,
    mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hs),
    le_mul_of_one_le_left (zero_le_one.trans hm) hs]

def K := 25*(8192:ℝ)^2

theorem third_scales :
    ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 2 ≤ z ∧ 1 ≤ log z ∧ log X ≤ 8192*log z ∧
      z^768 ≤ ⌊root X (1/3)⌋₊ := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8192)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (8192:ℝ))] with X hx hv hl
  let a := root X (1/8192)
  let z := ⌊a^2⌋₊
  have he : 2 ≤ a := hv
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0:ℝ) < X := by linarith
  have hl' : 8192 ≤ log X := hl
  have hz : a ≤ z := by nlinarith [show a^2 < (z:ℝ)+1 from Nat.lt_floor_add_one _]
  have hlog := log_le_log (by linarith : 0 < a) hz
  rw [show a = (X:ℝ)^(1/8192:ℝ) by rfl,log_rpow hp] at hlog
  refine ⟨z,by exact_mod_cast (he.trans hz),by linarith,by linarith,?_⟩
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg z) (Nat.floor_le (sq_nonneg a)) 768).trans
  rw [← pow_mul,show a = (X:ℝ)^(1/8192:ℝ) by rfl,← rpow_mul_natCast hp.le]
  exact rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem generic_rows :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, ⌊root X (1/3)⌋₊ ≤ Y →
    ∀ p ∈ active X Y, (mates X Y p).card * (log X)^2 ≤ K * singular X * X / (p-1:ℝ) := by
  filter_upwards [third_scales,eventually_gt_atTop 0] with X h hx
  obtain ⟨z,hz,hl,hh,hu⟩ := h
  intro Y hy p hp
  have ht := finite hx hp (hu.trans hy) hz hl
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg X) hh 2)
    (Nat.cast_nonneg (mates X Y p).card)).trans
  rw [K,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (8192:ℝ))]

theorem rows {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌊cap X A⌋₊
    ∀ p ∈ active X Y, (mates X Y p).card * (log X)^2 ≤ K * singular X * X / (p-1:ℝ) := by
  filter_upwards [generic_rows,QuarterRange.range ha] with X h hx
  exact h _ (Nat.floor_mono hx.2.2.2.2.1)

end

#print axioms losses
#print axioms apply_sieve
#print axioms finite
#print axioms third_scales
#print axioms generic_rows
#print axioms rows
end GoldbachZfcReduction.CollarSift
