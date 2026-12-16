import PairLift

set_option autoImplicit false
namespace GoldbachZfcReduction.PairCoefficient
noncomputable section
open Finset Real Filter LineFlip LineSequence LineMoment ReverseRange PowerDensities PowerLengths SquareScales RoughThin
open scoped Classical

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def valid (X Y Z R D : ℕ) (r : ℕ × ℕ) (i : ℕ) := good X (nextM X Y Z R D r i)

variable {X Y Z R D i j : ℕ} {r : ℕ × ℕ}

theorem plain (m : ℕ) : err 1 m = (vonMangoldt m:ℝ) := by
  simp [err,GcdTruncate.approx]

theorem point (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r) :
    |term X Y Z R D (err 1) r i| ≤ 2*log X*(vonMangoldt (nextM X Y Z R D r i):ℝ) := by
  obtain ⟨hd,hm,he⟩ := spec hr hi
  have hp := (data hr).1
  have hv : nextD X Y Z R D r i ≤ X :=
    (Nat.le_mul_of_pos_left _ (mem_Icc.mp (data hr).2.1).1).trans
      (by omega : r.2 * nextD X Y Z R D r i ≤ X)
  have hu := ReverseVolume.item hp hm
  rw [term,amp,plain,← mul_assoc,← mul_assoc,abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans hu.1),
    abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hu.2 (BadModulus.weight_bound (by omega) hv)
    (abs_nonneg _) (by norm_num)) vonMangoldt_nonneg

theorem all (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r) :
    |term X Y Z R D (err 1) r i| ≤ 2*(log X)^2 := by
  obtain ⟨_,hm,he⟩ := spec hr hi
  have hp := (prime (data hr).1).1.pos
  have hv : nextM X Y Z R D r i ≤ X :=
    (Nat.le_mul_of_pos_left _ hp).trans (by omega : r.1*nextM X Y Z R D r i ≤ X)
  have hx := Nat.zero_lt_of_lt (mem_Ioc.mp hm).1
  have hl := log_natCast_nonneg X
  rw [pow_two,← mul_assoc]
  exact (point hr hi).trans (mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast hx) (Nat.cast_le.mpr hv))) (by positivity))

theorem pair (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r)
    (hj : j < size X Y Z R D r) (hb : ¬ valid X Y Z R D r i) :
    |term X Y Z R D (err 1) r i * term X Y Z R D (err 1) r j| ≤
      4*(log X)^3*removed X (nextM X Y Z R D r i) := by
  have hx := lt_trans (LagIndex.info hr hi).1 (LagIndex.info hr hi).2.1
  have hl := log_natCast_nonneg X
  have ht := (point hr hi).trans (mul_le_mul_of_nonneg_left (RoughThin.strip hx hb)
    (by positivity : 0 ≤ 2*log X))
  rw [abs_mul]
  exact (mul_le_mul ht (all hr hj) (abs_nonneg _) ((abs_nonneg _).trans ht)).trans
    (le_of_eq (by ring))

theorem prime_weight (hr : r ∈ rows X Y Z D)
    (hv : valid X Y Z R D r i) :
    term X Y Z R D (err 1) r i =
      Paper7Cut.weight (nextD X Y Z R D r i) * log (↑(r.1*nextM X Y Z R D r i):ℝ) := by
  have hp := (prime (data hr).1).1
  have lp := log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < r.1)
  have lm := log_pos (by exact_mod_cast hv.1.one_lt : (1:ℝ) < nextM X Y Z R D r i)
  rw [term,amp,plain,ArithmeticFunction.vonMangoldt_apply_prime hv.1,ReverseRange.slope,Nat.cast_mul,
    log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hv.1.ne_zero)]
  field_simp [lp.ne',lm.ne']
  ring

variable {h : ℕ}

theorem arithmetic (hr : r ∈ rows X Y Z D) (hi : i < size X Y Z R D r)
    (hv : valid X Y Z R D r i) :
    let m := nextM X Y Z R D r i
    let d := nextD X Y Z R D r i
    r.1 < m ∧ (r.2*d).Coprime X ∧ (r.1*m).Coprime (r.2*d) := by
  obtain ⟨_,hm,_⟩ := spec hr hi
  have ha := (data hr).1
  obtain ⟨hp,_,hz,_⟩ := prime ha
  have ht := (mem_Ioc.mp hm).1
  have hs : r.1 < nextM X Y Z R D r i :=
    hz.trans_lt (((le_max_right Y Z).trans (le_max_left _ _)).trans_lt ht)
  have hc : Nat.Coprime X (r.1*nextM X Y Z R D r i) := Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr (mem_filter.mp ha).2.1.2).symm,
      (hv.1.coprime_iff_not_dvd.mpr hv.2).symm⟩
  obtain ⟨_,hn,he'⟩ := LagIndex.info hr hi
  dsimp only
  rw [← he']
  exact ⟨hs,((Nat.coprime_self_sub_right hn.le).mpr hc).symm,
    (Nat.coprime_sub_self_right hn.le).mpr hc.symm⟩

theorem parity {m n b h : ℕ} (hm : Odd m) (hn : Odd n) (hb : Odd b)
    (he : m = n+b*h) : Even h := by
  by_contra hh
  have ht := hb.mul (Nat.not_even_iff_odd.mp hh)
  exact Nat.not_even_iff_odd.mpr hm (he.symm ▸ hn.add_odd ht)

theorem support (hx : Even X) (hr : r ∈ rows X Y Z D) (hh : 0 < h)
    (hi : i ∈ range (size X Y Z R D r-h))
    (hv : valid X Y Z R D r i) (hw : valid X Y Z R D r (i+h)) :
    let m := nextM X Y Z R D r
    let d := nextD X Y Z R D r
    r.2.Coprime X ∧ Odd r.2 ∧ Odd (d i) ∧ Odd (d (i+h)) ∧ Even h ∧
      (m i).Coprime (m (i+h)) ∧ (m i).Coprime h := by
  have ht := (mem_range.mp hi)
  have ha := arithmetic hr (show i < size X Y Z R D r by omega) hv
  have hb := arithmetic hr (show i+h < size X Y Z R D r by omega) hw
  have ho := Nat.odd_mul.mp
    (Nat.coprime_two_right.mp (ha.2.1.of_dvd_right (even_iff_two_dvd.mp hx)))
  have hf := Nat.odd_mul.mp
    (Nat.coprime_two_right.mp (hb.2.1.of_dvd_right (even_iff_two_dvd.mp hx)))
  have hp := (prime (data hr).1).1.two_le
  have hm := hv.1.odd_of_ne_two (ne_of_gt (hp.trans_lt ha.1))
  have hn := hw.1.odd_of_ne_two (ne_of_gt (hp.trans_lt hb.1))
  have he := (LineExact.determinant hr hi).2.1
  have hu : 0 < r.2 := (mem_Icc.mp (data hr).2.1).1
  have hg := Nat.mul_pos hu hh
  have hl := Nat.le_mul_of_pos_left h hu
  have hk : nextM X Y Z R D r (i+h) < nextM X Y Z R D r i := by omega
  have hj := hw.1.pos
  exact ⟨ha.2.1.of_dvd_left (dvd_mul_right _ _),ho.1,ho.2,hf.2,parity hm hn ho.1 he,
    hv.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hk),
    hv.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh (by omega))⟩

end

#print axioms plain
#print axioms point
#print axioms all
#print axioms pair
#print axioms prime_weight
#print axioms arithmetic
#print axioms parity
#print axioms support
end GoldbachZfcReduction.PairCoefficient
