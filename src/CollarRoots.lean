import CollarVariance
import CollarVolume

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarRoots
noncomputable section
open Finset CollarVolume CollarVariance Paper7PrimeRows

def other (X p r : ℕ) :=
  if h : Nat.Coprime r p then ((Nat.chineseRemainder h X 0).val / p) % r else 0

def forbidden (X p r : ℕ) : Finset ℕ :=
  if r ∣ X then {0} else {0,other X p r}

def test (X p r i : ℕ) : ℝ :=
  if i ∈ forbidden X p r then -1 else gain X r

variable {X p r m z Y : ℕ}

theorem second (X : ℕ) (hc : Nat.Coprime r p) (hr : 0 < r) :
    other X p r < r ∧ Nat.ModEq r (p*other X p r) X := by
  let b := Nat.chineseRemainder hc X 0
  have hd := Nat.modEq_zero_iff_dvd.mp b.property.2
  have he := (Nat.mod_modEq (b.val / p) r).mul_left p
  rw [Nat.mul_div_cancel' hd] at he
  rw [other,dif_pos hc]
  exact ⟨Nat.mod_lt _ hr,he.trans b.property.1⟩

theorem counts (X : ℕ) (hc : Nat.Coprime r p) (hr : 2 < r) :
    forbidden X p r ⊆ range r ∧
    (forbidden X p r).card * (1+gain X r) = r*gain X r := by
  have ht : (2:ℝ) < r := by exact_mod_cast hr
  have hm : 0 < (r:ℝ)-1 := by linarith
  have hm2 : 0 < (r:ℝ)-2 := by linarith
  obtain ⟨hv,he⟩ := second X hc (by omega)
  by_cases hd : r ∣ X
  · simp only [forbidden,gain,if_pos hd,card_singleton,Nat.cast_one,one_mul]
    refine ⟨singleton_subset_iff.mpr (mem_range.mpr (by omega)),?_⟩
    field_simp
  have hn : 0 ≠ other X p r := by
    intro hh
    rw [← hh,mul_zero] at he
    exact hd (Nat.modEq_zero_iff_dvd.mp he.symm)
  rw [forbidden,gain,if_neg hd,if_neg hd,card_insert_of_not_mem (by simpa using hn : 0 ∉ ({other X p r}:Finset ℕ)),
    card_singleton]
  constructor
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  · push_cast
    field_simp; ring

theorem sums (X : ℕ) (hc : Nat.Coprime r p) (hr : 2 < r) :
    (∑ i ∈ range r, test X p r i) = 0 ∧
      (∑ i ∈ range r, test X p r i * test X p r i) = r*gain X r := by
  obtain ⟨hs,hh⟩ := counts X hc hr
  let t := forbidden X p r
  let a := gain X r
  have hf : (range r).filter (fun i => i ∈ t) = t := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hs h))
  have hv (b : ℝ) : (∑ i ∈ range r, if i ∈ t then b else 0) = t.card*b := by
    rw [← sum_filter,hf,sum_const,nsmul_eq_mul]
  have he (i : ℕ) : test X p r i = a - (if i ∈ t then 1+a else 0) := by
    change (if i ∈ t then -1 else a) = _
    split <;> ring
  have he' (i : ℕ) : test X p r i * test X p r i = a*a + (if i ∈ t then 1-a*a else 0) := by
    rw [he]
    split <;> ring
  constructor
  · simp only [he,sum_sub_distrib,hv,sum_const,card_range,nsmul_eq_mul]
    exact sub_eq_zero.mpr hh.symm
  · simp only [he',sum_add_distrib,hv,sum_const,card_range,nsmul_eq_mul]
    change (r:ℝ)*(a*a) + (t.card:ℝ)*(1-a*a) = r*a
    change (t.card:ℝ)*(1+a) = r*a at hh
    have hmul := congrArg (fun x => x*a) hh
    dsimp at hmul
    linarith only [hh,hmul]

theorem local_data (X : ℕ) (hp : p.Prime) (hz : z < p) :
    Local (pool z) (test X p) (gain X) := by
  have hc (r : ℕ) (hr : r ∈ pool z) : Nat.Coprime r p :=
    (Nat.coprime_primes (members hr).2.2 hp).mpr (ne_of_lt ((members hr).2.1.trans_lt hz))
  refine ⟨fun _ h => (members h).2.2,fun _ h => (level X (members h).1).1,?_,
    fun r h => (sums X (hc r h) (members h).1).1,fun r h => (sums X (hc r h) (members h).1).2⟩
  intro r h i _
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast (members h).2.2.pos
  unfold test
  split
  · simpa using h1
  rw [abs_of_nonneg (level X (members h).1).1]
  exact (level X (members h).1).2.2

theorem survivor (hp : p.Prime) (hz : z < p) (hm : m ∈ mates X Y p) (hy : z ≤ Y)
    (hn : z < X-p*m) (hr : r ∈ pool z) : test X p r (m%r) = gain X r := by
  have hs := members hr
  have hc := (Nat.coprime_primes hs.2.2 hp).mpr (ne_of_lt (hs.2.1.trans_lt hz))
  have hmp := (mem_filter.mp hm).2.1
  have hnp := (mem_filter.mp hm).2.2
  have hl : r < m := lt_of_le_of_lt (hs.2.1.trans hy) (mem_Ioc.mp (mem_filter.mp hm).1).1
  have h0 : m%r ≠ 0 := by
    intro h
    exact hl.ne ((hmp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h)).resolve_left hs.2.2.ne_one)
  have h1 : m%r ≠ other X p r := by
    intro h
    obtain ⟨hl',he⟩ := second X hc hs.2.2.pos
    have hh : Nat.ModEq r m (other X p r) := h.trans (Nat.mod_eq_of_lt hl').symm
    have hd := (Nat.modEq_iff_dvd' (by omega : p*m ≤ X)).mp ((hh.mul_left p).trans he)
    exact (hs.2.1.trans_lt hn).ne ((hnp.eq_one_or_self_of_dvd _ hd).resolve_left hs.2.2.ne_one)
  unfold test
  apply if_neg
  unfold forbidden
  split <;> simp [h0,h1]

end

#print axioms second
#print axioms counts
#print axioms sums
#print axioms local_data
#print axioms survivor
end GoldbachZfcReduction.CollarRoots
