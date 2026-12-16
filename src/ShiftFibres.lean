import DualMain

set_option autoImplicit false
namespace GoldbachZfcReduction.ShiftFibres
noncomputable section
open Finset Real DualPairs
open scoped Classical

def index (z : Pair) := z.1*z.2
def rank (z : Pair) := min z.1 z.2
def fibre (s : Finset Pair) (n : ℕ) := s.filter fun z => index z = n
def near (s : Finset Pair) (a R : ℕ) := s.filter fun z => index z ≤ a+R ∧ a ≤ index z+R

variable {T : ℕ} {z : Pair} {s : Finset Pair}

theorem extent (hz : z ∈ domain T) : index z ∈ Icc 1 T ∧ rank z ≤ T := by
  obtain ⟨h,hp,hm,_⟩ := mem_filter.mp hz
  have hi := (mem_Icc.mp (mem_sigma.mp h).2).2
  have hu := (Nat.le_div_iff_mul_le hp.pos).mp hi
  rw [mul_comm] at hu
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hm.pos,hu⟩,
    (min_le_right _ _).trans (second z hz)⟩

theorem either (hz : z ∈ domain T) {w : Pair} (hw : w ∈ domain T)
    (h : index w = index z) : w = z ∨ w = (⟨z.2,z.1⟩ : Pair) := by
  obtain ⟨_,hp,hm,_⟩ := mem_filter.mp hz
  have hq := (mem_filter.mp hw).2.1
  have hd : w.1 ∣ z.1*z.2 := by rw [← show w.1*w.2 = z.1*z.2 from h]; exact dvd_mul_right _ _
  rcases hq.dvd_mul.mp hd with hf|hf
  · have ha := (hp.eq_one_or_self_of_dvd _ hf).resolve_left hq.ne_one
    unfold index at h
    rw [ha] at h
    have hb := Nat.eq_of_mul_eq_mul_left hp.pos h
    left
    exact Sigma.ext ha (heq_of_eq hb)
  · have ha := (hm.eq_one_or_self_of_dvd _ hf).resolve_left hq.ne_one
    unfold index at h
    rw [ha,mul_comm z.1] at h
    have hb := Nat.eq_of_mul_eq_mul_left hm.pos h
    right
    exact Sigma.ext ha (heq_of_eq hb)

theorem two (hs : s ⊆ domain T) (n : ℕ) : (fibre s n).card ≤ 2 := by
  by_cases h : (fibre s n).Nonempty
  · obtain ⟨z,hz⟩ := h
    have hh : fibre s n ⊆ {z,(⟨z.2,z.1⟩ : Pair)} := by
      intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      obtain ⟨hz,he'⟩ := mem_filter.mp hz
      simpa only [mem_insert,mem_singleton] using either (hs hz) (hs hw) (he.trans he'.symm)
    exact (card_le_card hh).trans (by simpa using card_insert_le z ({⟨z.2,z.1⟩} : Finset Pair))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem count (hs : s ⊆ domain T) {u : Finset ℕ} (hu : ∀ z ∈ s, index z ∈ u) :
    s.card ≤ u.card*2 := by
  have he := sum_fiberwise_of_maps_to hu (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at he
  rw [← he]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using (sum_le_sum (s:=u) fun n _ => two hs n)

theorem thin (hs : s ⊆ domain T) (a R : ℕ) : (near s a R).card ≤ (2*R+1)*2 := by
  have hu : ∀ z ∈ near s a R, index z ∈ Icc (a-R) (a+R) := by
    intro z hz
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨by omega,h1⟩
  apply (count ((filter_subset _ _).trans hs) hu).trans
  rw [Nat.card_Icc]
  omega

theorem size (T : ℕ) : (domain T).card ≤ T*2 := by
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
    count (s:=domain T) (Subset.refl _) (fun z hz => (extent hz).1)

end

#print axioms extent
#print axioms either
#print axioms two
#print axioms count
#print axioms thin
#print axioms size
end GoldbachZfcReduction.ShiftFibres
