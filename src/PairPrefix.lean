import PairPure

set_option autoImplicit false
namespace GoldbachZfcReduction.PairPrefix
noncomputable section
open Finset Real Filter PairPure LineFlip LineSequence
open scoped Classical

def col (a : LagIndex.Idx) := a.1.2

def sum (X Y Z R D u t : ℕ) :=
  ∑ a ∈ LagIndex.nodes X Y Z R D, if u < col a ∧ PairPure.second X Y Z R D a ≤ t then
    amount X Y Z R D a else 0

def truncated (X Y Z R D t : ℕ) (r : ℕ × ℕ) (i : ℕ) : ℝ :=
  if r.1*nextM X Y Z R D r i ≤ t then coeffAt X Y Z R D r i else 0

variable {X Y Z R D : ℕ} {a : LagIndex.Idx}

theorem column (ha : a ∈ LagIndex.nodes X Y Z R D) :
    0 < col a ∧ col a ≤ X ∧ 0 < PairPure.first X Y Z R D a ∧
    X - PairPure.second X Y Z R D a = col a * PairPure.first X Y Z R D a := by
  obtain ⟨hr,hi⟩ := mem_sigma.mp ha
  have hb : 0 < col a := (mem_Icc.mp (data hr).2.1).1
  have hd : 0 < PairPure.first X Y Z R D a :=
    Nat.zero_lt_of_lt (spec hr (mem_range.mp hi)).1
  have he : X - PairPure.second X Y Z R D a = col a * PairPure.first X Y Z R D a :=
    (LagIndex.info hr (mem_range.mp hi)).2.2
  exact ⟨hb,(Nat.le_mul_of_pos_right _ hd).trans (he ▸ Nat.sub_le _ _),hd,he⟩

theorem log_eq (ha : a ∈ LagIndex.nodes X Y Z R D) :
    log (PairPure.first X Y Z R D a) =
      log (↑(X - PairPure.second X Y Z R D a):ℝ) - log (col a) := by
  obtain ⟨hb,_,hd,he⟩ := column ha
  rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity),add_sub_cancel_left]

theorem subtract (X Y Z R D u v w : ℕ) :
    (∑ a ∈ LagIndex.nodes X Y Z R D, if u < col a ∧ v < PairPure.second X Y Z R D a ∧
        PairPure.second X Y Z R D a ≤ w then amount X Y Z R D a else 0) =
      PairPrefix.sum X Y Z R D u w - PairPrefix.sum X Y Z R D u (min w v) := by
  rw [PairPrefix.sum,PairPrefix.sum,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [le_min_iff]
  split_ifs <;> first | (exfalso;omega) | ring

theorem right (X Y Z R D u v : ℕ) :
    (∑ a ∈ LagIndex.nodes X Y Z R D,
      if u < X-PairPure.second X Y Z R D a ∧ v < PairPure.second X Y Z R D a then
        amount X Y Z R D a else 0) =
      PairPrefix.sum X Y Z R D 0 (X-(u+1)) - PairPrefix.sum X Y Z R D 0 (min (X-(u+1)) v) := by
  rw [← subtract]
  refine sum_congr rfl fun a ha => ?_
  have hp := (column ha).1
  have hn : 0 < PairPure.second X Y Z R D a :=
    (LagIndex.info (mem_sigma.mp ha).1 (mem_range.mp (mem_sigma.mp ha).2)).1
  have hh : (u < X-PairPure.second X Y Z R D a ∧ v < PairPure.second X Y Z R D a) ↔
      (0 < col a ∧ v < PairPure.second X Y Z R D a ∧ PairPure.second X Y Z R D a ≤ X-(u+1)) := by omega
  exact if_congr hh rfl rfl

theorem left (X Y Z R D u v : ℕ) :
    (∑ a ∈ LagIndex.nodes X Y Z R D, if u < col a ∧ v < PairPure.second X Y Z R D a then
        amount X Y Z R D a else 0) =
      PairPrefix.sum X Y Z R D u X - PairPrefix.sum X Y Z R D u (min X v) := by
  rw [← subtract]
  refine sum_congr rfl fun a ha => ?_
  simp only [(PairPure.limits ha).2,and_true]

theorem row_sum (X Y Z R D u t : ℕ) :
    PairPrefix.sum X Y Z R D u t =
      ∑ r ∈ rows X Y Z D, (if u < r.2 then ∑ i ∈ range (size X Y Z R D r),
        truncated X Y Z R D t r i else 0) := by
  rw [PairPrefix.sum,LagIndex.nodes,sum_sigma]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : u < r.2 <;> simp [truncated,PairPure.second,amount,col,h]

end

#print axioms column
#print axioms log_eq
#print axioms subtract
#print axioms right
#print axioms left
#print axioms row_sum
end GoldbachZfcReduction.PairPrefix
