import ShortTransfer

set_option autoImplicit false
namespace GoldbachZfcReduction.ShortIntegral
noncomputable section
open Finset ShortProjection ShortBoxes ShortTransfer MeasureTheory

def grid (H j : ℕ) : ℝ := j - (H:ℝ)/2

def slice (s : Finset ℕ) (H : ℕ) (x : ℝ) :=
  s.filter fun m : ℕ => |(m:ℝ) - x| ≤ (H:ℝ)/2

def mass (s : Finset ℕ) (H : ℕ) (b : ℕ → ℝ) (α x : ℝ) :=
  ‖F (slice s H x) b α‖^2

theorem in_cell {H j : ℕ} {x : ℝ} (hx : grid H j < x) (hy : x < grid H (j+1))
    (s : Finset ℕ) : slice s H x = box s H j := by
  unfold grid at hx hy
  push_cast at hy
  ext m
  simp only [slice,box,mem_filter,abs_le]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_,?_⟩,fun h => ⟨?_,?_⟩⟩
  · have ht : (m:ℝ) < ↑j+1 := by linarith [h.2]
    have hm : m < j+1 := by exact_mod_cast ht
    omega
  · have ht : (j:ℝ) < ↑m+H := by linarith [h.1]
    exact_mod_cast ht
  · have ht : (j:ℝ) + 1 ≤ ↑m+H := by exact_mod_cast Nat.succ_le_of_lt h.2
    linarith
  · have ht : (m:ℝ) ≤ ↑j := by exact_mod_cast h.1
    linarith

theorem almost (s : Finset ℕ) (H j : ℕ) (b : ℕ → ℝ) (α : ℝ) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (grid H j) (grid H (j+1)) →
      mass s H b α x = ‖F (box s H j) b α‖^2 := by
  have he : ∀ᵐ x : ℝ ∂volume, x ≠ grid H (j+1) := by simp [ae_iff]
  filter_upwards [he] with x hn
  rw [Set.uIoc_of_le (show grid H j ≤ grid H (j+1) by unfold grid; push_cast; linarith)]
  intro hx
  rw [mass,in_cell hx.1 (lt_of_le_of_ne hx.2 hn)]

theorem integral (s : Finset ℕ) (M H : ℕ) (b : ℕ → ℝ) (α : ℝ) :
    (∫ x in (-(H:ℝ)/2)..((M:ℝ)+H/2), mass s H b α x) = spec s M H b α := by
  let f := mass s H b α
  let w := fun j => ‖F (box s H j) b α‖^2
  have hi : ∀ j, IntervalIntegrable f volume (grid H j) (grid H (j+1)) := by
    intro j
    refine (intervalIntegrable_const (c:=w j)).congr ?_
    exact (ae_restrict_of_ae (almost s H j b α) |>.mp
      ((ae_restrict_mem measurableSet_uIoc).mono (fun x hx he => (he hx).symm)))
  have hh : ∀ j, (∫ x in grid H j..grid H (j+1), f x) = w j := by
    intro j
    rw [intervalIntegral.integral_congr_ae (g:=fun _ => w j) (almost s H j b α),
      intervalIntegral.integral_const,show grid H (j+1)-grid H j=1 by unfold grid; push_cast; ring,
      one_smul]
  have hu := intervalIntegral.sum_integral_adjacent_intervals (a:=grid H) (n:=M+H)
    (fun j _ => hi j)
  simp_rw [hh] at hu
  rw [show grid H 0 = -(H:ℝ)/2 by unfold grid; push_cast; ring,
    show grid H (M+H) = (M:ℝ)+H/2 by unfold grid; push_cast; ring] at hu
  exact hu.symm

end

#print axioms in_cell
#print axioms almost
#print axioms integral
end GoldbachZfcReduction.ShortIntegral
