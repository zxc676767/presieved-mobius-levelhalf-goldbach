import Paper4Weighted

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Ramanujan
noncomputable section
open Finset Real Paper4Principal Paper4Weighted
open ArithmeticFunction (moebius)
open scoped Classical ComplexConjugate
variable {q : ℕ} [NeZero q]

theorem restrict {d k : ℕ} [NeZero k] (he : k*d = q) (X j : ℕ) :
    ZMod.stdAddChar (((j*d:ℕ):ZMod q) * (X:ZMod q)) =
      ZMod.stdAddChar ((j:ZMod k) * (X:ZMod k)) := by
  have hu : 0 < d := Nat.pos_of_dvd_of_pos (show d ∣ q by rw [← he]; exact dvd_mul_left _ _)
    (NeZero.pos q)
  have hq : (q:ℂ) = (k:ℂ)*d := by exact_mod_cast he.symm
  have hh : ∀ n : ℕ, ∀ [NeZero n], ∀ a : ℕ,
      ZMod.stdAddChar (a:ZMod n) = Complex.exp (2*π*Complex.I*a/n) := by
    intro n hn a
    simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N:=n) (a:ℤ)
  rw [← Nat.cast_mul,← Nat.cast_mul,hh,hh,hq]
  push_cast
  congr 1
  have hp : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  field_simp
  ring

theorem subgroup {d : ℕ} (hd : d ∣ q) (X : ℕ) :
    (∑ x : ZMod q, if d ∣ x.val then ZMod.stdAddChar (x*(X:ZMod q)) else 0) =
      if q/d ∣ X then ((q/d:ℕ):ℂ) else 0 := by
  let k := q/d
  have he : k*d = q := Nat.div_mul_cancel hd
  have hp := NeZero.pos q
  have hu : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  letI : NeZero k := ⟨(Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) hp).ne'⟩
  let e := fun y : ZMod k => ((y.val*d:ℕ):ZMod q)
  have hv : ∀ y : ZMod k, (e y).val = y.val*d := fun y =>
    ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right (ZMod.val_lt y) hu).trans_eq he)
  have hi : Function.Injective e := by
    intro a b h
    have ht := congrArg ZMod.val h
    rw [hv,hv] at ht
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hu ht)
  calc
    _ = ∑ y : ZMod k, ZMod.stdAddChar (y*(X:ZMod k)) := by
      symm
      refine Fintype.sum_of_injective e hi _ _ ?_ ?_
      · intro x hx
        refine if_neg (fun h => hx ?_)
        have ht : x.val/d < k := (Nat.div_lt_iff_lt_mul hu).mpr ((ZMod.val_lt x).trans_eq he.symm)
        refine ⟨((x.val/d:ℕ):ZMod k),?_⟩
        unfold e
        rw [ZMod.val_natCast_of_lt ht,Nat.div_mul_cancel h,ZMod.natCast_zmod_val]
      · intro y
        rw [hv,if_pos (dvd_mul_left _ _)]
        exact ((restrict he X y.val).trans (by rw [ZMod.natCast_zmod_val])).symm
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k)]
      simp only [ZMod.natCast_zmod_eq_zero_iff_dvd,ZMod.card,Nat.cast_ite,Nat.cast_zero,k]

def sumAt (q : ℕ) [NeZero q] (X : ℕ) :=
  ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a:ZMod q) * (X:ZMod q))

theorem expansion (q : ℕ) [NeZero q] (X : ℕ) :
    sumAt q X = ∑ d ∈ q.divisors, (moebius (q/d):ℂ) * (if d ∣ X then (d:ℂ) else 0) := by
  let f := fun x : ZMod q => (if IsUnit x then (1:ℂ) else 0) *
    ZMod.stdAddChar (x*(X:ZMod q))
  have he : sumAt q X = ∑ x, f x := by
    refine Fintype.sum_of_injective Units.val Units.ext _ _ ?_ ?_
    · intro x hx
      simp [f,show ¬ IsUnit x by rintro ⟨u,rfl⟩; exact hx ⟨u,rfl⟩]
    · intro u
      simp [f,u.isUnit]
  let g := fun d k : ℕ => (moebius d:ℂ) * (if k ∣ X then (k:ℂ) else 0)
  rw [he,← Nat.sum_divisorsAntidiagonal' g,Nat.sum_divisorsAntidiagonal g]
  simp only [f,← sieve,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  unfold g
  rw [← subgroup (Nat.mem_divisors.mp hd).1,mul_sum]
  exact sum_congr rfl fun x _ => by by_cases h : d ∣ x.val <;> simp [h]

theorem as_factor (q : ℕ) [NeZero q] (X : ℕ) :
    factor q X = ((moebius q:ℂ)/q.totient)^2 * conj (sumAt q X) := by
  rw [factor,sumAt,map_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [SieveGauss.exponential,mul_comm (a:ZMod q)]


theorem bound (q : ℕ) [NeZero q] {X : ℕ} (hx : 0 < X) :
    ‖sumAt q X‖ ≤ ∑ d ∈ X.divisors, if d ∣ q then (d:ℝ) else 0 := by
  have he : q.divisors.filter (fun d => d ∣ X) = X.divisors.filter (fun d => d ∣ q) := by
    ext d
    rw [mem_filter,mem_filter,Nat.mem_divisors,Nat.mem_divisors,
      and_iff_left (NeZero.ne q),and_iff_left hx.ne',and_comm]
  rw [expansion,← sum_filter,← he,sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  by_cases hd : d ∣ X
  · rw [if_pos hd,if_pos hd,norm_mul,Complex.norm_natCast]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp [hd]

def term (X q : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    factor q X

theorem term_eq (q : ℕ) [NeZero q] (X : ℕ) : term X q = factor q X := by
  simp [term,NeZero.ne q]

theorem partial_eq (X Q : ℕ) : series X Q = ∑ q ∈ Icc 1 Q, term X q := by
  rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one]
  simp only [add_comm 1,series,term_eq]

theorem term_bound {q X : ℕ} (hx : 0 < X) (hq : 0 < q) :
    ‖term X q‖ ≤ (q.totient:ℝ)⁻¹^2 *
      ∑ d ∈ X.divisors, if d ∣ q then (d:ℝ) else 0 := by
  letI : NeZero q := ⟨hq.ne'⟩
  rw [term_eq,as_factor,norm_mul,norm_pow,norm_div,Complex.norm_natCast,RCLike.norm_conj,
    ← Paper4Principal.principal,← one_div]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (principal_bound q) (by positivity)) _) (bound q hx)
    (norm_nonneg _) (sq_nonneg _)

end

#print axioms restrict
#print axioms subgroup
#print axioms expansion
#print axioms as_factor
#print axioms bound
#print axioms term_eq
#print axioms partial_eq
#print axioms term_bound
end GoldbachZfcReduction.Paper4Ramanujan
