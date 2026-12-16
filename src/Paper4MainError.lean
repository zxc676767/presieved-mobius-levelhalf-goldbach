import Paper4Spectrum
import BVCharacter
import WaveEnergy
import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4MainError
noncomputable section
open Finset Real DirichletCharacter PairDeletion
open scoped Classical ComplexConjugate
section
variable {q : ℕ} [NeZero q]

def arc (F : (ZMod q)ˣ → ℂ) (a : ZMod q) :=
  ∑ u, F u * ZMod.stdAddChar (a * (u:ZMod q))

def ram (q : ℕ) [NeZero q] := ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (u:ZMod q)

def residue (q : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) (u : (ZMod q)ˣ) :=
  ∑ n ∈ s, if (n:ZMod q) = (u:ZMod q) then b n else 0

def centered (q : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) (M : ℂ) (u : (ZMod q)ˣ) :=
  residue q s b u - M/q.totient

def twist (s : Finset ℕ) (b : ℕ → ℂ) (M : ℂ) (χ : DirichletCharacter ℂ q) :=
  (∑ n ∈ s, b n * χ n) - if χ = 1 then M else 0

def full (s : Finset ℕ) (b : ℕ → ℂ) (a : ZMod q) :=
  ∑ n ∈ s, b n * ZMod.stdAddChar (a * (n:ZMod q))

def omitted (s : Finset ℕ) (b : ℕ → ℂ) (a : ZMod q) :=
  ∑ n ∈ s, if IsUnit (n:ZMod q) then 0 else b n * ZMod.stdAddChar (a * (n:ZMod q))

theorem unit_sum (χ : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ, χ u) = if χ = 1 then (q.totient:ℂ) else 0 := by
  by_cases h : χ = 1
  · subst χ
    simp [MulChar.one_apply (Units.isUnit _),ZMod.card_units_eq_totient]
  rw [if_neg h,← MulChar.sum_eq_zero_of_ne_one h]
  refine Fintype.sum_of_injective Units.val Units.ext _ _ ?_ (fun _ => rfl)
  intro x hx
  exact MulChar.map_nonunit _ (by rintro ⟨u,rfl⟩; exact hx ⟨u,rfl⟩)

theorem project (s : Finset ℕ) (b : ℕ → ℂ) (f : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, residue q s b u * f u) =
      ∑ n ∈ s, if IsUnit (n:ZMod q) then b n * f n else 0 := by
  simp only [residue,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : IsUnit (n:ZMod q)
  · rw [if_pos h,sum_eq_single h.unit]
    · rw [h.unit_spec,if_pos rfl]
    · intro u _ hu
      exact if_neg (fun hv => hu (Units.ext (hv.symm.trans h.unit_spec.symm)))
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun u _ => if_neg ?_
    intro hv
    exact h (hv.symm ▸ u.isUnit)

theorem transform (s : Finset ℕ) (b : ℕ → ℂ) (M : ℂ) (χ : DirichletCharacter ℂ q) :
    Paper4Spectrum.hat (centered q s b M) χ = twist s b M χ := by
  have hp : (q.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [Paper4Spectrum.hat,centered,sub_mul,sum_sub_distrib,← mul_sum]
  rw [project s b (χ : ZMod q → ℂ),unit_sum,twist]
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun n _ => ?_
    split
    · rfl
    · next h => rw [MulChar.map_nonunit χ h,mul_zero]
  · split <;> simp [hp]

theorem reconstruction (s : Finset ℕ) (b : ℕ → ℂ) (M : ℂ) (a : (ZMod q)ˣ) :
    full s b (a:ZMod q) =
      (M/q.totient)*ram q + arc (centered q s b M) (a:ZMod q) + omitted s b (a:ZMod q) := by
  have he : (∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q))) = ram q :=
    Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  simp only [arc,centered,sub_mul,sum_sub_distrib,← mul_sum]
  rw [he,add_sub_cancel,project s b (fun u => ZMod.stdAddChar ((a:ZMod q)*u)),full,omitted,
    ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split <;> simp

theorem additive_orthogonal (u v : (ZMod q)ˣ) :
    (∑ a : ZMod q, ZMod.stdAddChar (a * (u:ZMod q)) *
      conj (ZMod.stdAddChar (a * (v:ZMod q)))) = if u = v then (q:ℂ) else 0 := by
  simp only [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),sub_eq_zero,← Units.ext_iff,ZMod.card]
  split <;> simp

theorem additive_energy (F : (ZMod q)ˣ → ℂ) :
    (∑ a : ZMod q, ‖arc F a‖^2) = q * ∑ u, ‖F u‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← Complex.mul_conj']
  simp only [arc,map_sum,map_mul,sum_mul_sum]
  rw [sum_comm]
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have he : ∀ v : (ZMod q)ˣ, (∑ a : ZMod q,
      F u * ZMod.stdAddChar (a * (u:ZMod q)) * (conj (F v)*conj (ZMod.stdAddChar (a*(v:ZMod q))))) =
      (F u * conj (F v)) * (if u=v then (q:ℂ) else 0) := by
    intro v
    rw [← additive_orthogonal,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  ring

theorem unit_energy (F : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖arc F (a:ZMod q)‖^2) ≤ q * ∑ u, ‖F u‖^2 := by
  rw [← additive_energy]
  have he : (∑ a : (ZMod q)ˣ, ‖arc F (a:ZMod q)‖^2) =
      ∑ a ∈ univ.image Units.val, ‖arc F a‖^2 :=
    (sum_image (f:=fun a => ‖arc F a‖^2) (Units.ext.injOn)).symm
  rw [he]
  exact sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

/-- Correct principal subtraction: the model M is outside the character sum. -/
theorem estimate (q : ℕ) [NeZero q] (s : Finset ℕ) (b : ℕ → ℂ) (M : ℂ) :
    (∑ a : (ZMod q)ˣ, ‖arc (centered q s b M) (a:ZMod q)‖^2) ≤
      (q:ℝ)/q.totient * ∑ χ : DirichletCharacter ℂ q, ‖twist s b M χ‖^2 := by
  have hp : (q.totient:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp_rw [← transform]
  rw [Paper4Spectrum.energy,← mul_assoc,div_mul_cancel₀ _ hp]
  exact unit_energy _

def gaussDual (χ : DirichletCharacter ℂ q) :=
  ∑ u : (ZMod q)ˣ, conj (χ u) * ZMod.stdAddChar (u:ZMod q)

theorem decomposition (F : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, gaussDual χ * χ a * Paper4Spectrum.hat F χ) =
      q.totient * arc F (a:ZMod q) := by
  let G := fun u : (ZMod q)ˣ => conj (ZMod.stdAddChar (u:ZMod q))
  have hg : ∀ χ : DirichletCharacter ℂ q, conj (Paper4Spectrum.hat G χ) = gaussDual χ := by
    intro χ
    simp only [G,Paper4Spectrum.hat,map_sum,map_mul,starRingEnd_self_apply,gaussDual]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Paper4Spectrum.hat,arc,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have he := Paper4Spectrum.synthesis G (a*u)
  simp only [hg] at he
  calc
    _ = F u * (∑ χ : DirichletCharacter ℂ q, χ (a*u : (ZMod q)ˣ) * gaussDual χ) := by
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [Units.val_mul,map_mul]
      ring
    _ = _ := by rw [he]; simp only [G,starRingEnd_self_apply,Units.val_mul]; ring

theorem character_formula (s : Finset ℕ) (b : ℕ → ℂ) (M : ℂ) (a : (ZMod q)ˣ) :
    arc (centered q s b M) (a:ZMod q) =
      (∑ χ : DirichletCharacter ℂ q, gaussDual χ * χ a * twist s b M χ)/q.totient := by
  have hp : (q.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp_rw [← transform]
  rw [decomposition,mul_div_cancel_left₀ _ hp]

end

def errorEnergy (q : ℕ) [NeZero q] (s : Finset ℕ)
    (b : ℝ → ℕ → ℂ) (M : ℝ → ℂ) (t : ℝ) :=
  ∑ a : (ZMod q)ˣ, ‖arc (centered q s (b t) (M t)) (a:ZMod q)‖^2

theorem continuous_error (q : ℕ) [NeZero q] (s : Finset ℕ)
    {b : ℝ → ℕ → ℂ} {M : ℝ → ℂ}
    (hb : ∀ n, Continuous (fun t => b t n)) (hm : Continuous M) :
    Continuous (errorEnergy q s b M) := by
  refine continuous_finset_sum _ fun a _ => Continuous.pow (Continuous.norm ?_) _
  refine continuous_finset_sum _ fun u _ => Continuous.mul ?_ continuous_const
  apply Continuous.sub _ (hm.div_const _)
  apply continuous_finset_sum
  intro n _
  by_cases h : (n:ZMod q) = (u:ZMod q)
  · simpa only [if_pos h] using hb n
  · simp only [if_neg h]; exact continuous_const

theorem continuous_twist (q : ℕ) (s : Finset ℕ)
    {b : ℝ → ℕ → ℂ} {M : ℝ → ℂ}
    (hb : ∀ n, Continuous (fun t => b t n)) (hm : Continuous M) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t => ‖twist s (b t) (M t) χ‖^2) := by
  refine Continuous.pow (Continuous.norm (Continuous.sub
    (continuous_finset_sum _ (fun n _ => (hb n).mul continuous_const)) ?_)) _
  by_cases h : χ = 1
  · simpa only [if_pos h] using hm
  · simp only [if_neg h]; exact continuous_const

theorem level {q : ℕ} [NeZero q] {s : Finset ℕ} {b : ℝ → ℕ → ℂ} {M : ℝ → ℂ}
    (hb : ∀ n, Continuous (fun t => b t n)) (hm : Continuous M)
    {D H : ℝ} (hd : 0 ≤ D)
    (ht : ∀ χ : DirichletCharacter ℂ q, (∫ t in -D..D, ‖twist s (b t) (M t) χ‖^2) ≤ H) :
    (∫ t in -D..D, errorEnergy q s b M t) ≤ q*H := by
  let G := fun (χ : DirichletCharacter ℂ q) (t : ℝ) => ‖twist s (b t) (M t) χ‖^2
  have hh : ∀ χ, Continuous (G χ) := continuous_twist q s hb hm
  have hsum : Continuous (fun t => ∑ χ, G χ t) := continuous_finset_sum _ (fun χ _ => hh χ)
  refine (intervalIntegral.integral_mono_on (neg_le_self hd)
    ((continuous_error q s hb hm).intervalIntegrable _ _)
    ((continuous_const.mul hsum).intervalIntegrable _ _)
    (fun t _ => estimate q s (b t) (M t))).trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finset_sum
    (f:=G) (fun χ _ => (hh χ).intervalIntegrable _ _)]
  have hf := sum_le_card_nsmul (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => ∫ t in -D..D, G χ t) H (fun χ _ => ht χ)
  rw [nsmul_eq_mul,card_univ,BVCharacter.size (NeZero.pos q)] at hf
  refine (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ q/q.totient)).trans ?_
  have hp : (q.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [← mul_assoc,div_mul_cancel₀ _ hp]

/-- Aggregate a uniform short-arc estimate for corrected individual character errors.
    The index shift includes the conductor-one arc and excludes modulus zero. -/
theorem aggregate {Q : ℕ} {s : Finset ℕ} {b : ℝ → ℕ → ℂ} {M : ℝ → ℂ}
    (hb : ∀ n, Continuous (fun t => b t n)) (hm : Continuous M)
    {D H : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ H)
    (ht : ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in -D..D, ‖twist s (b t) (M t) χ‖^2) ≤ H) :
    (∑ i ∈ range Q, ∫ t in -D..D, errorEnergy (i+1) s b M t) ≤ (Q:ℝ)^2*H := by
  refine (sum_le_card_nsmul _ _ ((Q:ℝ)*H) ?_).trans ?_
  · intro i hi
    have hq : i+1 ≤ Q := mem_range.mp hi
    exact (level hb hm hd (ht (i+1) (by omega) hq)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hh)
  · rw [card_range,nsmul_eq_mul,← mul_assoc,pow_two]

theorem budget {N Q : ℕ} {A C : ℝ} (hl : 1 ≤ log N) (ha : 6 ≤ A) (hc : 0 ≤ C)
    (hq : (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A) :
    (Q:ℝ)^2 * (C*(log N)^(A+4)) ≤ 2*C*N/(log N)^2 := by
  have hp : 0 < log N := by linarith
  have hw := rpow_pos_of_pos hp A
  have he : (Q:ℝ)^2 * ((log N)^A)^2 ≤ 2*N := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hw).mp hq) 2).trans (sq_sqrt (by positivity)).le
  rw [le_div_iff₀ (by positivity : 0 < (log N)^2)]
  have hh : (log N)^(A+4)*(log N)^2 ≤ ((log N)^A)^2 := by
    rw [show (log N)^2=(log N)^(2:ℝ) by norm_cast,← rpow_add hp,pow_two,← rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  calc
    _ = C*((Q:ℝ)^2*((log N)^(A+4)*(log N)^2)) := by ring
    _ ≤ C*(2*N) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh
      (sq_nonneg _)).trans he) hc
    _ = _ := by ring

/-- Only the principal term is changed by centering before character projection. -/
def restricted (q : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :=
  ∑ n ∈ s, if IsUnit (n:ZMod q) then w n else 0

def printed (s : Finset ℕ) (b w : ℕ → ℂ) (a : ZMod 2) :=
  ((∑ n ∈ s, w n)/(Nat.totient 2:ℂ))*ram 2 +
    arc (centered 2 s b (restricted 2 s w)) a

theorem projection {q : ℕ} (s : Finset ℕ) (b w : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ s, (b n - if χ = 1 then w n else 0) * χ n) =
      twist s b (restricted q s w) χ := by
  rw [twist]
  simp only [sub_mul,sum_sub_distrib]
  congr 1
  by_cases h : χ = 1
  · subst χ
    simp only [restricted,if_true]
    refine sum_congr rfl fun n _ => ?_
    by_cases he : IsUnit (n:ZMod q)
    · rw [if_pos he,MulChar.one_apply he,mul_one]
    · rw [if_neg he,MulChar.map_nonunit _ he,mul_zero]
  · simp [h]

theorem ram_two : ram 2 = -1 := by
  have hh : ∀ u : (ZMod 2)ˣ, u = 1 := by decide
  have he := ZMod.stdAddChar_coe (N:=2) 1
  norm_num at he
  have hf : ZMod.stdAddChar (1:ZMod 2) = -1 := by
    rw [he,← Complex.exp_pi_mul_I]
    congr 1
    ring
  rw [ram,Fintype.sum_eq_single 1 (fun u h => (h (hh u)).elim),Units.val_one,hf]

theorem gap (s : Finset ℕ) (b w : ℕ → ℂ) :
    full s b (1:ZMod 2) - printed s b w 1 =
      omitted s b (1:ZMod 2) + ∑ n ∈ s, if 2 ∣ n then w n else 0 := by
  have hr := reconstruction s b (restricted 2 s w) (1 : (ZMod 2)ˣ)
  rw [Units.val_one] at hr
  rw [hr,printed,ram_two,Nat.totient_two,Nat.cast_one,div_one,div_one]
  have he : (∑ n ∈ s, w n) = restricted 2 s w + ∑ n ∈ s, if 2 ∣ n then w n else 0 := by
    rw [restricted,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have hu : IsUnit (n:ZMod 2) ↔ ¬2 ∣ n := by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_two_right,← Nat.not_even_iff_odd,even_iff_two_dvd]
    by_cases h : 2 ∣ n
    · rw [if_neg (fun hi => hu.mp hi h),if_pos h,zero_add]
    · rw [if_pos (hu.mpr h),if_neg h,add_zero]
  rw [he]
  ring

theorem omitted_two (s : Finset ℕ) (b : ℕ → ℂ) :
    omitted s b (1:ZMod 2) = ∑ n ∈ s, if 2 ∣ n then b n else 0 := by
  apply sum_congr rfl
  intro n _
  have hu : IsUnit (n:ZMod 2) ↔ ¬2 ∣ n := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_two_right,← Nat.not_even_iff_odd,even_iff_two_dvd]
  by_cases h : 2 ∣ n
  · rw [if_neg (fun hi => hu.mp hi h),if_pos h]
    obtain ⟨k,he⟩ := h
    rw [he,Nat.cast_mul,show (↑(2:ℕ):ZMod 2) = 0 from ZMod.natCast_self _]
    simp
  · rw [if_pos (hu.mpr h),if_neg h]

theorem exact_gap (s : Finset ℕ) (b w : ℕ → ℝ) :
    full s (fun n => b n) (1:ZMod 2) - printed s (fun n => b n) (fun n => w n) 1 =
      (↑(∑ n ∈ s, if 2 ∣ n then b n + w n else 0):ℂ) := by
  rw [gap,omitted_two,← sum_add_distrib,Complex.ofReal_sum]
  exact sum_congr rfl fun n _ => by split <;> simp

theorem linear {N : ℕ} (hn : 4 ≤ N) {b w : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hw : ∀ n, 0 ≤ w n) {c : ℝ} (hc : 0 < c)
    (hl : ∀ n : ℕ, (1:ℝ) ≤ n/(N:ℝ) → n/(N:ℝ) ≤ 4/3 → c ≤ w n) :
    c*N/12 ≤ ‖full (domain (2*N)) (fun n => b n) (1:ZMod 2) -
      printed (domain (2*N)) (fun n => b n) (fun n => w n) 1‖ := by
  let S := Icc ((N+1)/2) (2*N/3)
  let E := S.image (fun n => 2*n)
  have hn' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : E ⊆ domain (2*N) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    rw [inside]
    omega
  have hs : (N:ℝ) ≤ 12*E.card := by
    have hh : E.card = S.card := card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
    rw [hh,show S = Icc ((N+1)/2) (2*N/3) from rfl,Nat.card_Icc]
    exact_mod_cast (by omega : N ≤ 12*(2*N/3+1-(N+1)/2))
  rw [exact_gap,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  let g := fun n => if 2 ∣ n then b n + w n else 0
  have hg : ∀ n, 0 ≤ g n := fun n => by unfold g; split; exact add_nonneg (hb n) (hw n); exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) he (fun n _ _ => hg n))
  calc
    _ ≤ ∑ _ ∈ E, c := by rw [sum_const,nsmul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
    _ ≤ _ := by
      refine sum_le_sum fun n h => ?_
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      unfold g
      rw [if_pos (dvd_mul_right 2 m)]
      refine le_add_of_nonneg_of_le (hb _) (hl _ ?_ ?_)
      · rw [le_div_iff₀ hn',one_mul]
        exact_mod_cast (by omega : N ≤ 2*m)
      · rw [div_le_iff₀ hn']
        have ho : 3*(((2*m:ℕ):ℝ)) ≤ 4*(N:ℝ) := by exact_mod_cast (by omega : 3*(2*m) ≤ 4*N)
        linarith

/-- The exact q = 2, beta = 0 error of the printed expression in Paper 4.
    The contribution from nonunits and the centering error have the same sign. -/
def discrepancy (φ : ℝ → ℝ) (N : ℕ) :=
  let w := fun n : ℕ => φ (n/N)
  let b := fun n : ℕ => ArithmeticFunction.vonMangoldt n * w n
  ‖full (domain (2*N)) (fun n => b n) (1:ZMod 2) -
      printed (domain (2*N)) (fun n => b n) (fun n => w n) 1‖

theorem window_gap {φ : ℝ → ℝ} (hc : Continuous φ) (hn : ∀ t, 0 ≤ φ t)
    (hp : ∀ t ∈ Set.Icc (1:ℝ) (4/3), 0 < φ t) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 4 ≤ N → c*N ≤ discrepancy φ N := by
  obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=4/3)).exists_isMinOn
    ⟨1,le_rfl,by norm_num⟩ hc.continuousOn
  have hh := hp x hx
  refine ⟨φ x / 12,by positivity,?_⟩
  intro N hN
  rw [div_mul_eq_mul_div]
  exact linear hN (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hn _))
    (fun _ => hn _) hh (fun n h1 h2 => hm ⟨h1,h2⟩)

open Filter

theorem fails {φ : ℝ → ℝ} (hc : Continuous φ) (hn : ∀ t, 0 ≤ φ t)
    (hp : ∀ t ∈ Set.Icc (1:ℝ) (4/3), 0 < φ t) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, K*(log N)^2 < discrepancy φ N := by
  obtain ⟨c,hc',he⟩ := window_gap hc hn hp
  have ha := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by positivity : 0 < c/(K+1))
  filter_upwards [ha,eventually_ge_atTop 4] with N h hN
  change ‖(log N)^(2:ℝ)‖ ≤ c/(K+1) * ‖(N:ℝ)^(1:ℝ)‖ at h
  rw [rpow_one,show (log N)^(2:ℝ)=(log N)^2 by norm_cast,
    Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  have hl : 0 < log N := log_pos (by exact_mod_cast (by omega : 1 < N))
  exact lt_of_lt_of_le (by nlinarith [sq_pos_of_pos hl] : K*(log N)^2 < c*N) (he N hN)

end

#print axioms unit_sum
#print axioms project
#print axioms transform
#print axioms reconstruction
#print axioms additive_orthogonal
#print axioms additive_energy
#print axioms unit_energy
#print axioms estimate
#print axioms decomposition
#print axioms character_formula
#print axioms continuous_error
#print axioms continuous_twist
#print axioms level
#print axioms aggregate
#print axioms budget
#print axioms projection
#print axioms ram_two
#print axioms gap
#print axioms omitted_two
#print axioms exact_gap
#print axioms linear
#print axioms window_gap
#print axioms fails
end GoldbachZfcReduction.Paper4MainError
