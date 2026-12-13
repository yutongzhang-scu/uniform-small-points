import UniformSmallPoints.HigherABC
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad

/-! # The telescoping tuple of Proposition 3.1

The inverse to the substitution is only needed on positive rational inputs.
These form an infinite box, so polynomial extensionality on a box suffices.
-/

noncomputable section
namespace UniformSmallPoints

open Finset
variable {k : ℕ}

section Ring
variable {R : Type*} [CommRing R]

def parts : {k : ℕ} → (Fin k → R) → Fin (k+1) → R
  | 0, _ => fun _ ↦ 1
  | n+1, z => Fin.cons (1 - z 0) (fun i : Fin (n+1) ↦ z 0 * parts (Fin.tail z) i)

def telescope (z : Fin k → R) : Fin (k+1+1) → R :=
  Fin.snoc (parts z) (-1)

theorem parts_sum (z : Fin k → R) : ∑ i, parts z i = 1 := by
  induction k with
  | zero => simp [parts]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [parts, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih, mul_one, sub_add_cancel]

theorem parts_last (z : Fin k → R) : parts z (Fin.last k) = ∏ i, z i := by
  induction k with
  | zero => simp [parts]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← Fin.succ_last, parts, Fin.cons_succ, ih]
    rfl

@[simp] theorem telescope_cast (z : Fin k → R) (i : Fin (k+1)) :
    telescope z i.castSucc = parts z i := Fin.snoc_castSucc _ _ _

@[simp] theorem telescope_last (z : Fin k → R) : telescope z (Fin.last (k+1)) = -1 :=
  Fin.snoc_last _ _

theorem telescope_sum (z : Fin k → R) : ∑ i, telescope z i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [parts_sum]

theorem telescope_closed (z : Fin k → R) (p : R → Prop) (h₁ : p 1) (hn : p (-1))
    (hm : ∀ x y, p x → p y → p (x*y)) (hz : ∀ i, p (z i)) (ho : ∀ i, p (1 - z i)) :
    ∀ i, p (telescope z i) := by
  suffices h : ∀ i, p (parts z i) by
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hn
    | cast i => simpa using h i
  clear hn
  induction k with
  | zero => intro i; exact h₁
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => simpa only [parts, Fin.cons_zero] using ho 0
    | succ i =>
      rw [parts, Fin.cons_succ]
      exact hm _ _ (hz 0) (ih (Fin.tail z) (fun j ↦ hz j.succ) (fun j ↦ ho j.succ) i)

theorem map_parts {S : Type*} [CommRing S] (φ : R →+* S) (z : Fin k → R) (i : Fin (k+1)) :
    φ (parts z i) = parts (φ ∘ z) i := by
  induction k with
  | zero => simp [parts]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [parts]
    | succ i =>
      rw [parts, parts, Fin.cons_succ, Fin.cons_succ, map_mul, ih]
      rfl

end Ring

section NumberField
variable {K : Type} [Field K] {z : Fin k → K}

theorem telescope_ne (hz : ∀ i, z i ≠ 0) (ho : ∀ i, z i ≠ 1) :
    ∀ i, telescope z i ≠ 0 :=
  telescope_closed z (· ≠ 0) one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (fun _ _ ↦ mul_ne_zero) hz (fun i ↦ sub_ne_zero.mpr (ho i).symm)

variable [NumberField K]

theorem telescope_unit (v : PrimePlace K) (hz : ∀ i, v.valuation K (z i) = 1)
    (ho : ∀ i, v.valuation K (1-z i) = 1) :
    ∀ i, v.valuation K (telescope z i) = 1 := by
  refine telescope_closed z (fun x ↦ v.valuation K x = 1) (map_one _) ?_ ?_ hz ho
  · simp
  · intro x y hx hy
    rw [map_mul, hx, hy, mul_one]

theorem telescope_height (z : Fin k → K) :
    absoluteHeight (∏ i, z i) ≤ tupleHeight (telescope z) := by
  apply div_le_div_of_nonneg_right _ (degree_pos K).le
  let f : Fin 2 → Fin (k+1+1) := ![(Fin.last k).castSucc, Fin.last (k+1)]
  have he : telescope z ∘ f = ![∏ i, z i, -1] := by
    funext i
    fin_cases i <;> simp [f, parts_last]
  have h := Height.logHeight_comp_le f (telescope z)
  rwa [he, ← Height.logHeight₁_div_eq_logHeight, div_neg, div_one, Height.logHeight₁_neg] at h

end NumberField

section Polynomial
open MvPolynomial

def pullPolynomial (P : MvPolynomial (Fin (k+1)) ℚ) : MvPolynomial (Fin k) ℚ :=
  bind₁ (parts X) P

theorem eval_pull {K : Type*} [CommRing K] [Algebra ℚ K] (P : MvPolynomial (Fin (k+1)) ℚ)
    (z : Fin k → K) :
    aeval z (pullPolynomial P) = aeval (telescope z ∘ Fin.castSucc) P := by
  rw [pullPolynomial, aeval_bind₁]
  have h : (fun i ↦ aeval z (parts (X : Fin k → MvPolynomial (Fin k) ℚ) i)) =
      telescope z ∘ Fin.castSucc := by
    funext i
    rw [Function.comp_apply, telescope_cast]
    have hh := map_parts (aeval z (R := ℚ)).toRingHom X i
    simpa [Function.comp_def] using hh
  rw [h]

theorem positive_inverse (a : Fin (k+1) → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ z : Fin k → ℚ, ∀ i, parts z i = a i / ∑ j, a j := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ ?_⟩
    fin_cases i
    simp [parts, (ha 0).ne']
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (Fin.tail a) (fun i ↦ ha i.succ)
    let t := ∑ j, Fin.tail a j
    have ht : 0 < t := sum_pos (fun j _ ↦ ha j.succ) univ_nonempty
    have hs : 0 < a 0 + t := add_pos (ha 0) ht
    refine ⟨Fin.cons (t / (a 0 + t)) y, fun i ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    change _ = a i / (a 0 + t)
    cases i using Fin.cases with
    | zero =>
      simp only [parts, Fin.cons_zero]
      field_simp
      ring
    | succ i =>
      simp only [parts, Fin.cons_succ, Fin.cons_zero, Fin.tail_cons, hy]
      change t / (a 0 + t) * (a i.succ / t) = _
      field_simp

theorem homogeneous_scale {ι : Type*} {P : MvPolynomial ι ℚ} {n : ℕ}
    (hp : P.IsHomogeneous n) (a : ι → ℚ) (c : ℚ) :
    eval (fun i ↦ c * a i) P = c^n * eval a P := by
  rw [eval_eq, eval_eq, mul_sum]
  apply sum_congr rfl
  intro s hs
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hs]
  ring

theorem pullPolynomial_ne {P : MvPolynomial (Fin (k+1)) ℚ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous P.totalDegree) : pullPolynomial P ≠ 0 := by
  intro h
  apply hp
  refine MvPolynomial.funext_set (fun _ ↦ Set.Ioi 0) (fun _ ↦ Set.Ioi_infinite _) ?_
  intro a ha
  have hpos : ∀ i, 0 < a i := fun i ↦ ha i (Set.mem_univ _)
  obtain ⟨z, hz⟩ := positive_inverse a hpos
  have hs : 0 < ∑ i, a i := sum_pos (fun i _ ↦ hpos i) univ_nonempty
  have he : telescope z ∘ Fin.castSucc = (fun i ↦ (∑ j, a j)⁻¹ * a i) := by
    funext i
    rw [Function.comp_apply, telescope_cast, hz, div_eq_inv_mul]
  have hv := eval_pull P z
  rw [h, map_zero, he, aeval_eq_eval, homogeneous_scale hh] at hv
  rw [map_zero]
  exact (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hs.ne'))

end Polynomial
end UniformSmallPoints
