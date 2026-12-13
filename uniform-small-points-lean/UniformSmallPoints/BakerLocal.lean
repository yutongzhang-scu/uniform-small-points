import UniformSmallPoints.Baker

/-! # Integral coefficient control in Baker's basis -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Real
variable {K : Type} [Field K] [NumberField K] {n m d r : ℕ} {v : PrimePlace K}

abbrev BoundedForm (v : PrimePlace K) (B : ℝ) (n : ℕ) (f : Vec K → K) : Prop :=
  Form (fun c ↦ ν v c ≤ B) n f

namespace BoundedForm
variable {A B : ℝ} {f g : Vec K → K}

theorem repr (h : BoundedForm v A n f) (ha : 0 ≤ A) :
    ∃ c : Fin (n+1) → K, (∀ i, ν v (c i) ≤ A) ∧ ∀ z, f z = ∑ i, c i * mon i z :=
  Form.repr h ((map_zero _).le.trans ha)
    (fun x y hx hy ↦ (ν_add v x y).trans (max_le hx hy))

theorem mul (h : BoundedForm v A n f) (h' : BoundedForm v B m g) (ha : 0 ≤ A) :
    BoundedForm v (A*B) (n+m) (fun z ↦ f z * g z) :=
  h.times h' fun _ _ hx hy ↦ (map_mul _ _ _).le.trans
    (mul_le_mul hx hy ((ν v).nonneg _) ha)

theorem pow (h : BoundedForm v A n f) (ha : 0 ≤ A) (m : ℕ) :
    BoundedForm v (A^m) (n*m) (fun z ↦ f z ^ m) := by
  induction m with
  | zero => simp only [mul_zero,pow_zero]; exact Form.const 1 (map_one _).le
  | succ m ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h (pow_nonneg ha _)

theorem mon_eval (F : Coeff K d) (v : PrimePlace K) (j : Fin (n+1)) :
    BoundedForm v (mag (ν v) F ^ n) (d*n) (fun z ↦ mon j (evaluate F z)) := by
  have h (i : Fin 2) : BoundedForm v (mag (ν v) F) d (fun z ↦ evaluate F z i) :=
    Form.component F i fun j ↦ le_mag _ _ _
  have ha := mag_nonneg (ν v) F
  have he := ((h 0).pow ha j.val).mul ((h 1).pow ha (n-j.val)) (pow_nonneg ha _)
  rw [← Nat.mul_add, ← pow_add, Nat.add_sub_of_le (by omega : j.val ≤ n)] at he
  exact he

theorem comp (h : BoundedForm v A n f) (ha : 0 ≤ A) (F : Coeff K d) :
    BoundedForm v (A * mag (ν v) F ^ n) (d*n) (fun z ↦ f (evaluate F z)) := by
  obtain ⟨c,hc,he⟩ := BoundedForm.repr h ha
  simp_rw [he]
  apply Form.sum univ (u := fun i z ↦ c i * mon i (evaluate F z))
  intro i
  simpa only [zero_add] using BoundedForm.mul (Form.const (c i) (P := fun x ↦ ν v x ≤ A)
    (hc i)) (mon_eval F v i) ha

end BoundedForm

theorem bounded_mon (v : PrimePlace K) (i : Fin n) :
    BoundedForm v 1 (n-1) (fun z ↦ mon i z) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact Form.single (i := i) (map_one _).le

theorem bounded_repr {A : ℝ} {f : Vec K → K} (ha : 0 ≤ A) (hn : 0 < n)
    (h : BoundedForm v A (n-1) f) :
    ∃ c : Fin n → K, (∀ i, ν v (c i) ≤ A) ∧ ∀ z, f z = ∑ i, c i * mon i z := by
  cases n with
  | zero => omega
  | succ n => exact BoundedForm.repr h ha

namespace RatMap
variable (F : RatMap K d)

theorem baker_form (v : PrimePlace K) (r : ℕ) (i : Fin (d^r)) :
    BoundedForm v (F.coeffSize (ν v) r) (d^r-1) (F.baker r i) := by
  induction r with
  | zero => simp only [baker,coeffSize,pow_zero,Nat.sub_self]; exact Form.const _ (map_one _).le
  | succ r ih =>
    rw [← F.degrees r, coeffSize]
    have he := (bounded_mon v ((digit d r).symm i).2).mul
      ((ih ((digit d r).symm i).1).comp (F.coeffSize_pos _ _).le F.coeff) zero_le_one
    rw [one_mul] at he
    exact he

theorem baker_factor (v : PrimePlace K) (x : Fin (d^r) → PLine K) :
    ∃ M : Matrix (Fin (d^r)) (Fin (d^r)) K,
      columns (F.baker r) x = vander x * M ∧
      ν v M.det ≤ F.coeffSize (ν v) r ^ (d^r) := by
  choose c hc he using fun i ↦ bounded_repr (F.coeffSize_pos (ν v) r).le
    (pow_pos F.positive r) (F.baker_form v r i)
  let M := Matrix.of fun j i ↦ c i j
  refine ⟨M,?_,?_⟩
  · ext i j
    rw [columns,of_apply,he, mul_apply]
    exact sum_congr rfl fun l _ ↦ by rw [vander_apply, mul_comm]; rfl
  · have hh := det_bound_const (.inr v) M (F.coeffSize_pos (ν v) r).le (fun i j ↦ hc j i)
    simpa only [av,archFactor,Sum.elim_inr,one_mul,Fintype.card_fin] using hh

theorem log_baker_good {x : Fin (d^r) → PLine K} (hx : Injective x) (v : PrimePlace K) :
    log (ν v (columns (F.baker r) x).det) ≤ log (ν v (vander x).det) +
      (↑(d^r : ℕ) : ℝ) * log (F.coeffSize (ν v) r) := by
  obtain ⟨M,he,hm⟩ := F.baker_factor v x
  have h₁ := (ν v).pos_iff.mpr (F.baker_det_ne hx)
  have h₂ := (ν v).nonneg (vander x).det
  have h₃ := (ν v).pos_iff.mpr (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (vander_unit hx)))
  rw [he,det_mul,map_mul] at h₁ ⊢
  simpa only [Real.log_mul h₃.ne' (pow_pos (F.coeffSize_pos _ _) _).ne', Real.log_pow] using
    Real.log_le_log h₁ (mul_le_mul_of_nonneg_left hm h₂)

end RatMap
end UniformSmallPoints
