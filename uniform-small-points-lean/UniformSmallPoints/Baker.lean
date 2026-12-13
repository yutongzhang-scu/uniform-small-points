import UniformSmallPoints.Spanning
import UniformSmallPoints.BadReduction

/-! # Baker's basis and the projective Vandermonde determinant -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Submodule

variable {K : Type} [Field K] {d n r : ℕ}

def vander (x : Fin n → PLine K) : Matrix (Fin n) (Fin n) K :=
  projVandermonde (x₀ ∘ x) (x₁ ∘ x)

theorem vander_apply (x : Fin n → PLine K) (i j : Fin n) :
    vander x i j = mon j (liftPoint (x i)) := by
  rw [vander,projVandermonde_apply,Fin.val_rev,mon]
  rw [show n-(j.val+1) = n-1-j.val by omega]
  rfl

theorem vander_det (x : Fin n → PLine K) :
    (vander x).det = ∏ i, ∏ j ∈ Ioi i, bracket (x j) (x i) :=
  det_projVandermonde _ _

theorem vander_unit {x : Fin n → PLine K} (hx : Injective x) : IsUnit (vander x) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, vander_det]
  exact prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
    bracket_ne (hx.ne (mem_Ioi.mp hj).ne')

def columns (u : Fin n → Vec K → K) (x : Fin n → PLine K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ u j (liftPoint (x i))

theorem columns_unit {u : Fin n → Vec K → K} (hu : spans u n)
    {x : Fin n → PLine K} (hx : Injective x) : IsUnit (columns u x) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hu i)
  let M := Matrix.of fun i j ↦ c j i
  have he : columns u x * M = vander x := by
    ext i j
    rw [vander_apply, mul_apply, ← congrFun (hc j) (liftPoint (x i)), Finset.sum_apply]
    exact sum_congr rfl fun l _ ↦ mul_comm _ _
  intro b
  obtain ⟨a,rfl⟩ := mulVec_surjective_iff_isUnit.mpr (vander_unit hx) b
  exact ⟨M *ᵥ a, by rw [mulVec_mulVec, he]⟩

def digit (d r : ℕ) : Fin (d^r) × Fin d ≃ Fin (d^(r+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ d r).symm)

namespace RatMap
variable (F : RatMap K d)

def baker : (r : ℕ) → Fin (d^r) → Vec K → K
  | 0, _, _ => 1
  | r+1, i, z => mon ((digit d r).symm i).2 z *
    baker r ((digit d r).symm i).1 (evaluate F.coeff z)

theorem baker_spans (r : ℕ) : spans (F.baker r) (d^r) := by
  induction r with
  | zero =>
    intro i
    apply Submodule.subset_span
    refine ⟨i, ?_⟩
    have he : i.val = 0 := by have := i.isLt; simp at this; omega
    funext z
    simp [baker,mon,he]
  | succ r ih =>
    have h := F.layer (pow_pos F.positive r)
    intro i
    let j := Fin.cast (pow_succ d r) i
    have he : (fun z : Vec K ↦ mon i z) = fun z ↦ mon j z := by
      funext z
      simp [mon,j,pow_succ]
    rw [he]
    refine (Submodule.span_le.mpr ?_) (h j)
    rintro _ ⟨p, rfl⟩
    apply spans_push (w := fun z ↦ mon p.2 z) (k := evaluate F.coeff) (ih p.1)
    intro q
    exact Submodule.subset_span ⟨digit d r (q,p.2),by funext z; rw [baker,Equiv.symm_apply_apply]⟩

theorem baker_det_ne {x : Fin (d^r) → PLine K} (hx : Injective x) :
    (columns (F.baker r) x).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (columns_unit (F.baker_spans r) hx))

def rowSize (w : AbsoluteValue K ℝ) : ℕ → Vec K → ℝ
  | 0, _ => 1
  | r+1, z => mag w z ^ (d-1) * rowSize w r (evaluate F.coeff z)

def coeffSize (w : AbsoluteValue K ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => coeffSize w r * mag w F.coeff ^ (d^r-1)

theorem rowSize_pos (w : AbsoluteValue K ℝ) (r : ℕ) {z : Vec K} (hz : z ≠ 0) :
    0 < F.rowSize w r z := by
  induction r generalizing z with
  | zero => exact one_pos
  | succ r ih =>
    rw [rowSize]
    exact mul_pos (pow_pos (mag_pos _ hz) _) (ih (F.evaluate_ne hz))

theorem coeffSize_pos (w : AbsoluteValue K ℝ) (r : ℕ) : 0 < F.coeffSize w r := by
  induction r with
  | zero => exact one_pos
  | succ r ih =>
    rw [coeffSize]
    exact mul_pos ih (pow_pos (mag_pos _ F.coeff_ne) _)

theorem baker_bound (w : AbsoluteValue K ℝ) (r : ℕ) (i : Fin (d^r)) (z : Vec K) :
    w (F.baker r i z) ≤ F.rowSize w r z := by
  induction r generalizing z with
  | zero => simp [baker,rowSize]
  | succ r ih =>
    rw [baker,rowSize,map_mul]
    exact mul_le_mul (mon_le _ _ _) (ih _ _) (w.nonneg _) (pow_nonneg (mag_nonneg _ _) _)

include F in
theorem degrees (r : ℕ) : d-1 + d*(d^r-1) = d^(r+1)-1 := by
  have hd := F.positive
  have hh := pow_pos hd r
  rw [Nat.mul_sub, Nat.mul_one, pow_succ']
  have := Nat.mul_le_mul_left d (show 1 ≤ d^r from hh)
  omega

variable [NumberField K]

theorem rowSize_good {v : PrimePlace K} (hg : F.Good v) (r : ℕ) {z : Vec K} (hz : z ≠ 0) :
    F.rowSize (ν v) r z = F.coeffSize (ν v) r * mag (ν v) z ^ (d^r-1) := by
  induction r generalizing z with
  | zero => simp [rowSize,coeffSize]
  | succ r ih =>
    rw [rowSize, coeffSize, ih (F.evaluate_ne hz), F.good_mag hg hz, mul_pow, ← pow_mul,
      ← F.degrees r, pow_add]
    ring

end RatMap
end UniformSmallPoints
