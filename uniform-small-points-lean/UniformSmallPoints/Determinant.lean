import UniformSmallPoints.PairSums

/-! # The local and global determinant inequalities in Proposition 4.2 -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Real Classical
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {n d r : ℕ}

theorem log_bracket {a b : PLine K} (h : a ≠ b) (v : PrimePlace K)
    (B : Finset (PrimePlace K)) :
    log (ν v (bracket a b)) + localPair B b a (.inr v) ≤
      log (pointNorm (ν v) a) + log (pointNorm (ν v) b) := by
  rw [← log_mul (pointNorm_pos _ _).ne' (pointNorm_pos _ _).ne']
  have h₀ := (ν v).pos_iff.mpr (bracket_ne h)
  have h₁ := bracket_le v a b
  simp only [localPair,finLoc,Sum.elim_inr,localCost]
  split
  · rw [mul_zero,add_zero]
    exact log_le_log h₀ h₁
  next he =>
    have hl := h₁.lt_of_ne (fun he' ↦ he (.inr (Separated.symm he')))
    obtain ⟨i,hi⟩ := exists_mag (ν v) (liftPoint a)
    obtain ⟨j,hj⟩ := exists_mag (ν v) (liftPoint b)
    rw [mag_lift] at hi hj
    rw [← hi, ← hj, ← map_mul] at hl ⊢
    rw [primeWeight,mul_div_cancel₀ _ (degree_pos K).ne']
    exact log_norm_gap v (bracket_ne h) hl

theorem log_vander {x : Fin n → PLine K} (hx : Injective x) (v : PrimePlace K)
    (B : Finset (PrimePlace K)) :
    log (ν v (vander x).det) + halfSum (fun i j ↦ localPair B (x i) (x j) (.inr v)) ≤
      ((n-1 : ℕ) : ℝ) * ∑ i, log (pointNorm (ν v) (x i)) := by
  have hn (i j : Fin n) (hj : j ∈ Ioi i) : ν v (bracket (x j) (x i)) ≠ 0 :=
    ((ν v).pos_iff.mpr (bracket_ne (hx.ne (mem_Ioi.mp hj).ne'))).ne'
  have he : log (ν v (vander x).det) = halfSum (fun i j ↦ log (ν v (bracket (x j) (x i)))) := by
    rw [vander_det]
    simp only [map_prod]
    rw [Real.log_prod (fun i _ ↦ prod_ne_zero_iff.mpr (hn i))]
    exact sum_congr rfl fun i _ ↦ Real.log_prod (hn i)
  rw [he,← halfSum_add,← halfSum_points]
  exact halfSum_le fun i j hij ↦ (log_bracket (hx.ne hij.ne') v B).trans_eq (add_comm _ _)

namespace RatMap
variable (F : RatMap K d)

theorem local_det {x : Fin (d^r) → PLine K} (hx : Injective x) (v : Place K) :
    log (av v (columns (F.baker r) x).det) +
      halfSum (fun i j ↦ localPair F.badPlaces (x i) (x j) v) ≤
      arch (log (d^r).factorial) v +
        ∑ i, log (F.rowSize (av v) r (liftPoint (x i))) := by
  have common : log (av v (columns (F.baker r) x).det) ≤
      arch (log (d^r).factorial) v +
        ∑ i, log (F.rowSize (av v) r (liftPoint (x i))) := by
    simpa only [Fintype.card_fin] using log_det_rows v _ (F.baker_det_ne hx)
      (fun i ↦ F.rowSize_pos (av v) r (lift_ne_zero (x i))) (fun i j ↦ F.baker_bound _ _ _ _)
  cases v with
  | inl v => simpa [halfSum,localPair,finLoc] using common
  | inr v =>
    by_cases hv : v ∈ F.badPlaces
    · simpa [halfSum,localPair,finLoc,localCost,hv] using common
    have hg := F.good_of_not_mem hv
    have he (i : Fin (d^r)) :
        log (F.rowSize (ν v) r (liftPoint (x i))) = log (F.coeffSize (ν v) r) +
          ((d^r-1 : ℕ) : ℝ) * log (pointNorm (ν v) (x i)) := by
      rw [F.rowSize_good hg _ (lift_ne_zero _),mag_lift,
        log_mul (F.coeffSize_pos _ _).ne' (pow_pos (pointNorm_pos _ _) _).ne', log_pow]
    simp only [av,arch,Sum.elim_inr,zero_add,he,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    linarith [F.log_baker_good hx v,log_vander hx v F.badPlaces]

def rowHeight : ℕ → PLine K → ℝ
  | 0, _ => 0
  | r+1,x => ((d-1 : ℕ) : ℝ) * pointHeight x + rowHeight r (F x)

theorem row_accounts (r : ℕ) {z : Vec K} (hz : z ≠ 0) :
    Accounts (fun v ↦ log (F.rowSize (av v) r z)) (F.rowHeight r (pt z)) := by
  induction r generalizing z with
  | zero =>
    simp only [rowHeight,rowSize,log_one]
    exact (Accounts.archOnly K 0).congr fun v ↦ by cases v <;> rfl
  | succ r ih =>
    rw [rowHeight,← tuple_pt hz,F.apply_pt hz]
    refine (((Accounts.vector hz).mul ((d-1 : ℕ) : ℝ)).add (ih (F.evaluate_ne hz))).congr ?_
    intro v
    rw [rowSize,log_mul (pow_pos (mag_pos _ hz) _).ne'
      (F.rowSize_pos _ _ (F.evaluate_ne hz)).ne',log_pow]
    rfl

theorem row_upper (hd : 2 ≤ d) (r : ℕ) (x : PLine K) :
    F.rowHeight r x ≤ ((d^r-1 : ℕ) : ℝ) * F.hat x +
      ((d-1 : ℕ) : ℝ) * r * heightConstant d * F.scale := by
  induction r generalizing x with
  | zero => simp [rowHeight]
  | succ r ih =>
    rw [rowHeight,← F.degrees, Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
    have h := ih (F x)
    rw [F.scales hd x] at h
    linarith [mul_le_mul_of_nonneg_left (F.ordinary_le hd x)
      (Nat.cast_nonneg (α := ℝ) (d-1))]

theorem global_det {x : Fin (d^r) → PLine K} (hx : Injective x) :
    halfSum (fun i j ↦ pairCost F.badPlaces (x i) (x j)) ≤
      log (d^r).factorial + ∑ i, F.rowHeight r (x i) := by
  have h := (Accounts.scalar (F.baker_det_ne hx)).add
    (Accounts.half (n := d^r) (f := fun i j ↦ localPair F.badPlaces (x i) (x j))
      (a := fun i j ↦ pairCost F.badPlaces (x i) (x j))
      (fun i j hij ↦ pair_accounts _ (hx.ne hij.ne)))
  rw [zero_add] at h
  have hr (i : Fin (d^r)) : Accounts (fun v ↦ log (F.rowSize (av v) r (liftPoint (x i))))
      (F.rowHeight r (x i)) := by simpa only [pt_lift] using F.row_accounts r (lift_ne_zero (x i))
  exact h.le ((Accounts.archOnly K _).add (Accounts.sumOf univ hr)) (F.local_det hx)

theorem det_power (hd : 2 ≤ d) {x : Fin (d^r) → PLine K} (hx : Injective x) :
    (↑(d^r : ℕ) : ℝ) * ((d^r-1 : ℕ) : ℝ) * collision F.badPlaces (univ.image x) ≤
      2 * (log (d^r).factorial + (((d^r-1 : ℕ) : ℝ) * ∑ i, F.hat (x i) +
        (↑(d^r : ℕ) : ℝ) * (((d-1 : ℕ) : ℝ) * r * heightConstant d * F.scale))) := by
  rw [collision,← halfSum_pairMean hx _ (pairCost_symm _)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply (F.global_det hx).trans
  have h := sum_le_sum (s := univ) (fun i _ ↦ F.row_upper hd r (x i))
  rw [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact add_le_add_right h _

end RatMap
end UniformSmallPoints
