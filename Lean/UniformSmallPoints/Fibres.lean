import UniformSmallPoints.Interpolation
import UniformSmallPoints.Averaging

/-! # A degree d map has at most d rational points in each fibre. -/
noncomputable section
namespace UniformSmallPoints
open Function Finset Matrix
variable {K : Type} [Field K] {d : ℕ}

namespace RatMap
variable (F : RatMap K d)

theorem independent (s t : K) (h : ∀ i, s * F.coeff (0,i) = t * F.coeff (1,i)) :
    s = 0 ∧ t = 0 := by
  let j : Fin d := ⟨0,F.positive⟩
  have ha (q : Idx d) :
      s * sylvester F.coeff (0,j) q = t * sylvester F.coeff (1,j) q := by
    simp only [sylvester,of_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    split
    · exact h _
    · simp
  have hb (b : Idx d → K) : s * b (0,j) = t * b (1,j) := by
    obtain ⟨a,rfl⟩ := mulVec_surjective_iff_isUnit.mpr F.unit b
    simp only [mulVec,dotProduct,mul_sum,← mul_assoc,ha]
  exact ⟨by simpa using hb (fun p ↦ if p.1 = 0 then 1 else 0),
    by simpa using (hb (fun p ↦ if p.1 = 1 then 1 else 0)).symm⟩

theorem fibre_impossible {x : Fin (d+1) → PLine K} (hx : Injective x)
    {y : PLine K} (hy : ∀ i, F (x i) = y) : False := by
  let c := fun j ↦ liftPoint y 1 * F.coeff (0,j) - liftPoint y 0 * F.coeff (1,j)
  have hz : vander x *ᵥ c = 0 := by
    funext i
    obtain ⟨r,_,hr⟩ := F.at_lift (x i)
    rw [hy] at hr
    have he : (vander x *ᵥ c) i = liftPoint y 1 * evaluate F.coeff (liftPoint (x i)) 0 -
        liftPoint y 0 * evaluate F.coeff (liftPoint (x i)) 1 := by
      simp only [mulVec,dotProduct,vander_apply,c,evaluate,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [he,hr]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring
  have h : c = 0 := mulVec_injective_of_isUnit (vander_unit hx)
    (hz.trans (mulVec_zero _).symm)
  obtain ⟨h₁,h₀⟩ := F.independent (liftPoint y 1) (liftPoint y 0)
    (fun j ↦ sub_eq_zero.mp (congrFun h j))
  exact ((vec_ne_iff _).mp (lift_ne_zero y)).elim (· h₀) (· h₁)

theorem fibre (y : PLine K) : AtMost (fun x ↦ F x = y) d := by
  classical
  intro S hS
  by_contra! h
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show d+1 ≤ S.card from h)
  obtain ⟨x,hx,rfl⟩ := enumerate ht
  exact F.fibre_impossible hx (fun i ↦ hS _ (hT (mem_image_of_mem _ (mem_univ i))))

theorem sum_image_le [DecidableEq (PLine K)] (S T : Finset (PLine K)) (h : ∀ x ∈ S, F x ∈ T)
    (f : PLine K → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ x ∈ S, f (F x) ≤ (d : ℝ) * ∑ y ∈ T, f y := by
  rw [← sum_fiberwise_of_maps_to h, mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  let A := S.filter (fun x ↦ F x = y)
  have ha : A.card ≤ d := F.fibre y A (fun _ hx ↦ (mem_filter.mp hx).2)
  calc
    _ = ∑ _x ∈ A, f y := sum_congr rfl fun x hx ↦ congrArg f (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (hf _)

end RatMap
end UniformSmallPoints
