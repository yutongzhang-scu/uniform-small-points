import UniformSmallPoints.Kernel

/-! # Interpolation from 2d+1 input and output pairs -/

noncomputable section
namespace UniformSmallPoints
open Function Finset Matrix Real
variable {K : Type} [Field K] {d : ℕ}

def dualVec (z : Vec K) : Vec K := ![z 1,-z 0]

theorem dual_le (w : AbsoluteValue K ℝ) (z : Vec K) (i : Fin 2) :
    w (dualVec z i) ≤ mag w z := by
  fin_cases i
  · exact le_mag _ _ 1
  · simpa [dualVec] using le_mag w z 0

def incidence (d : ℕ) (y w : PLine K) (p : Idx (d+1)) : K :=
  mon p.2 (liftPoint y) * dualVec (liftPoint w) p.1

namespace RatMap
variable (F : RatMap K d)

theorem at_lift (x : PLine K) : ∃ r : K, r ≠ 0 ∧
    evaluate F.coeff (liftPoint x) = r • liftPoint (F x) :=
  pt_spec (F.evaluate_ne (lift_ne_zero x))

theorem incidence_zero (x : PLine K) :
    incidence d x (F x) ⬝ᵥ F.coeff = 0 := by
  obtain ⟨r,_,hr⟩ := F.at_lift x
  have he (l : Fin 2) : ∑ j : Fin (d+1), mon j (liftPoint x) *
      dualVec (liftPoint (F x)) l * F.coeff (l,j) =
      dualVec (liftPoint (F x)) l * evaluate F.coeff (liftPoint x) l := by
    rw [evaluate,mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  simp only [dotProduct,incidence,Fintype.sum_prod_type,he]
  simp only [Fin.sum_univ_two,hr,
    Pi.smul_apply,smul_eq_mul,dualVec,cons_val_zero,cons_val_one]
  ring

theorem dual_spans : spans (fun p : Idx (d+1) ↦ fun z ↦
    mon p.2 z * dualVec (evaluate F.coeff z) p.1) (2*d+1) := by
  have h := F.high_spans (n := 2*d+1) (by omega)
  rw [show 2*d+1-d = d+1 by omega] at h
  intro i
  refine (Submodule.span_le.mpr ?_) (h i)
  rintro _ ⟨⟨l,j⟩,rfl⟩
  fin_cases l
  · change (fun z ↦ mon j z * evaluate F.coeff z 0) ∈ Submodule.span K _
    rw [← neg_neg (fun z ↦ mon j z * evaluate F.coeff z (0 : Fin 2))]
    apply Submodule.neg_mem
    apply Submodule.subset_span
    refine ⟨(1,j),?_⟩
    funext z
    simp [dualVec]
  · exact Submodule.subset_span ⟨(0,j),rfl⟩

def equations (x : Fin (2*d+1) → PLine K) : Matrix (Fin (2*d+1)) (Idx (d+1)) K :=
  Matrix.of fun i ↦ incidence d (x i) (F (x i))

theorem full_rank {x : Fin (2*d+1) → PLine K} (hx : Injective x) :
    Surjective (F.equations x).mulVec := by
  choose r hr he using fun i ↦ F.at_lift (x i)
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (F.dual_spans i)
  let M := Matrix.of fun i j ↦ c j i
  have hm (i j) : r i * (F.equations x * M) i j = vander x i j := by
    rw [vander_apply, mul_apply, ← congrFun (hc j) (liftPoint (x i)), Finset.sum_apply,mul_sum]
    apply sum_congr rfl
    rintro ⟨l,k⟩ _
    fin_cases l <;>
      simp [equations,incidence,M,he,dualVec] <;> ring
  intro b
  obtain ⟨a,ha⟩ := mulVec_surjective_iff_isUnit.mpr (vander_unit hx) (fun i ↦ r i * b i)
  refine ⟨M *ᵥ a,?_⟩
  rw [mulVec_mulVec]
  funext i
  apply mul_left_cancel₀ (hr i)
  change _ = (fun i ↦ r i * b i) i
  rw [← ha]
  simp only [mulVec,dotProduct,mul_sum,← mul_assoc,hm]

theorem interpolate [NumberField K] {x : Fin (2*d+1) → PLine K} (hx : Injective x) :
    F.height ≤ log (2*d+1).factorial + ∑ i, (d * pointHeight (x i) + pointHeight (F (x i))) := by
  let b (i : Fin (2*d+1)) (v : Place K) :=
    mag (av v) (liftPoint (x i)) ^ d * mag (av v) (liftPoint (F (x i)))
  have hb (i v) : 0 < b i v :=
    mul_pos (pow_pos (mag_pos _ (lift_ne_zero _)) _) (mag_pos _ (lift_ne_zero _))
  have ha (i) : Accounts (fun v ↦ log (b i v)) (d * pointHeight (x i) + pointHeight (F (x i))) := by
    rw [pointHeight_lift,pointHeight_lift]
    refine (((Accounts.vector (lift_ne_zero _)).mul _).add (Accounts.vector (lift_ne_zero _))).congr ?_
    intro v
    rw [show b i v = _ from rfl, log_mul (pow_pos (mag_pos _ (lift_ne_zero _)) _).ne'
      (mag_pos _ (lift_ne_zero _)).ne',log_pow]
    rfl
  have hm (v i p) : av v (F.equations x i p) ≤ b i v := by
    rw [equations,of_apply,incidence,map_mul]
    apply mul_le_mul _ (dual_le _ _ _) ((av v).nonneg _) (pow_nonneg (mag_nonneg _ _) _)
    simpa only [Nat.add_sub_cancel] using mon_le (av v) p.2 (liftPoint (x i))
  have hc : Fintype.card (Idx (d+1)) = Fintype.card (Fin (2*d+1)) + 1 := by
    simp [Idx]; omega
  have hz : F.equations x *ᵥ F.coeff = 0 := funext fun i ↦ F.incidence_zero (x i)
  simpa only [height,Fintype.card_fin] using kernel_height hc (F.full_rank hx) F.coeff_ne hz hb ha hm

end RatMap
end UniformSmallPoints
