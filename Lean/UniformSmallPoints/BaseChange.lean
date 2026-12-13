import UniformSmallPoints.HeightExtension
import UniformSmallPoints.Lower
/-! # Base change of the projective line, cross-ratios and rational maps -/
noncomputable section
namespace UniformSmallPoints
open Finset Function Classical
open scoped BigOperators
variable {E K : Type} [Field E] [Field K] [Algebra E K] {d : ℕ}

def extendPoint (K : Type) [Field K] [Algebra E K] : PLine E → PLine K :=
  Option.map (algebraMap E K)

theorem extend_inj : Injective (extendPoint (E := E) K) := by
  intro x y; cases x <;> cases y <;> simp [extendPoint, (algebraMap E K).injective.eq_iff]

theorem extend_pt (z : Vec E) :
    extendPoint K (pt z) = pt (algebraMap E K ∘ z) := by
  by_cases hz : z 1 = 0 <;> simp [pt,project,extendPoint,hz,map_div₀]

theorem extend_lift (x : PLine E) : liftPoint (extendPoint K x) = algebraMap E K ∘ liftPoint x := by
  funext i; cases x <;> fin_cases i <;> simp [liftPoint,extendPoint,x₀,x₁]

theorem extend_bracket (x y : PLine E) :
    bracket (extendPoint K x) (extendPoint K y) = algebraMap E K (bracket x y) := by
  cases x <;> cases y <;> simp [bracket,extendPoint,x₀,x₁]

section Heights
variable [NumberField E] [NumberField K]

theorem extend_height (x : PLine E) : pointHeight (extendPoint K x) = pointHeight x := by
  cases x <;> simp [pointHeight,extendPoint,absolute_extension]

theorem rho_extension (T : Finset (PLine E)) : rho (T.image (extendPoint K)) = rho T := by
  have hi : Injective (extendPoint (E := E) K) := extend_inj
  simp only [rho,expect_eq_sum_div_card,sum_image hi.injOn,card_image_of_injective _ hi,
    ← image_erase hi,cross,extend_bracket,← map_mul,← map_div₀,absolute_extension]

end Heights

theorem descend_map (F : RatMap K d) (a : Coeff E d) (r : K) (hr : r ≠ 0)
    (ha : algebraMap E K ∘ a = r • F.coeff) :
    ∃ G : RatMap E d, G.coeff = a ∧ Semiconj (extendPoint K) G F := by
  have he : (algebraMap E K).mapMatrix (sylvester a) = r • sylvester F.coeff := by
    ext p q
    have h (i) : algebraMap E K (a i) = r * F.coeff i := congrFun ha i
    simp [sylvester,map_sum,h, mul_sum,apply_ite (algebraMap E K)]
  have hn : (sylvester a).det ≠ 0 := by
    intro h
    have hh := congrArg Matrix.det he
    rw [← RingHom.map_det,h,map_zero,Matrix.det_smul] at hh
    exact mul_ne_zero (pow_ne_zero _ hr) F.regular hh.symm
  refine ⟨⟨a,F.positive,hn⟩,rfl,fun x ↦ ?_⟩
  change extendPoint K (pt (evaluate a (liftPoint x))) = pt (evaluate F.coeff _)
  rw [extend_pt,extend_lift]
  have h (i) : algebraMap E K (a i) = r * F.coeff i := congrFun ha i
  have hh : algebraMap E K ∘ evaluate a (liftPoint x) =
      r • evaluate F.coeff (algebraMap E K ∘ liftPoint x) := by
    funext i
    simp [evaluate,mon,map_sum,h,mul_sum,mul_assoc]
  rw [hh,pt_smul _ hr]

theorem descend_scale [NumberField E] [NumberField K] (F : RatMap K d) (G : RatMap E d)
    {r : K} (hr : r ≠ 0) (ha : algebraMap E K ∘ G.coeff = r • F.coeff) :
    G.scale = F.scale := by
  unfold RatMap.scale RatMap.height
  rw [← tuple_extension K G.coeff_ne,ha,tupleHeight,tupleHeight,
    Height.logHeight_smul_eq_logHeight _ hr]

theorem adjoin_preimage [CharZero K] (s : Set K) (A : IntermediateField ℚ K)
    (ha : A = IntermediateField.adjoin ℚ s) :
    IntermediateField.adjoin ℚ (A.val ⁻¹' s) = ⊤ := by
  apply IntermediateField.map_injective A.val
  rw [IntermediateField.adjoin_map]
  have he : A.val '' (A.val ⁻¹' s) = s := by
    ext x
    refine ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun hx ↦ ?_⟩
    have hx' : x ∈ A := ha.symm ▸ IntermediateField.subset_adjoin ℚ s hx
    exact ⟨⟨x,hx'⟩,hx,rfl⟩
  rw [he,← ha]
  ext x
  exact ⟨fun hx ↦ ⟨⟨x,hx⟩,trivial,rfl⟩,by rintro ⟨y,_,rfl⟩; exact y.property⟩

end UniformSmallPoints
