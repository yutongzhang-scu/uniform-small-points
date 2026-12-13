import UniformSmallPoints.RootHeights
import UniformSmallPoints.Charts

/-! # Absolute projective heights on algebraic tuples -/
noncomputable section
namespace UniformSmallPoints
open IntermediateField Function
variable {I J K L : Type} [Finite I] [Finite J] [Field K] [NumberField K]
  [Field L] [NumberField L]

def fieldOfTuple (x : I → Qbar) := IntermediateField.adjoin ℚ (Set.range x)

instance (x : I → Qbar) : FiniteDimensional ℚ (fieldOfTuple x) :=
  finiteDimensional_adjoin (fun a _ ↦ (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)

def descendTuple (x : I → Qbar) (i : I) : fieldOfTuple x :=
  ⟨x i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩

def geometricHeight (x : I → Qbar) : ℝ :=
  let : NumberField (fieldOfTuple x) := NumberField.of_module_finite ℚ _
  tupleHeight (descendTuple x)

theorem geometricHeight_eq (φ : K →ₐ[ℚ] Qbar) (x : I → K) (hx : x ≠ 0) :
    geometricHeight (φ ∘ x) = tupleHeight x := by
  let A := fieldOfTuple (φ ∘ x)
  let : NumberField A := NumberField.of_module_finite ℚ A
  have h : A ≤ φ.fieldRange := adjoin_le_iff.mpr (by
    rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  let ψ := φ.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion h)
  let : Algebra A K := ψ.toRingHom.toAlgebra
  let y := descendTuple (φ ∘ x)
  have he : algebraMap A K ∘ y = x := by
    funext i
    apply φ.injective
    exact congrArg Subtype.val (φ.equivFieldRange.apply_symm_apply
      (IntermediateField.inclusion h (y i)))
  have hy : y ≠ 0 := by intro hz; apply hx; rw [← he,hz]; simp
  change tupleHeight y = _
  exact (tuple_extension K hy).symm.trans (congrArg tupleHeight he)

theorem geometric_smul (x : I → Qbar) (hx : x ≠ 0) (r : Qbar) (hr : r ≠ 0) :
    geometricHeight (r • x) = geometricHeight x := by
  let A := fieldOfTuple (Option.elim · r x)
  let : NumberField A := NumberField.of_module_finite ℚ A
  let a : A := descendTuple (Option.elim · r x) none
  let y : I → A := fun i ↦ descendTuple (Option.elim · r x) (some i)
  have ha : a ≠ 0 := fun h ↦ hr (congrArg Subtype.val h)
  have hy : y ≠ 0 := fun h ↦ hx (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  have he := geometricHeight_eq A.val (a • y) (smul_ne_zero ha hy)
  have hh := geometricHeight_eq A.val y hy
  rw [tupleHeight,Height.logHeight_smul_eq_logHeight _ ha] at he
  exact he.trans hh.symm

theorem geometric_reindex (x : I → Qbar) (hx : x ≠ 0) (e : J ≃ I) :
    geometricHeight (x ∘ e) = geometricHeight x := by
  let A := fieldOfTuple x
  let : NumberField A := NumberField.of_module_finite ℚ A
  let y := descendTuple x
  have hy : y ≠ 0 := fun h ↦ hx (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  have hz : y ∘ e ≠ 0 := fun h ↦ hy (funext fun i ↦ by simpa using congrFun h (e.symm i))
  have he : tupleHeight (y ∘ e) = tupleHeight y := by
    apply le_antisymm
    · exact div_le_div_of_nonneg_right (Height.logHeight_comp_le e y) (degree_pos A).le
    · have h := Height.logHeight_comp_le e.symm (y ∘ e)
      simp [Function.comp_def] at h
      exact div_le_div_of_nonneg_right h (degree_pos A).le
  exact (geometricHeight_eq A.val _ hz).trans (he.trans (geometricHeight_eq A.val _ hy).symm)

namespace Chart
variable {d : ℕ} (P : Chart Qbar d)

def descended : Chart (fieldOfTuple P.coeff) d where
  degree := P.degree
  outputs := P.outputs
  terms := P.terms
  coeff := descendTuple P.coeff
  nz := fun h ↦ P.nz (funext fun i ↦ congrArg Subtype.val (congrFun h i))
  index := P.index

def heightFactor : ℝ :=
  let : NumberField (fieldOfTuple P.coeff) := NumberField.of_module_finite ℚ _
  P.descended.size

theorem heightFactor_nonneg : 0 ≤ P.heightFactor := by
  let : NumberField (fieldOfTuple P.coeff) := NumberField.of_module_finite ℚ _
  exact P.descended.size_nonneg

theorem geometric_eval (φ : K →ₐ[ℚ] Qbar) (F : RatMap K d)
    (hn : P.eval (φ ∘ F.coeff) ≠ 0) :
    geometricHeight (P.eval (φ ∘ F.coeff)) ≤ P.heightFactor * F.scale := by
  let A := fieldOfTuple P.coeff
  let : NumberField A := NumberField.of_module_finite ℚ _
  let : FiniteDimensional ℚ φ.fieldRange := Module.Finite.of_surjective
    φ.equivFieldRange.toLinearMap φ.equivFieldRange.surjective
  let B := A ⊔ φ.fieldRange
  let : NumberField B := NumberField.of_module_finite ℚ _
  let ι : A →ₐ[ℚ] B := IntermediateField.inclusion le_sup_left
  let κ : K →ₐ[ℚ] B := (IntermediateField.inclusion le_sup_right).comp φ.equivFieldRange.toAlgHom
  let : Algebra A B := ι.toRingHom.toAlgebra
  let : Algebra K B := κ.toRingHom.toAlgebra
  let z : Fin (P.outputs+1) → B := P.descended.eval (algebraMap K B ∘ F.coeff)
  have he : B.val ∘ z = P.eval (φ ∘ F.coeff) := by
    funext i
    change B.val (∑ j, algebraMap A B (P.descended.coeff (i,j)) *
      ∏ t, algebraMap K B (F.coeff (P.index i j t))) = _
    simp only [map_sum,map_mul,map_prod]
    rfl
  have hz : z ≠ 0 := by intro h; apply hn; rw [← he,h]; funext i; exact map_zero _
  rw [← he,geometricHeight_eq B.val z hz]
  exact P.descended.eval_bound F hz

end Chart
end UniformSmallPoints
