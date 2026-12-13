import UniformSmallPoints.HeightExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/-! # A height bound uniform over all number fields for roots of a fixed polynomial -/
noncomputable section
namespace UniformSmallPoints
open Polynomial IntermediateField
abbrev Qbar := AlgebraicClosure ℚ

theorem algebraic_height (a : Qbar) :
    ∃ H : ℝ, ∀ (K : Type) [Field K] [NumberField K] (φ : K →ₐ[ℚ] Qbar) (x : K),
      φ x = a → absoluteHeight x = H := by
  let A := IntermediateField.adjoin ℚ {a}
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  let : NumberField A := NumberField.of_module_finite ℚ A
  let b : A := ⟨a,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  refine ⟨absoluteHeight b,?_⟩
  intro K _ _ φ x he
  have h : A ≤ φ.fieldRange := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ⟨x,he⟩)
  let ψ := φ.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion h)
  let : Algebra A K := ψ.toRingHom.toAlgebra
  have hx : algebraMap A K b = x := by
    apply φ.injective
    change φ (φ.equivFieldRange.symm (IntermediateField.inclusion h b)) = φ x
    rw [he]
    exact congrArg Subtype.val (φ.equivFieldRange.apply_symm_apply
      (IntermediateField.inclusion h b))
  rw [← hx,absolute_extension]

theorem roots_height_bound {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (x : K),
      Polynomial.aeval x p = 0 → absoluteHeight x ≤ C := by
  classical
  choose H hH using algebraic_height
  let s := (p.rootSet Qbar).toFinset
  refine ⟨∑ a ∈ s, |H a|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _),?_⟩
  intro K _ _ x hx
  let φ : K →ₐ[ℚ] Qbar := IsAlgClosed.lift
  have hm : φ x ∈ s := by
    simp [s,Polynomial.mem_rootSet,hp,Polynomial.aeval_algHom_apply,hx]
  rw [hH (φ x) K φ x rfl]
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a ↦ |H a|)
    (fun _ _ ↦ abs_nonneg _) hm)

end UniformSmallPoints
