import UniformSmallPoints.GeometricLang
import UniformSmallPoints.RatFunc
import UniformSmallPoints.ExceptionalHeight
import UniformSmallPoints.Weak
/-! # Paper statements, independent of the choice of proof of higher abc -/
noncomputable section
namespace UniformSmallPoints
open Module Function
variable {d D M : ℕ} {δ : ℝ}

/-- Theorem 1.1 and Corollary 1.2 with the same pair of constants. -/
def Conclusions (d D : ℕ) (δ : ℝ) (M : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D → ∀ F : RatMap K d,
    {x | F.hat x ≤ δ * F.minimalScale}.Finite ∧
    {x | F.hat x ≤ δ * F.minimalScale}.ncard ≤ M ∧
    {x | Preperiodic F x}.Finite ∧ {x | Preperiodic F x}.ncard ≤ M ∧
    ∀ x, Wandering F x → δ / (d:ℝ)^M * F.minimalScale < F.hat x

theorem UniformBound.all (hd : 2 ≤ d) (hδ : 0 < δ) (h : UniformBound d D δ M) :
    Conclusions d D δ M := by
  intro K _ _ hK F
  obtain ⟨hs,hs'⟩ := atMost_iff.mp (h K hK F)
  obtain ⟨hp,hw⟩ := h.consequences hd hδ K hK F
  exact ⟨hs,hs',(atMost_iff.mp hp).1,(atMost_iff.mp hp).2,hw⟩

theorem paper (hd : 2 ≤ d) (abc : HigherABC D) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧ Conclusions d D δ M := by
  obtain ⟨δ,M,hδ,hM,h⟩ := uniform_small_points hd abc
  exact ⟨δ,M,hδ,hM,h.all hd hδ⟩

/-- The normalized limit is unchanged by extending the field of definition. -/
theorem RatMap.hat_extend {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (F : RatMap K d) (hd : 2 ≤ d) (x : PLine K) :
    (F.extend L).hat (extendPoint L x) = F.hat x :=
  F.heightError.transport hd (extendPoint L) F.extend_semiconj
    (h' := pointHeight) (B := 0) (by intro y; simp [extend_height]) x

/-- The algebraic-point height agrees with the ordinary canonical height in
any number field containing the point. -/
theorem algHat_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (F : RatMap K d) (hd : 2 ≤ d) (x : PLine L) :
    algHat F x = (F.extend L).hat x := by
  let A := pointField K x
  let : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (x₀ x)).isIntegral
  let : NumberField A := NumberField.of_module_finite K A
  let y := Classical.choose (point_defined K x)
  have he : extendPoint L y = x := Classical.choose_spec (point_defined K x)
  have h := (F.extend A).hat_extend (L := L) hd y
  rw [he,F.extend_tower A] at h
  exact h.symm

end UniformSmallPoints
