import UniformSmallPoints.Moduli
import UniformSmallPoints.RationalResultant
/-! # Geometric form of Corollary 6.1 and the wandering-point assertion of §6.2 -/
noncomputable section
namespace UniformSmallPoints
open Module Real Function
variable {d N D M r : ℕ} {δ : ℝ} {K : Type} [Field K] [NumberField K]

def ModuliCoordinates.value (ι : ModuliCoordinates d N) (φ : K →ₐ[ℚ] Qbar)
    (F : RatMap K d) := ι.height (moduliPoint (geometricMap φ F))

/-- Both choices of minimization in §6.1 and the bound without a resultant. -/
theorem geometric_lang (hd : 2 ≤ d) (hδ : 0 < δ) (h : UniformBound d D δ M)
    (ι : ModuliCoordinates d N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
    ∀ (φ : K →ₐ[ℚ] Qbar) (F : RatMap K d) (x : PLine K), Wandering F x →
      c * (1 + ι.value φ F + F.resultantHeight) < F.hat x ∧
      c * (1 + ι.value φ F + F.rationalResultantHeight) < F.hat x ∧
      c * (1 + ι.value φ F) < F.hat x := by
  obtain ⟨A,hA,hι⟩ := ι.height_bound
  let B := 1 + A + heightConstant d
  have ht := heightConstant_nonneg d
  have hb : 0 < B := by unfold B; positivity
  let c := (δ / (d:ℝ)^M) / B
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro K _ _ hK φ F x hx
  have hm : ι.value φ F ≤ A * F.minimalScale := hι K φ F
  have hs : 1 ≤ F.minimalScale := (Classical.choose F.exists_minimal).one_le_scale
  have aux (t : ℝ) (h' : t ≤ heightConstant d * F.minimalScale) :
      c * (1 + ι.value φ F + t) < F.hat x := by
    have he : 1 + ι.value φ F + t ≤ B * F.minimalScale := by unfold B; linarith
    apply (mul_le_mul_of_nonneg_left he hc.le).trans_lt
    rw [← mul_assoc,show c*B = δ / (d:ℝ)^M from div_mul_cancel₀ _ hb.ne']
    exact (h.consequences hd hδ K hK F).2 x hx
  exact ⟨aux _ F.resultantHeight_bound,aux _ F.rationalResultantHeight_bound,
    by simpa using aux 0 (mul_nonneg ht F.minimalScale_pos.le)⟩

/-- Canonical height on algebraic points, using the actual field K(x). -/
def algHat {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (F : RatMap K d) (x : PLine L) : ℝ :=
  let A := pointField K x
  let _ : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (x₀ x)).isIntegral
  let _ : NumberField A := NumberField.of_module_finite K A
  (F.extend A).hat (Classical.choose (point_defined K x))

theorem geometric_degree_lang (hd : 2 ≤ d) (hδ : 0 < δ) (h : UniformBound d (D*r) δ M)
    (ι : ModuliCoordinates d N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra.IsAlgebraic K L]
        (φ : L →ₐ[ℚ] Qbar) (F : RatMap K d) (x : PLine L),
        Wandering (F.extend L) x → finrank K (pointField K x) ≤ r →
        c * (1 + ι.value (φ.comp (IsScalarTower.toAlgHom ℚ K L)) F) < algHat F x := by
  obtain ⟨c,hc,hl⟩ := geometric_lang hd hδ h ι
  refine ⟨c,hc,?_⟩
  intro K _ _ hK L _ _ _ _ φ F x hw hr
  let A := pointField K x
  let : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (x₀ x)).isIntegral
  let : NumberField A := NumberField.of_module_finite K A
  let y := Classical.choose (point_defined K x)
  have he : extendPoint L y = x := Classical.choose_spec (point_defined K x)
  have hsem : Semiconj (extendPoint L) (F.extend A) (F.extend L) := by
    rw [← F.extend_tower A]; exact RatMap.extend_semiconj _
  have hA : finrank ℚ A ≤ D*r := by
    rw [← finrank_mul_finrank ℚ K A]; exact Nat.mul_le_mul hK hr
  have hy : Wandering (F.extend A) y := by
    intro hp
    have ht := (semiconj_preperiodic hsem extend_inj y).mpr hp
    rw [he] at ht
    exact hw ht
  let ψ := φ.comp (IsScalarTower.toAlgHom ℚ A L)
  have hg : geometricMap ψ (F.extend A) = geometricMap (φ.comp (IsScalarTower.toAlgHom ℚ K L)) F := by
    have eq : (ψ ∘ (algebraMap K A ∘ F.coeff)) =
        (φ.comp (IsScalarTower.toAlgHom ℚ K L)) ∘ F.coeff := by
      funext i
      exact congrArg φ (IsScalarTower.algebraMap_apply K A L _).symm
    unfold geometricMap RatMap.extend
    congr
  have hx := (hl A hA ψ (F.extend A) y hy).2.2
  rw [ModuliCoordinates.value,hg] at hx
  exact hx

end UniformSmallPoints
