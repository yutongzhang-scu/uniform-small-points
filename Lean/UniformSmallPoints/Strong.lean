import UniformSmallPoints.Charts
/-! # Corollary 6.1 in homogeneous coordinates -/
noncomputable section
namespace UniformSmallPoints
open Finset Module Real
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  {d D M : ℕ} {δ : ℝ}

theorem strong_lang (hd : 2 ≤ d) (hD : 1 ≤ D) (P : Finset (Chart E d)) (hδ : 0 < δ)
    (h : UniformBound d D δ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ (F : RatMap K d) (x : PLine K), Wandering F x → ∀ h : ℝ, HasCharts P F h →
      c * (1 + h + F.resultantHeight) < F.hat x ∧
      c * (1 + h + log F.minimalResultant.absNorm) < F.hat x := by
  let A := ∑ p ∈ P, p.size
  have ha : 0 ≤ A := sum_nonneg (fun p _ ↦ p.size_nonneg)
  let B := 1 + A + (D:ℝ) * heightConstant d
  have ht := heightConstant_nonneg d
  have hb : 0 < B := by unfold B; positivity
  let c := (δ / (d:ℝ)^M) / B
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro K _ _ hK F x hw a hp
  have hm := moduli_height hp
  have hs := F.minimalScale_pos
  have ho : 1 ≤ F.minimalScale := (Classical.choose F.exists_minimal).one_le_scale
  have hr := F.resultantHeight_bound
  have h₀ : 0 ≤ heightConstant d * F.minimalScale := mul_nonneg ht hs.le
  have h₁ : F.resultantHeight ≤ (D:ℝ) * (heightConstant d * F.minimalScale) :=
    hr.trans (le_mul_of_one_le_left h₀ (Nat.one_le_cast.mpr hD))
  have h₂ : log F.minimalResultant.absNorm ≤ (D:ℝ) * (heightConstant d * F.minimalScale) := by
    have hx := (div_le_iff₀ (degree_pos K)).mp hr
    rw [mul_comm] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) h₀)
  have aux (r : ℝ) (h' : r ≤ (D:ℝ) * (heightConstant d * F.minimalScale)) :
      c * (1 + a + r) < F.hat x := by
    have hle : 1 + a + r ≤ B * F.minimalScale := by
      change a ≤ A * F.minimalScale at hm
      unfold B
      linarith
    apply (mul_le_mul_of_nonneg_left hle hc.le).trans_lt
    rw [← mul_assoc,show c*B = δ / (d:ℝ)^M from div_mul_cancel₀ _ hb.ne']
    exact (h.consequences hd hδ K hK F).2 x hw
  exact ⟨aux _ h₁,aux _ h₂⟩

/-- The relative degree variant, evaluated in the actual field of definition. -/
theorem degree_lang {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {r : ℕ} (hd : 2 ≤ d) (hδ : 0 < δ) (h : UniformBound d (D*r) δ M)
    (hK : finrank ℚ K ≤ D) (F : RatMap K d) (x : PLine L)
    (hw : Wandering (F.extend L) x) (hr : finrank K (pointField K x) ≤ r) :
    let A := pointField K x
    let _ : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (x₀ x)).isIntegral
    let _ : NumberField A := NumberField.of_module_finite K A
    ∃ y : PLine A, extendPoint L y = x ∧
      δ / (d:ℝ)^M * (F.extend A).minimalScale < (F.extend A).hat y := by
  intro A _ _
  obtain ⟨y,he⟩ := point_defined K x
  have hc : Function.Semiconj (extendPoint L) (F.extend A) (F.extend L) := by
    rw [← F.extend_tower A]; exact RatMap.extend_semiconj _
  have hA : finrank ℚ A ≤ D*r := by
    rw [← finrank_mul_finrank ℚ K A]; exact Nat.mul_le_mul hK hr
  refine ⟨y,he,(h.consequences hd hδ A hA (F.extend A)).2 y ?_⟩
  intro hp
  have ht := (semiconj_preperiodic hc extend_inj y).mpr hp
  rw [he] at ht
  exact hw ht

end UniformSmallPoints
