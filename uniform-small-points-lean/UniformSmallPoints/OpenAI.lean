import UniformSmallPoints.Paper
import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc

/-! # The results with the arithmetic input discharged
The upstream theorem is used as a proof term, without a new axiom.
-/
noncomputable section
namespace UniformSmallPoints
open Module
variable {d D r k N : ℕ}

/-- Theorem B of openai/math. The definitions agree by reduction. -/
theorem openAI_sharp : SharpHigherABC :=
  OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc

theorem arithmetic_input (hD : 1 ≤ D) : HigherABC D := openAI_sharp.bounded hD

/-- Proposition 3.1. -/
theorem proposition_3_1 (hk : 1 ≤ k) (hD : 1 ≤ D) :
    ∃ (m₀ : ℕ) (C : ℝ), 4 ≤ m₀ ∧ 0 ≤ C ∧
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E ≤ D →
        ∀ (B : Finset (PrimePlace E)) (T : Finset (PLine E)), m₀ ≤ T.card →
          rho T ≤ 8 / (k : ℝ) * (weight B + charge ℚ E) + 48 * collision B T + C :=
  configuration (arithmetic_input hD) hk

/-- Theorem 1.1 in the finite-test-set formulation. -/
theorem uniform (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧ UniformBound d D δ M :=
  uniform_small_points hd (arithmetic_input hD)

/-- Theorem 1.1 and Corollary 1.2, including finiteness and both cardinalities. -/
theorem theorem_1_1_and_corollary_1_2 (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D → ∀ F : RatMap K d,
        {x | F.hat x ≤ δ * F.minimalScale}.Finite ∧
        {x | F.hat x ≤ δ * F.minimalScale}.ncard ≤ M ∧
        {x | Preperiodic F x}.Finite ∧ {x | Preperiodic F x}.ncard ≤ M ∧
        ∀ x, Wandering F x → δ / (d:ℝ)^M * F.minimalScale < F.hat x :=
  paper hd (arithmetic_input hD)

/-- Same statement for mathlib's rational function field K(X). -/
theorem ratFunc_small_points (hd : 2 ≤ d) (hD : 1 ≤ D) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧
      ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ (f : RatFunc K) (hf : degreeOfMap f = d),
        let F := ofRatFunc f (by omega : 0 < d) hf
        {x | F.hat x ≤ δ * F.minimalScale}.Finite ∧
        {x | F.hat x ≤ δ * F.minimalScale}.ncard ≤ M ∧
        {x | Preperiodic F x}.Finite ∧ {x | Preperiodic F x}.ncard ≤ M ∧
        ∀ x, Wandering F x → δ / (d:ℝ)^M * F.minimalScale < F.hat x := by
  obtain ⟨δ,M,hδ,hM,h⟩ := theorem_1_1_and_corollary_1_2 hd hD
  exact ⟨δ,M,hδ,hM,fun K _ _ hK f hf ↦ h K hK (ofRatFunc f (by omega) hf)⟩

/-- Corollary 6.1 with local and rational minimization at each prime. -/
theorem corollary_6_1 (hd : 2 ≤ d) (hD : 1 ≤ D) (ι : ModuliCoordinates d N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
    ∀ (φ : K →ₐ[ℚ] Qbar) (F : RatMap K d) (x : PLine K), Wandering F x →
      c * (1 + ι.value φ F + F.resultantHeight) < F.hat x ∧
      c * (1 + ι.value φ F + F.rationalResultantHeight) < F.hat x ∧
      c * (1 + ι.value φ F) < F.hat x := by
  obtain ⟨δ,M,hδ,_,h⟩ := uniform hd hD
  exact geometric_lang hd hδ h ι

/-- Section 6.2. The same M valid in degree D*r enters the double sum. -/
theorem relative_degree (hd : 2 ≤ d) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧ UniformBound d (D*r) δ M ∧
    ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ (F : RatMap K d) (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
        let S := {x : PLine L | Preperiodic (F.extend L) x ∧ finrank K (pointField K x) ≤ r}
        S.Finite ∧ S.ncard ≤ ∑ j ∈ Finset.range (M+1), ∑ i ∈ Finset.range j, (d^i + d^j) := by
  obtain ⟨δ,M,hδ,hM,h⟩ := uniform hd (Nat.mul_pos hD hr)
  refine ⟨δ,M,hδ,hM,h,?_⟩
  intro K _ _ hK F L _ _ _
  exact atMost_iff.mp (bounded_degree (L := L) hr hd hδ h hK F)

/-- Section 6.2, lower bound in terms of moduli height. -/
theorem relative_degree_lang (hd : 2 ≤ d) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (ι : ModuliCoordinates d N) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
      ∀ (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra.IsAlgebraic K L]
        (φ : L →ₐ[ℚ] Qbar) (F : RatMap K d) (x : PLine L),
        Wandering (F.extend L) x → finrank K (pointField K x) ≤ r →
        c * (1 + ι.value (φ.comp (IsScalarTower.toAlgHom ℚ K L)) F) < algHat F x := by
  obtain ⟨δ,M,hδ,_,h⟩ := uniform hd (Nat.mul_pos hD hr)
  exact geometric_degree_lang hd hδ h ι

/-- Proposition 6.2. The constants δ and M are chosen before u. -/
theorem proposition_6_2 (hd : 2 ≤ d) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧ ∀ u : ℝ, 0 < u → ∃ A : ℝ, 0 < A ∧
      ∀ (K : Type) [Field K] [NumberField K] (F : RatMap K d),
        A * cost u K < F.minimalScale →
          {x | F.hat x ≤ δ * F.minimalScale}.Finite ∧
          {x | F.hat x ≤ δ * F.minimalScale}.ncard ≤ M := by
  obtain ⟨δ,M,hδ,hM,h⟩ := variable_field hd openAI_sharp.varying
  refine ⟨δ,M,hδ,hM,fun u hu ↦ ?_⟩
  obtain ⟨A,hA,h⟩ := h u hu
  exact ⟨A,hA,fun K _ _ F hF ↦ atMost_iff.mp (h K F hF)⟩

end UniformSmallPoints
