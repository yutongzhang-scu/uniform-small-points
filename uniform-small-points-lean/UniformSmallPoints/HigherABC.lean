import UniformSmallPoints.Northcott
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Arithmetic input (§2 and §6.4)

The proposition `SharpHigherABC` uses the quantifier order and normalizations of
`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` (openai/math, 0a7d702ba75d).
It is a hypothesis, never a local axiom. The two specializations are theorems.
-/

noncomputable section
namespace UniformSmallPoints

open NumberField IsDedekindDomain

abbrev PrimePlace (E : Type) [Field E] [NumberField E] := HeightOneSpectrum (𝓞 E)

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : PrimePlace E,
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

variable {ι E : Type} [Field E] [NumberField E]

def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

def primeWeight (v : PrimePlace E) : ℝ :=
  Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

def weight (B : Finset (PrimePlace E)) : ℝ := ∑ v ∈ B, primeWeight v

open Classical in
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : PrimePlace E,
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then 0 else primeWeight v

def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

def SharpHigherABC : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

/-- The hypothesis in §2. The polynomial and the constant are uniform in E. -/
def HigherABC (D : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (P : MvPolynomial (Fin n) ℚ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∀ (E : Type) [Field E] [NumberField E], Module.finrank ℚ E ≤ D →
        ∀ a : Fin (n+1) → E, ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
            tupleHeight a ≤ 2 * (radical a + charge ℚ E) + C

/-- The variant for fields of unbounded degree fixes the polynomial before `u`. -/
def VaryingABC : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∀ u : ℝ, 0 < u → ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E],
        ∀ a : Fin (n+1) → E, ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
            tupleHeight a ≤ 2 * radical a + C * cost u E

theorem ratioField_degree (F : Type) [Field F] [Algebra F E] [FiniteDimensional F E]
    (a : ι → E) : Module.finrank F (ratioField F a) ≤ Module.finrank F E :=
  Nat.le_of_dvd Module.finrank_pos (Module.finrank_dvd_finrank_right F (ratioField F a) E)

theorem cost_rat (u : ℝ) : cost u ℚ = 1 := by
  simp [cost, normalizedLogDiscriminant, Rat.numberField_discr]

theorem cost_ge_one (E : Type) [Field E] [NumberField E] {u : ℝ} (hu : 0 < u) :
    1 ≤ cost u E := by
  have he : 1 ≤ (Module.finrank ℚ E : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hdisc : 1 ≤ |(discr E : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero E)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow he hu.le)
    (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hdisc) (degree_pos E).le))

theorem charge_self (E : Type) [Field E] [NumberField E] : charge E E = 0 := by
  have h (v : PrimePlace E) : v.asIdeal.ramificationIdx (𝓞 E) = 1 :=
    Ideal.ramificationIdx_eq_one _ _
  unfold charge
  have hz : (fun w : PrimePlace E ↦
      ((w.asIdeal.ramificationIdx (𝓞 E) : ℝ) - 1) * Real.log w.asIdeal.absNorm) = 0 := by
    funext w
    rw [h w]
    simp
  apply (congrArg (fun t : PrimePlace E → ℝ ↦ finsum t / (Module.finrank ℚ E : ℝ)) hz).trans
  change (∑ᶠ _w : PrimePlace E, (0 : ℝ)) / _ = 0
  rw [finsum_zero, zero_div]

theorem SharpHigherABC.bounded (abc : SharpHigherABC) {D : ℕ} (hD : 1 ≤ D) :
    HigherABC D := by
  intro n hn
  obtain ⟨P, hp, hh, _, h⟩ := abc n hn 1 one_pos D hD
  obtain ⟨C, hc⟩ := h 1 one_pos
  refine ⟨P, C, hp, hh, ?_⟩
  intro F _ _ hF a ha hz hpa
  simpa [cost_rat, one_add_one_eq_two] using
    hc ℚ F a ha hz hpa ((ratioField_degree ℚ a).trans hF)

theorem SharpHigherABC.varying (abc : SharpHigherABC) : VaryingABC := by
  intro n hn
  obtain ⟨P, hp, hh, _, h⟩ := abc n hn 1 one_pos 1 le_rfl
  refine ⟨P, hp, hh, ?_⟩
  intro u hu
  obtain ⟨C, hc⟩ := h u hu
  refine ⟨C, ?_⟩
  intro F _ _ a ha hz hpa
  have he : Module.finrank F (ratioField F a) ≤ 1 := by
    simpa using ratioField_degree F a
  simpa [charge_self, one_add_one_eq_two] using hc F F a ha hz hpa he

end UniformSmallPoints
