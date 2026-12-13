import UniformSmallPoints.Radical

/-! # The configuration inequality (Proposition 3.1 and §6 variants) -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Classical NumberField
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {k D : ℕ}

theorem charge_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ charge ℚ K := by
  apply div_nonneg _ (degree_pos K).le
  apply finsum_nonneg
  intro v
  have hh : 1 ≤ (v.asIdeal.ramificationIdx (𝓞 ℚ) : ℝ) :=
    Nat.one_le_cast.mpr (v.asIdeal.ramificationIdx_pos (𝓞 ℚ))
  exact mul_nonneg (sub_nonneg.mpr hh)
    (Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le))

theorem affine_expect {X : Type*} {s : Finset X} (hs : s.Nonempty) (r a b : ℝ)
    (f : X → ℝ) :
    (𝔼 x ∈ s, (r * (a + f x) + b)) = r * (a + 𝔼 x ∈ s, f x) + b := by
  rw [expect_add_distrib, ← mul_expect, expect_add_distrib, expect_const hs, expect_const hs]

theorem meanKept_le {P : MvPolynomial (Fin (k+1)) ℚ} {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (B : Finset (PrimePlace K)) {T : Finset (PLine K)} (hm : 4 ≤ T.card)
    (abc : ∀ A : Fin (k+1+1) → K, ∑ i, A i = 0 → (∀ i, A i ≠ 0) →
      MvPolynomial.aeval (A ∘ Fin.castSucc) P ≠ 0 →
      tupleHeight A ≤ r * radical A + C) :
    meanKept (pullPolynomial P) T ≤ r * (weight B + 6 * k * collision B T) + C := by
  unfold meanKept collision
  rw [← edges_grid_expect hm, ← affine_expect (card_pos.mp (by omega : 0 < T.card))]
  refine expect_le_expect fun b hb ↦ ?_
  have hb' := card_erase_of_mem hb
  have hd : (fun a b : PLine K ↦ Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (PLine K)) := Subsingleton.elim _ _
  have er (s : Finset (PLine K)) (a : PLine K) :
      @Finset.erase _ (fun x y ↦ Classical.propDecidable (x=y)) s a = s.erase a := by
    rw [hd]
  simp only [er]
  rw [← affine_expect (erase_nonempty (by omega) hb)]
  refine expect_le_expect fun c hc ↦ ?_
  have hc' := card_erase_of_mem hc
  rw [← affine_expect (erase_nonempty (by omega) hc)]
  refine expect_le_expect fun a ha ↦ ?_
  rw [← affine_expect (grid_nonempty k (erase_nonempty (by omega) ha))]
  refine expect_le_expect fun x hx ↦ sample_le hr hC B abc ?_
  exact fun i ↦ four_mem hc ha (mem_grid.mp hx i)

def configThreshold (P : MvPolynomial (Fin (k+1)) ℚ) : ℕ :=
  3 + max 1 (4 * (pullPolynomial P).totalDegree)

theorem config_generic (hk : 1 ≤ k) {P : MvPolynomial (Fin (k+1)) ℚ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous P.totalDegree) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (B : Finset (PrimePlace K)) {T : Finset (PLine K)} (hm : configThreshold P ≤ T.card)
    (abc : ∀ A : Fin (k+1+1) → K, ∑ i, A i = 0 → (∀ i, A i ≠ 0) →
      MvPolynomial.aeval (A ∘ Fin.castSucc) P ≠ 0 →
      tupleHeight A ≤ r * radical A + C) :
    rho T ≤ 4*r/k * weight B + 24*r * collision B T + 4*C/k := by
  unfold configThreshold at hm
  have hm' : 4 ≤ T.card := by omega
  have h := (retained (pullPolynomial_ne hp hh) hm' (by omega)).trans (meanKept_le hr hC B hm' abc)
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)/4 by positivity)
  exact h.trans_eq (by field_simp; ring)

/-- The bounded-degree configuration inequality with the constants 8 and 48. -/
theorem configuration (abc : HigherABC D) (hk : 1 ≤ k) :
    ∃ (m₀ : ℕ) (C : ℝ), 4 ≤ m₀ ∧ 0 ≤ C ∧
      ∀ (E : Type) [Field E] [NumberField E], Module.finrank ℚ E ≤ D →
        ∀ (B : Finset (PrimePlace E)) (T : Finset (PLine E)), m₀ ≤ T.card →
          rho T ≤ 8 / (k : ℝ) * (weight B + charge ℚ E) + 48 * collision B T + C := by
  obtain ⟨P, C, hp, hh, ha⟩ := abc (k+1) (by omega)
  refine ⟨configThreshold P, 4 * |C| / k, by unfold configThreshold; omega, by positivity, ?_⟩
  intro E _ _ hE B T hm
  have hn := charge_nonneg E
  apply (config_generic hk hp hh (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ 2 * charge ℚ E + |C|) B hm ?_).trans_eq
  · ring
  intro A hs hz he
  exact (ha E hE A hs hz he).trans (by linarith [le_abs_self C])

/-- Same threshold for every choice of the exponent in the unbounded-degree case. -/
theorem configuration_varying (abc : VaryingABC) (hk : 1 ≤ k) :
    ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ u : ℝ, 0 < u → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (E : Type) [Field E] [NumberField E],
        ∀ (B : Finset (PrimePlace E)) (T : Finset (PLine E)), m₀ ≤ T.card →
          rho T ≤ 8 / (k : ℝ) * weight B + 48 * collision B T + C * cost u E := by
  obtain ⟨P, hp, hh, ha⟩ := abc (k+1) (by omega)
  refine ⟨configThreshold P, by unfold configThreshold; omega, ?_⟩
  intro u hu
  obtain ⟨C,h⟩ := ha u hu
  refine ⟨4 * |C| / k, by positivity, ?_⟩
  intro E _ _ B T hm
  have hn := zero_le_one.trans (cost_ge_one E hu)
  apply (config_generic hk hp hh (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg (abs_nonneg C) hn) B hm ?_).trans_eq
  · ring
  intro A hs hz he
  exact (h E A hs hz he).trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self C) hn) _)

end UniformSmallPoints
