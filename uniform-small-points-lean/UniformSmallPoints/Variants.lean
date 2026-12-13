import UniformSmallPoints.Main

/-! # The fixed-field variant and Proposition 6.2 -/
noncomputable section
namespace UniformSmallPoints
open Finset Module
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

/-- The sublinear radical coefficient condition in §6.3, expressed as
arbitrarily small ratios on the subsequence of available lengths. -/
def WeakABC (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (c C : ℝ) (P : MvPolynomial (Fin (k+1)) ℚ),
    1 ≤ k ∧ 0 < c ∧ c / k ≤ ε ∧ P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
    ∀ a : Fin (k+1+1) → K, ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
      MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 → tupleHeight a ≤ c * radical a + C

theorem fixed_field (hd : 2 ≤ d) (abc : WeakABC K) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧
      ∀ F : RatMap K d, SmallBound F.hat F.minimalScale δ M := by
  let A := 4*interpFactor d*heightConstant d
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) (interpFactor_nonneg _))
    (heightConstant_nonneg _)
  obtain ⟨k,c,C,P,hk,hc,he,hp,hh,ha⟩ := abc (1/(6*(1+A))) (by positivity)
  have hs : 4*c*interpFactor d*heightConstant d/k ≤ 1/6 := by
    have h := (le_div_iff₀ (by positivity : 0 < 6*(1+A))).mp he
    rw [show 4*c*interpFactor d*heightConstant d/k = (c/k)*A by unfold A; ring]
    nlinarith [show 0 ≤ c/(k:ℝ) by positivity]
  obtain ⟨δ,m,hδ,hδ',hm,hm₀,hparam⟩ :=
    finish_parameters d k (configThreshold P) (heightConstant d) c hs
  obtain ⟨M,hM,hN⟩ := northcott_finish (finrank ℚ K) m (1 + heightConstant d)
    (2 * (interpFactor d * (4*|C|/k) + interpError d)) (by linarith [heightConstant_nonneg d])
  refine ⟨δ,M,hδ,hM,fun F ↦ F.transfer hd ?_⟩
  intro G hmin _
  refine hN K le_rfl _ G.scale (fun x hx ↦ G.small_ordinary hd hδ' hx) ?_
  intro S hs hS
  have ht : m ≤ (G.combined S).card := hs ▸ G.combined_lower S
  have hl := G.lower_configuration (S := S) (by omega)
  rw [G.minimalScale_eq (Conjugate.refl G) hmin] at hl
  have hup := config_generic hk hp hh hc.le (abs_nonneg C) G.badPlaces (T := G.combined S)
    (by omega) (fun a h₁ h₂ h₃ ↦ (ha a h₁ h₂ h₃).trans (add_le_add_right (le_abs_self _) _))
  exact absorb G.scale_pos.le (hparam _ ht)
    (combine_estimates hk (interpFactor_nonneg _) hc.le hl hup G.bad_cost
      (G.det_small hd (by omega) (G.small_combined hd hδ hS)))

/-- The order of the quantifiers matters: neither δ nor M depends on u. -/
def VariableBound (d : ℕ) : Prop :=
  ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧ ∀ u : ℝ, 0 < u → ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type) [Field K] [NumberField K] (F : RatMap K d),
      A * cost u K < F.minimalScale → SmallBound F.hat F.minimalScale δ M

theorem variable_field (hd : 2 ≤ d) (abc : VaryingABC) : VariableBound d := by
  obtain ⟨k,hk,h⟩ := choose_length (4*2*interpFactor d*heightConstant d)
  obtain ⟨m₀,h₀,hc⟩ := configuration_varying abc hk
  obtain ⟨δ,m,hδ,_,hm,hm₀,hparam⟩ := finish_parameters d k m₀ (heightConstant d) 2 h
  refine ⟨δ,m-1,hδ,by omega,?_⟩
  intro u hu
  obtain ⟨C,hC,ha⟩ := hc u hu
  have hL := interpFactor_nonneg d
  refine ⟨2 * (interpFactor d * C + |interpError d| + 1), by positivity,?_⟩
  intro K _ _ F hf
  apply F.transfer hd
  intro G hmin he
  apply exclude_test_set
  intro S hs hS
  have ht : m ≤ (G.combined S).card := hs ▸ G.combined_lower S
  have hl := G.lower_configuration (S := S) (by omega)
  rw [G.minimalScale_eq (Conjugate.refl G) hmin] at hl
  have hup := ha K G.badPlaces (G.combined S) (by omega)
  have hdet := G.det_small hd (by omega) (G.small_combined hd hδ hS)
  have hb := absorb G.scale_pos.le (hparam _ ht)
    (combine_estimates (c := 2) hk hL (by norm_num) hl (by norm_num; exact hup) G.bad_cost hdet)
  rw [← he] at hf
  have hcost := cost_ge_one K hu
  nlinarith [le_abs_self (interpError d),mul_le_mul_of_nonneg_left hcost (abs_nonneg (interpError d))]

end UniformSmallPoints
