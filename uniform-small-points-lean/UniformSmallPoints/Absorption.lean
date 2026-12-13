import UniformSmallPoints.Canonical
import UniformSmallPoints.Northcott
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Absorption and uniformity (§5)

We separate the numerical estimates from the arithmetic. The coefficient of the
vanishing error is allowed to depend on the sampling length after it is fixed.
The size threshold does not depend on the additive constant.
-/

noncomputable section
namespace UniformSmallPoints

open Filter Topology

/-- Finite set error in Proposition 4.2. -/
def remainder (m : ℕ) : ℝ := Real.log (2 * (m : ℝ)) / m

theorem remainder_tendsTo_zero : Tendsto remainder atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hr := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul (2 : ℝ)
  rw [mul_zero] at hr
  refine hr.congr' (Eventually.of_forall ?_)
  intro m
  simp only [Function.comp_apply, id, remainder, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Choose the sampling length. `A` is fixed before the choice. -/
theorem choose_length (A : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ A / k ≤ 1 / (6 : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (6 * A) 0)
  have hpos : 0 < k := Nat.cast_pos (α := ℝ) |>.mp ((le_max_right _ _).trans_lt hk)
  exact ⟨k, hpos, (div_le_iff₀ (by positivity : 0 < (k : ℝ))).mpr
    (by linarith [(le_max_left _ _).trans_lt hk])⟩

theorem choose_delta (B : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ B * δ ≤ 1/6 := by
  have hp : 0 < 6 * max B 1 := by positivity
  refine ⟨1 / (6 * max B 1), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hp]
    linarith [le_max_right B 1]
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith [le_max_left B 1]

/-- Joint choice, including all size thresholds. -/
theorem choose_parameters (A : ℝ) (B C : ℕ → ℝ) (m₀ : ℕ → ℕ) :
    ∃ (k : ℕ) (δ : ℝ) (m₁ : ℕ), 1 ≤ k ∧ 0 < δ ∧ δ ≤ 1 ∧ m₀ k ≤ m₁ ∧
      ∀ m ≥ m₁, A / k + B k * δ + C k * remainder m ≤ 1/2 := by
  obtain ⟨k, hk, hk'⟩ := choose_length A
  obtain ⟨δ, hδ, hδ', hδ''⟩ := choose_delta (B k)
  have ht := remainder_tendsTo_zero.const_mul (C k)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/6)))
  refine ⟨k, δ, max (m₀ k) N, hk, hδ, hδ', le_max_left _ _, ?_⟩
  intro m hm
  have := hN m ((le_max_right _ _).trans hm)
  linarith

/-- `L` stands for the interpolation coefficient, `A` for the field and bad-prime
cost, and `B` for the determinant error. The abc coefficient `c` can vary. -/
theorem combine_estimates {d k : ℕ} {H ρ R col L A B c δ I C err : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (lower : H ≤ L * ρ + I)
    (upper : ρ ≤ (4*c / k) * R + 24*c * col + C)
    (costBound : R ≤ A * H)
    (detBound : col ≤ 2 * (d : ℝ) * δ * H + B * err * H) :
    H ≤ (4*c*L*A / k + 48*c*d*L*δ + 24*c*L*B*err) * H + (L*C + I) := by
  refine lower.trans ?_
  have hs := upper.trans (add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left costBound (show 0 ≤ 4*c/(k : ℝ) by positivity))
    (mul_le_mul_of_nonneg_left detBound (show 0 ≤ 24*c by positivity))) C)
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hs hL) I).trans_eq (by ring)

theorem absorb {H a C : ℝ} (hH : 0 ≤ H) (ha : a ≤ 1/2) (h : H ≤ a * H + C) :
    H ≤ 2 * C := by
  linarith [mul_le_mul_of_nonneg_right ha hH]

/-- The last step with all quantifiers explicit. It is enough to test sets
of one fixed size; larger sets contain such a subset. -/
theorem northcott_finish (D m : ℕ) (B C : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      ∀ (P : PLine K → Prop) (H : ℝ), (∀ x, P x → pointHeight x ≤ B * H) →
        (∀ S : Finset (PLine K), S.card = m → (∀ x ∈ S, P x) → H ≤ C) →
        AtMost P M := by
  obtain ⟨N, hN⟩ := uniformNorthcott D (B * C)
  refine ⟨max 1 (max m N), le_max_left _ _, ?_⟩
  intro K _ _ hK P H hp large S hS
  apply le_trans _ (le_max_right 1 (max m N))
  by_cases hm : m ≤ S.card
  · obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq hm
    have hH := large T ht fun x hx ↦ hS x (hT hx)
    exact le_trans (hN K hK S fun x hx ↦
      (hp x (hS x hx)).trans (mul_le_mul_of_nonneg_left hH hB)) (le_max_right _ _)
  · exact (le_of_not_ge hm).trans (le_max_left _ _)

/-- This version is used for §6.4, where the large-height hypothesis excludes
even a single test set. -/
theorem exclude_test_set {X : Type*} {P : X → Prop} {m : ℕ}
    (hex : ∀ S : Finset X, S.card = m → (∀ x ∈ S, P x) → False) :
    AtMost P (m-1) := by
  intro S hS
  by_contra! h
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
  exact hex T ht fun x hx ↦ hS x (hT hx)

end UniformSmallPoints
