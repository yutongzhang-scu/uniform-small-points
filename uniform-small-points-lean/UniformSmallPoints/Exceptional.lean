import UniformSmallPoints.Shared
import UniformSmallPoints.Telescope
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! # Retaining height away from the exceptional hypersurface

Couple the two grids by a transposition. For each fixed pair of anchors both
samples are regular with probability at least one half. Their quotient
already controls the desired height, so the retained estimate in §3 holds
with no additive loss.
-/

noncomputable section
namespace UniformSmallPoints

open Finset Function MvPolynomial
open scoped BigOperators
variable {k : ℕ} {X K : Type} [Field K] [NumberField K]

open Classical in
def bad (Q : MvPolynomial (Fin k) ℚ) (z : Fin k → K) : ℝ :=
  if aeval z Q = 0 then 1 else 0

open Classical in
def kept (Q : MvPolynomial (Fin k) ℚ) (z : Fin k → K) : ℝ :=
  if aeval z Q = 0 then 0 else absoluteHeight (∏ i, z i)

theorem kept_nonneg (Q : MvPolynomial (Fin k) ℚ) (z : Fin k → K) : 0 ≤ kept Q z := by
  unfold kept
  split
  · exact le_rfl
  · exact absoluteHeight_nonneg _

theorem grid_bad {Q : MvPolynomial (Fin k) ℚ} (hq : Q ≠ 0) (s : Finset K) :
    (𝔼 z ∈ grid k s, bad Q z) ≤ (Q.totalDegree : ℝ) / s.card := by
  classical
  let φ := algebraMap ℚ K
  have hn : MvPolynomial.map φ Q ≠ 0 :=
    fun hz ↦ hq (MvPolynomial.map_injective φ φ.injective (hz.trans (map_zero _).symm))
  have hd : (MvPolynomial.map φ Q).totalDegree = Q.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective _ φ.injective]
  have h := NNRat.cast_le (K := ℝ) |>.mpr (schwartz_zippel_totalDegree hn s)
  rw [hd] at h
  simp only [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow] at h
  have he (z : Fin k → K) : aeval z Q = eval z (MvPolynomial.map φ Q) := by
    rw [eval_map]
    rfl
  simp only [expect_eq_sum_div_card, bad, he, sum_boole, card_grid, Nat.cast_pow]
  exact h

section Anchors
variable [DecidableEq X] {s : Finset X} {u : X → K} {Q : MvPolynomial (Fin k) ℚ}

def draws (u : X → K) (a : X) (x : Fin k → X) : Fin k → K :=
  fun i ↦ u (x i) / u a

theorem draws_bad (hq : Q ≠ 0) (hs : 2 ≤ s.card) (hd : 4*Q.totalDegree ≤ s.card - 1)
    (hu : ∀ x ∈ s, u x ≠ 0) (hi : Set.InjOn u s) {a : X} (ha : a ∈ s) :
    (𝔼 x ∈ grid k (s.erase a), bad Q (draws u a x)) ≤ 1/4 := by
  classical
  let φ : X → K := fun y ↦ u y / u a
  have hf : Set.InjOn φ (s.erase a) := by
    intro x hx y hy he
    exact hi (mem_erase.mp hx).2 (mem_erase.mp hy).2 (div_left_inj' (hu _ ha) |>.mp he)
  change (𝔼 x ∈ grid k (s.erase a), bad Q (φ ∘ x)) ≤ _
  rw [grid_map hf (bad Q)]
  apply (grid_bad hq _).trans
  rw [card_image_of_injOn hf, card_erase_of_mem ha]
  have hh : 0 < ((s.card - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s.card - 1 by omega)
  rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 4), one_mul, mul_comm]
  exact_mod_cast hd

theorem kept_step (hq : Q ≠ 0) (hs : 2 ≤ s.card) (hd : 4*Q.totalDegree ≤ s.card - 1)
    (hu : ∀ x ∈ s, u x ≠ 0) (hi : Set.InjOn u s) {a y : X} (ha : a ∈ s) (hy : y ∈ s.erase a) :
    (k : ℝ) * absoluteHeight (u y / u a) / 2 ≤
      (𝔼 x ∈ grid k (s.erase a), kept Q (draws u a x)) +
      (𝔼 x ∈ grid k (s.erase y), kept Q (draws u y x)) := by
  classical
  have hy' := (mem_erase.mp hy).2
  let H := (k : ℝ) * absoluteHeight (u y / u a)
  have hn : 0 ≤ H := mul_nonneg (by positivity) (absoluteHeight_nonneg _)
  let f := fun x : Fin k → X ↦ draws u a x
  let g := fun x : Fin k → X ↦ draws u y (Equiv.swap a y ∘ x)
  have hf : (𝔼 x ∈ grid k (s.erase a), bad Q (f x)) ≤ 1/4 :=
    draws_bad hq hs hd hu hi ha
  have hg : (𝔼 x ∈ grid k (s.erase a), bad Q (g x)) ≤ 1/4 := by
    rw [show (fun x ↦ bad Q (g x)) =
        (fun x ↦ bad Q (draws u y (Equiv.swap a y ∘ x))) from rfl,
      swap_grid_expect ha hy' (fun w ↦ bad Q (draws u y w))]
    exact draws_bad hq hs hd hu hi hy'
  rw [← swap_grid_expect ha hy' (fun w ↦ kept Q (draws u y w)), ← expect_add_distrib]
  calc
    _ ≤ H * (𝔼 x ∈ grid k (s.erase a), (1 - bad Q (f x) - bad Q (g x))) := by
      rw [expect_sub_distrib, expect_sub_distrib,
        expect_const (grid_nonempty k (erase_nonempty hs ha))]
      change H / 2 ≤ _
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) hn
    _ ≤ _ := by
      rw [mul_expect]
      apply expect_le_expect
      intro x hx
      change _ ≤ kept Q (f x) + kept Q (g x)
      have hp := add_nonneg (kept_nonneg Q (f x)) (kept_nonneg Q (g x))
      by_cases h₁ : aeval (f x) Q = 0
      · apply le_trans _ hp
        unfold bad
        rw [ite_eq_left h₁]
        split <;> linarith
      by_cases h₂ : aeval (g x) Q = 0
      · apply le_trans _ hp
        simp only [bad, ite_eq_right h₁, ite_eq_left h₂, sub_zero, sub_self, mul_zero, le_refl]
      simp only [bad, kept, ite_eq_right h₁, ite_eq_right h₂, sub_zero, mul_one]
      apply le_trans _ (height_div _ _)
      change H ≤ absoluteHeight (sampleProduct u a x / sampleProduct u y (Equiv.swap a y ∘ x))
      rw [quotient_swap ha hy hu hx, height_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _))
        (absoluteHeight_nonneg _)

theorem kept_anchor (hq : Q ≠ 0) (hs : 2 ≤ s.card) (hd : 4*Q.totalDegree ≤ s.card - 1)
    (hu : ∀ x ∈ s, u x ≠ 0) (hi : Set.InjOn u s) :
    k / (4 : ℝ) * (𝔼 a ∈ s, 𝔼 y ∈ s.erase a, absoluteHeight (u y / u a)) ≤
      𝔼 a ∈ s, 𝔼 x ∈ grid k (s.erase a), kept Q (draws u a x) := by
  let F (a : X) := 𝔼 x ∈ grid k (s.erase a), kept Q (draws u a x)
  have av : k / (2 : ℝ) * (𝔼 a ∈ s, 𝔼 y ∈ s.erase a, absoluteHeight (u y / u a)) ≤
      𝔼 a ∈ s, 𝔼 y ∈ s.erase a, (F a + F y) := by
    rw [mul_expect]
    apply expect_le_expect
    intro a ha
    rw [mul_expect]
    refine expect_le_expect fun y hy ↦ ?_
    rw [div_mul_eq_mul_div]
    exact kept_step hq hs hd hu hi ha hy
  have he : (𝔼 a ∈ s, 𝔼 y ∈ s.erase a, (F a + F y)) =
      (𝔼 a ∈ s, F a) + (𝔼 a ∈ s, F a) := by
    simp_rw [expect_add_distrib]
    rw [expect_erase_marginal hs]
    congr 1
    exact expect_congr rfl fun a ha ↦ expect_const (erase_nonempty hs ha) (F a)
  rw [he] at av
  change _ ≤ 𝔼 a ∈ s, F a
  linarith

end Anchors

open Classical in
def meanKept (Q : MvPolynomial (Fin k) ℚ) (T : Finset (PLine K)) : ℝ :=
  𝔼 b ∈ T, 𝔼 c ∈ T.erase b, 𝔼 a ∈ (T.erase b).erase c,
    𝔼 x ∈ grid k (((T.erase b).erase c).erase a), kept Q (cross a b c ∘ x)

/-- The retained-height inequality in Proposition 3.1, with zero additive loss. -/
theorem retained {Q : MvPolynomial (Fin k) ℚ} (hq : Q ≠ 0)
    {T : Finset (PLine K)} (hm : 4 ≤ T.card) (hd : 4 * Q.totalDegree ≤ T.card - 3) :
    k / (4 : ℝ) * rho T ≤ meanKept Q T := by
  classical
  unfold rho meanKept
  rw [mul_expect]
  refine expect_le_expect fun b hb ↦ ?_
  rw [mul_expect]
  refine expect_le_expect fun c hc ↦ ?_
  have hs : ((T.erase b).erase c).card = T.card - 2 := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb]
    omega
  have hu : ∀ x ∈ (T.erase b).erase c, ratio b c x ≠ 0 := by
    intro x hx
    obtain ⟨hxc, hx'⟩ := mem_erase.mp hx
    exact div_ne_zero (bracket_ne (mem_erase.mp hx').1) (bracket_ne hxc)
  have hi : Set.InjOn (ratio b c) ((T.erase b).erase c) := by
    intro x hx y hy
    exact ratio_inj (mem_erase.mp hc).1.symm (mem_erase.mp hx).1 (mem_erase.mp hy).1
  simp_rw [Function.comp_def, cross_div]
  exact kept_anchor hq (by omega) (by omega) hu hi

end UniformSmallPoints
