import UniformSmallPoints.Sampling

/-! # Amplification with three shared reference points (Lemma 3.2)

We give a global proof by transposition. Swap the anchor a with a fresh y ≠ a,
and apply the same permutation to all samples. The quotient of the two products
is `(u y / u a)^(k+t)`, where t counts occurrences of y among the k samples.
This also deals with repeated draws.
-/

noncomputable section
namespace UniformSmallPoints

open Finset Function
open scoped BigOperators

variable {X K : Type*} [Field K] [NumberField K] {s : Finset X} {k : ℕ}

def sampleProduct (u : X → K) (a : X) (x : Fin k → X) : K := ∏ i, u (x i) / u a

section
variable [DecidableEq X] {u : X → K}

omit [NumberField K] in
theorem quotient_swap {a y : X} (ha : a ∈ s) (hy : y ∈ s.erase a)
    (hu : ∀ x ∈ s, u x ≠ 0) {x : Fin k → X} (hx : x ∈ grid k (s.erase a)) :
    sampleProduct u a x / sampleProduct u y (Equiv.swap a y ∘ x) =
      (u y / u a) ^ (k + (univ.filter fun i ↦ x i = y).card) := by
  have hna := hu a ha
  have hny := hu y (mem_erase.mp hy).2
  have h (i : Fin k) : u (x i) / u a / (u (Equiv.swap a y (x i)) / u y) =
      u y / u a * (if x i = y then u y / u a else 1) := by
    obtain ⟨hn, hm⟩ := mem_erase.mp (mem_grid.mp hx i)
    have hnx := hu _ hm
    by_cases he : x i = y
    · rw [ite_eq_left he, he, Equiv.swap_apply_right]
      field_simp
    · rw [ite_eq_right he, Equiv.swap_apply_of_ne_of_ne hn he]
      field_simp
  unfold sampleProduct
  rw [← prod_div_distrib]
  simp only [comp_apply, h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← prod_filter, pow_add]

theorem anchor_amplification (k : ℕ) (hs : 2 ≤ s.card) (hu : ∀ x ∈ s, u x ≠ 0) :
    k / (2 : ℝ) * (𝔼 a ∈ s, 𝔼 y ∈ s.erase a, absoluteHeight (u y / u a)) ≤
      𝔼 a ∈ s, 𝔼 x ∈ grid k (s.erase a), absoluteHeight (sampleProduct u a x) := by
  let F (a : X) := 𝔼 x ∈ grid k (s.erase a), absoluteHeight (sampleProduct u a x)
  have step (a : X) (ha : a ∈ s) (y : X) (hy : y ∈ s.erase a) :
      (k : ℝ) * absoluteHeight (u y / u a) ≤ F a + F y := by
    unfold F
    rw [← swap_grid_expect ha (mem_erase.mp hy).2, ← expect_add_distrib]
    apply le_expect (grid_nonempty k (erase_nonempty hs ha))
    intro x hx
    apply le_trans _ (height_div _ _)
    rw [quotient_swap ha hy hu hx, height_pow]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _))
      (absoluteHeight_nonneg _)
  have av : (k : ℝ) * (𝔼 a ∈ s, 𝔼 y ∈ s.erase a, absoluteHeight (u y / u a)) ≤
      𝔼 a ∈ s, 𝔼 y ∈ s.erase a, (F a + F y) := by
    rw [mul_expect]
    apply expect_le_expect
    intro a ha
    rw [mul_expect]
    exact expect_le_expect (step a ha)
  have he : (𝔼 a ∈ s, 𝔼 y ∈ s.erase a, (F a + F y)) =
      (𝔼 a ∈ s, F a) + (𝔼 a ∈ s, F a) := by
    simp_rw [expect_add_distrib]
    rw [expect_erase_marginal hs]
    congr 1
    exact expect_congr rfl fun a ha ↦ expect_const (erase_nonempty hs ha) (F a)
  rw [he] at av
  change _ ≤ 𝔼 a ∈ s, F a
  linarith

end

open Classical in
def meanProduct (k : ℕ) (T : Finset (PLine K)) : ℝ :=
  𝔼 b ∈ T, 𝔼 c ∈ T.erase b, 𝔼 a ∈ (T.erase b).erase c,
    𝔼 x ∈ grid k (((T.erase b).erase c).erase a), absoluteHeight (∏ i, cross a b c (x i))

/-- Lemma 3.2, exactly the sampling rule of the paper. -/
theorem shared (k : ℕ) {T : Finset (PLine K)} (hm : 4 ≤ T.card) :
    k / (2 : ℝ) * rho T ≤ meanProduct k T := by
  classical
  unfold rho meanProduct
  rw [mul_expect]
  refine expect_le_expect fun b hb ↦ ?_
  rw [mul_expect]
  refine expect_le_expect fun c hc ↦ ?_
  have hs : 2 ≤ ((T.erase b).erase c).card := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb]
    omega
  have hu : ∀ x ∈ (T.erase b).erase c, ratio b c x ≠ 0 := by
    intro x hx
    obtain ⟨hxc, hx'⟩ := mem_erase.mp hx
    exact div_ne_zero (bracket_ne (mem_erase.mp hx').1) (bracket_ne hxc)
  simp_rw [cross_div]
  exact anchor_amplification k hs hu

end UniformSmallPoints
