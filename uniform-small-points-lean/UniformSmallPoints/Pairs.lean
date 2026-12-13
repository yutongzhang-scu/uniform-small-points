import UniformSmallPoints.Collision

/-! # Ordered pair marginals for a uniform four-point sample -/

noncomputable section
namespace UniformSmallPoints

open Finset Function
open scoped BigOperators
variable {X : Type*} {s : Finset X} {k : ℕ}

def triangle (f : X → X → ℝ) (c a x : X) : ℝ := f c a + f c x + f a x

def edges (f : X → X → ℝ) (b c a x : X) : ℝ :=
  f b c + f b a + f b x + triangle f c a x

theorem edges_nonneg {f : X → X → ℝ} (hf : ∀ a b, 0 ≤ f a b) (b c a x : X) :
    0 ≤ edges f b c a x :=
  add_nonneg (add_nonneg (add_nonneg (hf _ _) (hf _ _)) (hf _ _))
    (add_nonneg (add_nonneg (hf _ _) (hf _ _)) (hf _ _))

section Erase
open Classical

theorem pairMean_erase (hs : 3 ≤ s.card) (f : X → X → ℝ) :
    (𝔼 b ∈ s, pairMean (s.erase b) f) = pairMean s f := by
  unfold pairMean
  rw [expect_erase_comm s (fun _ a t ↦ 𝔼 x ∈ t, f a x)]
  apply expect_congr rfl
  intro a ha
  apply expect_erase_marginal
  rw [card_erase_of_mem ha]
  omega

theorem triangle_expect (hs : 3 ≤ s.card) (f : X → X → ℝ) :
    (𝔼 c ∈ s, 𝔼 a ∈ s.erase c, 𝔼 x ∈ (s.erase c).erase a, triangle f c a x) =
      3 * pairMean s f := by
  have h (c : X) (hc : c ∈ s) :
      (𝔼 a ∈ s.erase c, 𝔼 x ∈ (s.erase c).erase a, triangle f c a x) =
        (𝔼 a ∈ s.erase c, f c a) + (𝔼 a ∈ s.erase c, f c a) + pairMean (s.erase c) f := by
    have h₂ : 2 ≤ (s.erase c).card := by rw [card_erase_of_mem hc]; omega
    simp only [triangle, expect_add_distrib, expect_erase_marginal h₂]
    congr 2
    exact expect_congr rfl fun a ha ↦ expect_const (erase_nonempty h₂ ha) _
  rw [expect_congr rfl h, expect_add_distrib, expect_add_distrib, pairMean_erase hs]
  change pairMean s f + pairMean s f + pairMean s f = _
  ring

theorem edges_expect (hs : 4 ≤ s.card) (f : X → X → ℝ) :
    (𝔼 b ∈ s, 𝔼 c ∈ s.erase b, 𝔼 a ∈ (s.erase b).erase c,
      𝔼 x ∈ ((s.erase b).erase c).erase a, edges f b c a x) = 6 * pairMean s f := by
  have h (b : X) (hb : b ∈ s) :
      (𝔼 c ∈ s.erase b, 𝔼 a ∈ (s.erase b).erase c,
        𝔼 x ∈ ((s.erase b).erase c).erase a, edges f b c a x) =
        3 * (𝔼 c ∈ s.erase b, f b c) + 3 * pairMean (s.erase b) f := by
    have h₃ : 3 ≤ (s.erase b).card := by rw [card_erase_of_mem hb]; omega
    have h₂ : 2 ≤ (s.erase b).card := by omega
    have h' (c : X) (hc : c ∈ s.erase b) :
        (𝔼 a ∈ (s.erase b).erase c, 𝔼 x ∈ ((s.erase b).erase c).erase a,
          edges f b c a x) =
        f b c + (𝔼 a ∈ (s.erase b).erase c, f b a) + (𝔼 a ∈ (s.erase b).erase c, f b a) +
          (𝔼 a ∈ (s.erase b).erase c, 𝔼 x ∈ ((s.erase b).erase c).erase a, triangle f c a x) := by
      have h₂' : 2 ≤ ((s.erase b).erase c).card := by rw [card_erase_of_mem hc]; omega
      simp only [edges, expect_add_distrib, expect_erase_marginal h₂']
      have e (g : X → ℝ) :
          (𝔼 a ∈ (s.erase b).erase c, 𝔼 _x ∈ ((s.erase b).erase c).erase a, g a) =
            𝔼 a ∈ (s.erase b).erase c, g a :=
        expect_congr rfl fun a ha ↦ expect_const (erase_nonempty h₂' ha) _
      rw [e (f b), expect_const (erase_nonempty h₂ hc)]
    rw [expect_congr rfl h', expect_add_distrib, expect_add_distrib, expect_add_distrib,
      expect_erase_marginal h₂, triangle_expect h₃]
    ring
  rw [expect_congr rfl h, expect_add_distrib, ← mul_expect, ← mul_expect,
    pairMean_erase (by omega : 3 ≤ s.card)]
  change 3 * pairMean s f + 3 * pairMean s f = _
  ring

theorem edges_grid_expect (hs : 4 ≤ s.card) (k : ℕ) (f : X → X → ℝ) :
    (𝔼 b ∈ s, 𝔼 c ∈ s.erase b, 𝔼 a ∈ (s.erase b).erase c,
      𝔼 x ∈ grid k (((s.erase b).erase c).erase a), ∑ i, edges f b c a (x i)) =
      6 * k * pairMean s f := by
  simp_rw [expect_sum_comm]
  have h (i : Fin k) :
      (𝔼 b ∈ s, 𝔼 c ∈ s.erase b, 𝔼 a ∈ (s.erase b).erase c,
        𝔼 x ∈ grid k (((s.erase b).erase c).erase a), edges f b c a (x i)) =
      6 * pairMean s f := by
    rw [← edges_expect hs]
    refine expect_congr rfl fun b hb ↦ expect_congr rfl fun c hc ↦ expect_congr rfl fun a ha ↦ ?_
    apply grid_expect _ i (edges f b c a)
    apply erase_nonempty _ ha
    rw [card_erase_of_mem hc, card_erase_of_mem hb]
    omega
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Erase
end UniformSmallPoints
