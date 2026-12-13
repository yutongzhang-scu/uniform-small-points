import UniformSmallPoints.Pairs

/-! # Uniform subsampling by repeated erasure -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Classical
open scoped BigOperators
variable {X : Type} {n : ℕ}

theorem enumerate [DecidableEq X] {T : Finset X} (h : T.card = n) :
    ∃ x : Fin n → X, Injective x ∧ T = univ.image x := by
  let e := T.equivFinOfCardEq h
  let x := Subtype.val ∘ e.symm
  refine ⟨x, Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext y
  constructor
  · intro hy
    exact mem_image.mpr ⟨e ⟨y,hy⟩,mem_univ _,by simp [x]⟩
  · intro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (e.symm i).property

theorem subsample_le (f : X → X → ℝ) (g : X → ℝ) (a b : ℝ) (hn : 2 ≤ n)
    (h : ∀ S : Finset X, S.card = n → pairMean S f ≤ a * (𝔼 x ∈ S, g x) + b)
    (T : Finset X) (ht : n ≤ T.card) :
    pairMean T f ≤ a * (𝔼 x ∈ T, g x) + b := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases ht.eq_or_lt with he|he
    · exact h _ he.symm
    have hh : 3 ≤ T.card := by omega
    have h' (y : X) (hy : y ∈ T) := ih (T.erase y) (erase_ssubset hy)
      (by rw [card_erase_of_mem hy]; omega)
    have ha := expect_le_expect h'
    rwa [pairMean_erase hh, expect_add_distrib, ← mul_expect,
      expect_erase_marginal (by omega : 2 ≤ T.card), expect_const (card_pos.mp (by omega))] at ha

theorem subsample_ge {T : Finset X} (g : X → ℝ) (a b : ℝ) (hn : 1 ≤ n)
    (h : ∀ S ⊆ T, S.card = n → a ≤ b * (𝔼 x ∈ S, g x)) (ht : n ≤ T.card) :
    a ≤ b * (𝔼 x ∈ T, g x) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases ht.eq_or_lt with he|he
    · exact h _ (Subset.refl _) he.symm
    have hh : 2 ≤ T.card := by omega
    have h' (y : X) (hy : y ∈ T) := ih (T.erase y) (erase_ssubset hy)
      (fun S hS ↦ h S (hS.trans (erase_subset _ _))) (by rw [card_erase_of_mem hy]; omega)
    have ha := le_expect (card_pos.mp (by omega : 0 < T.card)) h'
    rwa [← mul_expect,expect_erase_marginal hh] at ha

end UniformSmallPoints
