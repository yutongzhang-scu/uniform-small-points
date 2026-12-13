import UniformSmallPoints.CrossRatio
import Mathlib.Algebra.Module.BigOperators

/-! # Uniform sampling without replacement, and the independent grid -/

noncomputable section
namespace UniformSmallPoints

open Finset Function
open scoped BigOperators

variable {X Y : Type*} {s : Finset X} {k : ℕ}

def grid (k : ℕ) (s : Finset X) : Finset (Fin k → X) :=
  Fintype.piFinset (fun _ : Fin k ↦ s)

@[simp] theorem mem_grid {x : Fin k → X} : x ∈ grid k s ↔ ∀ i, x i ∈ s :=
  Fintype.mem_piFinset

@[simp] theorem card_grid (k : ℕ) (s : Finset X) : (grid k s).card = s.card ^ k :=
  Fintype.card_piFinset_const _ _

theorem grid_nonempty (k : ℕ) (hs : s.Nonempty) : (grid k s).Nonempty :=
  card_pos.mp (by rw [card_grid]; exact pow_pos hs.card_pos _)

theorem grid_expect (hs : s.Nonempty) (i : Fin k) (f : X → ℝ) :
    (𝔼 x ∈ grid k s, f (x i)) = 𝔼 a ∈ s, f a := by
  have h : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_grid, grid, Fintype.sum_piFinset_apply,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow]
  have hk : k ≠ 0 := (Nat.zero_le i.val).trans_lt i.isLt |>.ne'
  rw [div_eq_div_iff (by positivity) h.ne', mul_right_comm, pow_sub_one_mul hk, mul_comm]

theorem grid_map {φ : X → Y} (hf : Set.InjOn φ s) (g : (Fin k → Y) → ℝ)
    [DecidableEq Y] :
    (𝔼 x ∈ grid k s, g (φ ∘ x)) = 𝔼 y ∈ grid k (s.image φ), g y := by
  classical
  apply expect_nbij (fun x ↦ φ ∘ x)
  · intro x hx
    exact mem_grid.mpr fun i ↦ mem_image_of_mem φ (mem_grid.mp hx i)
  · exact fun _ _ ↦ rfl
  · intro x hx y hy he
    exact funext fun i ↦ hf (mem_grid.mp hx i) (mem_grid.mp hy i) (congrFun he i)
  · intro z hz
    have he : ∀ i, ∃ u ∈ s, φ u = z i := fun i ↦ mem_image.mp (mem_grid.mp hz i)
    choose u hu h using he
    exact ⟨u, mem_grid.mpr hu, funext h⟩

section Erase
variable [DecidableEq X]

theorem erase_nonempty {a : X} (hs : 2 ≤ s.card) (ha : a ∈ s) :
    (s.erase a).Nonempty := by
  rw [← card_pos, card_erase_of_mem ha]
  omega

theorem expect_erase_swap (s : Finset X) (f : X → X → ℝ) :
    (𝔼 a ∈ s, 𝔼 b ∈ s.erase a, f a b) = 𝔼 b ∈ s, 𝔼 a ∈ s.erase b, f a b := by
  have aux (g : X → X → ℝ) :
      (𝔼 a ∈ s, 𝔼 b ∈ s.erase a, g a b) =
        ((∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else g a b) / ((s.card - 1 : ℕ) : ℝ)) / s.card := by
    rw [expect_eq_sum_div_card, sum_div (s := s) (f := fun a ↦ ∑ b ∈ s, if a = b then 0 else g a b)]
    congr 1
    refine sum_congr rfl fun a ha ↦ ?_
    rw [expect_eq_sum_div_card, card_erase_of_mem ha]
    congr 1
    rw [← sum_erase_add _ (fun b ↦ if a = b then 0 else g a b) ha, ite_eq_left rfl, add_zero]
    exact sum_congr rfl fun b hb ↦ (ite_eq_right (Ne.symm (mem_erase.mp hb).1)).symm
  rw [aux f, aux (fun b a ↦ f a b), sum_comm]
  congr 2
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by simp only [eq_comm (a := a)]

theorem expect_erase_marginal (hs : 2 ≤ s.card) (f : X → ℝ) :
    (𝔼 a ∈ s, 𝔼 b ∈ s.erase a, f b) = 𝔼 b ∈ s, f b := by
  rw [expect_erase_swap]
  exact expect_congr rfl fun b hb ↦ expect_const (erase_nonempty hs hb) _

theorem expect_erase_comm (s : Finset X) (f : X → X → Finset X → ℝ) :
    (𝔼 a ∈ s, 𝔼 b ∈ s.erase a, f a b ((s.erase a).erase b)) =
      𝔼 b ∈ s, 𝔼 a ∈ s.erase b, f a b ((s.erase b).erase a) := by
  rw [expect_erase_swap]
  refine expect_congr rfl fun b _ ↦ expect_congr rfl fun a _ ↦ ?_
  rw [erase_right_comm]

theorem swap_erase_mem {a b x : X} (ha : a ∈ s) (_hb : b ∈ s) (hx : x ∈ s.erase a) :
    Equiv.swap a b x ∈ s.erase b := by
  obtain ⟨hn, hm⟩ := mem_erase.mp hx
  by_cases he : x = b
  · subst x
    rw [Equiv.swap_apply_right]
    exact mem_erase.mpr ⟨Ne.symm hn, ha⟩
  · rw [Equiv.swap_apply_of_ne_of_ne hn he]
    exact mem_erase.mpr ⟨he, hm⟩

theorem swap_grid_expect {a b : X} (ha : a ∈ s) (hb : b ∈ s)
    (f : (Fin k → X) → ℝ) :
    (𝔼 x ∈ grid k (s.erase a), f (Equiv.swap a b ∘ x)) =
      𝔼 y ∈ grid k (s.erase b), f y := by
  refine expect_nbij' (fun x ↦ Equiv.swap a b ∘ x) (fun x ↦ Equiv.swap b a ∘ x)
    (fun x hx ↦ mem_grid.mpr fun i ↦ swap_erase_mem ha hb (mem_grid.mp hx i))
    (fun x hx ↦ mem_grid.mpr fun i ↦ swap_erase_mem hb ha (mem_grid.mp hx i))
    ?_ ?_ (fun _ _ ↦ rfl)
  all_goals
    intro x _
    ext i
    simp [Equiv.swap_comm b a]

end Erase
end UniformSmallPoints
