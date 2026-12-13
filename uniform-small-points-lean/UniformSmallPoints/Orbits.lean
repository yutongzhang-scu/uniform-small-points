import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Push
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From the bound for small points to the two dynamical inequalities

The finite-test formulation of the bound avoids the value of `Set.ncard` on infinite sets.
All results in this file are independent of number fields.
-/

namespace UniformSmallPoints

open Finset Function

variable {X : Type*} {f : X → X} {x : X} {h : X → ℝ} {d M : ℕ} {H δ : ℝ}

/-- At most `M` elements satisfy `P`, tested on finite subsets. -/
def AtMost (P : X → Prop) (M : ℕ) : Prop :=
  ∀ S : Finset X, (∀ x ∈ S, P x) → S.card ≤ M

theorem atMost_iff {P : X → Prop} :
    AtMost P M ↔ {x | P x}.Finite ∧ {x | P x}.ncard ≤ M := by
  classical
  constructor
  · intro hM
    have bound (s : Set X) (hs : s ⊆ {x | P x}) (hf : s.Finite) : s.ncard ≤ M := by
      rw [Set.ncard_eq_toFinset_card _ hf]
      exact hM _ fun x hx ↦ hs (hf.mem_toFinset.mp hx)
    have hf : {x | P x}.Finite := by
      by_contra hi
      obtain ⟨s, hs, hfin, he⟩ := Set.Infinite.exists_subset_ncard_eq hi (M + 1)
      have := bound s hs hfin
      omega
    exact ⟨hf, bound _ (Set.Subset.refl _) hf⟩
  · rintro ⟨hf, hM⟩ S hS
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (show (S : Set X) ⊆ {x | P x} from fun x hx ↦ hS x hx) hf).trans hM

theorem AtMost.mono {P Q : X → Prop} (hQ : AtMost Q M) (hpq : ∀ x, P x → Q x) :
    AtMost P M := fun S hS ↦ hQ S fun x hx ↦ hpq x (hS x hx)

theorem AtMost.pullback {Y : Type*} {P : X → Prop} {Q : Y → Prop} {φ : X → Y}
    (hQ : AtMost Q M) (hi : Injective φ) (hpq : ∀ x, P x → Q (φ x)) : AtMost P M := by
  classical
  intro S hS
  have h := hQ (S.image φ) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hpq x (hS x hx))
  rwa [card_image_of_injective _ hi] at h

/-- The forward orbit includes its starting point. -/
def Preperiodic (f : X → X) (x : X) : Prop :=
  (Set.range fun n : ℕ ↦ f^[n] x).Finite

def Wandering (f : X → X) (x : X) : Prop := ¬Preperiodic f x

theorem preperiodic_of_repeat {i j : ℕ} (hij : i < j) (he : f^[i] x = f^[j] x) :
    Preperiodic f x := by
  refine (((range j).finite_toSet).image fun n : ℕ ↦ f^[n] x).subset ?_
  rintro _ ⟨n, rfl⟩
  change ∃ t ∈ range j, f^[t] x = f^[n] x
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < j
    · exact ⟨n, mem_range.mpr hn, rfl⟩
    obtain ⟨t, ht, et⟩ := ih (n - j + i) (by omega)
    refine ⟨t, ht, et.trans ?_⟩
    rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]

theorem Wandering.injective (hw : Wandering f x) : Injective (fun n : ℕ ↦ f^[n] x) := by
  intro i j he
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (hw (preperiodic_of_repeat hij he)).elim
  · exact heq
  · exact (hw (preperiodic_of_repeat hji he.symm)).elim

theorem preperiodic_iff_repeat :
    Preperiodic f x ↔ ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
  constructor
  · intro hp
    have hni : ¬Injective (fun n : ℕ ↦ f^[n] x) :=
      fun hi ↦ Set.infinite_range_of_injective hi hp
    unfold Injective at hni
    push Not at hni
    obtain ⟨i, j, he, hn⟩ := hni
    rcases hn.lt_or_gt with hij | hij
    · exact ⟨i, j, hij, he⟩
    · exact ⟨j, i, hij, he.symm⟩
  · rintro ⟨i, j, hij, he⟩
    exact preperiodic_of_repeat hij he

/-- Functional equation used in §1. -/
def Scales (d : ℕ) (f : X → X) (h : X → ℝ) : Prop := ∀ x, h (f x) = d * h x

theorem Scales.iterate (hs : Scales d f h) (x : X) (i : ℕ) :
    h (f^[i] x) = (d : ℝ) ^ i * h x := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply', hs, ih, pow_succ]; ring

theorem Scales.zero_of_preperiodic (hd : 2 ≤ d) (hs : Scales d f h)
    (hp : Preperiodic f x) : h x = 0 := by
  obtain ⟨i, j, hij, he⟩ := preperiodic_iff_repeat.mp hp
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hne := (pow_lt_pow_right₀ hd' hij).ne
  have eq := congrArg h he
  rw [hs.iterate, hs.iterate] at eq
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr eq))).resolve_left
    (sub_ne_zero.mpr hne)

/-- Theorem 1.1 at a single map with specified uniform constants. -/
def SmallBound (h : X → ℝ) (H δ : ℝ) (M : ℕ) : Prop :=
  AtMost (fun x ↦ h x ≤ δ * H) M

/-- Corollary 1.2, first inequality. -/
theorem mortonSilverman (hd : 2 ≤ d) (hs : Scales d f h) (hH : 0 ≤ H)
    (hδ : 0 < δ) (bound : SmallBound h H δ M) : AtMost (Preperiodic f) M := by
  refine AtMost.mono bound fun x hx ↦ ?_
  rw [hs.zero_of_preperiodic hd hx]
  exact mul_nonneg hδ.le hH

/-- Corollary 1.2, second inequality, with the same `M` and a strict lower bound. -/
theorem dynamicalLang (hd : 2 ≤ d) (hs : Scales d f h) (hH : 0 ≤ H)
    (hδ : 0 < δ) (bound : SmallBound h H δ M) (hw : Wandering f x) :
    δ / (d : ℝ) ^ M * H < h x := by
  classical
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : 0 < (d : ℝ) := by linarith
  by_contra! hx
  let S := (range (M+1)).image fun n : ℕ ↦ f^[n] x
  have hcard : S.card = M+1 := by
    unfold S
    rw [card_image_of_injective _ hw.injective, card_range]
  have hle : S.card ≤ M := by
    refine bound S ?_
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hiM : i ≤ M := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [hs.iterate]
    calc
      _ ≤ (d : ℝ) ^ i * (δ / (d : ℝ)^M * H) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ (d : ℝ) ^ M * (δ / (d : ℝ)^M * H) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd' hiM) (by positivity)
      _ = δ * H := by field_simp
  omega

end UniformSmallPoints
