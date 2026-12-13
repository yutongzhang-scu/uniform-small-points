import UniformSmallPoints.Places
import Mathlib.LinearAlgebra.Vandermonde

/-! # Local determinant and Cramer bounds -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Real

variable {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I]

def archFactor (n : ℕ) : Place K → ℝ := Sum.elim (fun _ ↦ n) (fun _ ↦ 1)

theorem archFactor_pos (v : Place K) {n : ℕ} (hn : 0 < n) : 0 < archFactor n v := by
  cases v <;> simp [archFactor, hn]

theorem log_archFactor (n : ℕ) (v : Place K) : log (archFactor n v) = arch (log n) v := by
  cases v <;> simp [archFactor, arch]

theorem local_sum (v : Place K) {g : I → K} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, av v (g i) ≤ B) :
    av v (∑ i, g i) ≤ archFactor (Fintype.card I) v * B := by
  cases v with
  | inl w =>
    apply ((av (.inl w)).sum_le univ g).trans
    simpa [archFactor] using sum_le_sum (s := univ) (fun i _ ↦ hg i)
  | inr w =>
    have hn : IsNonarchimedean (ν w) := ν_add w
    change ν w (∑ i, g i) ≤ 1 * B
    rw [one_mul]
    cases isEmpty_or_nonempty I with
    | inl he => simpa using hB
    | inr he =>
      exact (hn.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun i _ ↦ hg i)

section Det
variable [DecidableEq I]

theorem det_bound (v : Place K) (M : Matrix I I K) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j, av v (M i j) ≤ b j) :
    av v M.det ≤ archFactor (Fintype.card I).factorial v * ∏ j, b j := by
  rw [det_apply, ← Fintype.card_perm]
  apply local_sum _ (prod_nonneg fun i _ ↦ hb i)
  intro σ
  have he : av v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = av v (∏ i, M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, Units.smul_def]
  rw [he, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (av v).nonneg _) fun i _ ↦ h _ _

theorem det_bound_rows (v : Place K) (M : Matrix I I K) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j, av v (M i j) ≤ b i) :
    av v M.det ≤ archFactor (Fintype.card I).factorial v * ∏ j, b j := by
  rw [← det_transpose]
  exact det_bound v Mᵀ hb fun i j ↦ h j i

theorem det_bound_const (v : Place K) (M : Matrix I I K) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j, av v (M i j) ≤ L) :
    av v M.det ≤ archFactor (Fintype.card I).factorial v * L ^ Fintype.card I := by
  simpa using det_bound v M (b := fun _ ↦ L) (fun _ ↦ hL) h

theorem det_bound_cramer (v : Place K) (M : Matrix I I K) (x : I → K) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j, av v (M i j) ≤ L) (j : I) :
    av v M.det * av v (x j) ≤ archFactor (Fintype.card I).factorial v *
      (L ^ (Fintype.card I - 1) * mag (av v) (M *ᵥ x)) := by
  let y := M *ᵥ x
  let b := fun i ↦ if i = j then mag (av v) y else L
  have hb (i : I) : 0 ≤ b i := by unfold b; split; exact mag_nonneg _ _; exact hL
  have ht : M.cramer y j = M.det * x j := by
    rw [cramer_eq_adjugate_mulVec, show y = M *ᵥ x from rfl, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec]
    rfl
  have hu (i l : I) : av v (M.updateCol j y i l) ≤ b l := by
    rw [updateCol_apply]
    unfold b
    split
    · exact le_mag _ _ _
    · exact h i l
  have hp : ∏ i, b i = L ^ (Fintype.card I - 1) * mag (av v) y := by
    rw [← prod_erase_mul _ b (mem_univ j)]
    have he : ∏ i ∈ univ.erase j, b i = ∏ _i ∈ univ.erase j, L :=
      prod_congr rfl fun i hi ↦ ite_eq_right (mem_erase.mp hi).1
    rw [he, prod_const, card_erase_of_mem (mem_univ _), card_univ, show b j = _ from ite_eq_left rfl]
  rw [← map_mul, ← ht, cramer_apply, ← hp]
  exact det_bound v _ hb hu

theorem log_det_rows (v : Place K) (M : Matrix I I K) (hn : M.det ≠ 0) {b : I → ℝ}
    (hb : ∀ i, 0 < b i) (h : ∀ i j, av v (M i j) ≤ b i) :
    log (av v M.det) ≤ arch (log (Fintype.card I).factorial) v + ∑ i, log (b i) := by
  have he := Real.log_le_log ((av v).pos_iff.mpr hn) (det_bound_rows v M (fun i ↦ (hb i).le) h)
  rwa [log_mul (archFactor_pos v (Nat.factorial_pos _)).ne'
      (prod_pos (fun i _ ↦ hb i)).ne', log_archFactor, Real.log_prod (fun i _ ↦ (hb i).ne')] at he

theorem vector_det_bound {J : Type} [Finite J] [Nonempty J] (v : Place K)
    (M : J → Matrix I I K) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ j i l, av v (M j i l) ≤ b i) :
    mag (av v) (fun j ↦ (M j).det) ≤ archFactor (Fintype.card I).factorial v * ∏ i, b i :=
  mag_le _ fun j ↦ det_bound_rows v (M j) hb (h j)

end Det
end UniformSmallPoints
