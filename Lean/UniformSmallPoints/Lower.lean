import UniformSmallPoints.Fibres

/-! # Interpolation after averaging (Lemma 5.1) -/
noncomputable section
namespace UniformSmallPoints
open Finset Function Classical Real
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

def interpFactor (d : ℕ) : ℝ := 4 * d * (2*d+1 : ℕ)
def interpError (d : ℕ) : ℝ := 1 + log (2*d+1).factorial

theorem interpFactor_nonneg (d : ℕ) : 0 ≤ interpFactor d := by unfold interpFactor; positivity

namespace RatMap
variable (F : RatMap K d)

def combined (S : Finset (PLine K)) : Finset (PLine K) := S ∪ S.image F

omit [NumberField K] in
theorem combined_lower (S : Finset (PLine K)) : S.card ≤ (F.combined S).card :=
  card_le_card subset_union_left

omit [NumberField K] in
theorem combined_upper (S : Finset (PLine K)) : (F.combined S).card ≤ 2 * S.card := by
  unfold combined
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem interpolate_mean {S : Finset (PLine K)} (hs : 2*d+1 ≤ S.card)
    (L : Change K) :
    F.minimalScale - interpError d ≤ (↑(2*d+1 : ℕ) : ℝ) *
      (𝔼 x ∈ S, (d * pointHeight (act L x) + pointHeight (act L (F x)))) := by
  obtain ⟨G,hG⟩ := conjugate_by F L
  have hH := F.minimalScale_le (G := G) ⟨L,hG⟩
  refine subsample_ge _ _ _ (by omega : 1 ≤ 2*d+1) ?_ hs
  intro U _ hu
  obtain ⟨x,hx,hU⟩ := enumerate hu
  have ha := G.interpolate ((act_bij L).injective.comp hx)
  simp only [comp_apply,← hG _] at ha
  rw [expect_eq_sum_div_card,hu,hU,sum_image hx.injOn,
    mul_div_cancel₀ _ (by positivity : (↑(2*d+1 : ℕ) : ℝ) ≠ 0)]
  unfold scale at hH
  unfold interpError
  linarith

omit [NumberField K] in
theorem average_graph {S : Finset (PLine K)} (hs : 0 < S.card)
    (f : PLine K → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 x ∈ S, (d * f x + f (F x))) ≤ 4 * d * (𝔼 y ∈ F.combined S, f y) := by
  let T := F.combined S
  have h₁ : ∑ x ∈ S, f x ≤ ∑ y ∈ T, f y :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ ↦ hf _)
  have h₂ := F.sum_image_le S T (fun x hx ↦ mem_union_right _ (mem_image_of_mem _ hx)) f hf
  have h₃ : (T.card : ℝ) ≤ 2 * S.card := by exact_mod_cast F.combined_upper S
  have ht : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (hs.trans_le (F.combined_lower S))
  have hsp := Nat.cast_pos (α := ℝ) |>.mpr hs
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,sum_add_distrib,← mul_sum,← mul_div_assoc,
    div_le_div_iff₀ hsp ht]
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d)) h₂) ht.le)
  have h₄ : 0 ≤ ∑ y ∈ T, f y := sum_nonneg fun _ _ ↦ hf _
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity :
    0 ≤ (d : ℝ) * ∑ y ∈ T, f y + d * ∑ y ∈ T, f y)).trans_eq (by unfold T; ring)

theorem after_change {S : Finset (PLine K)} (hs : 2*d+1 ≤ S.card) (L : Change K) :
    F.minimalScale - interpError d ≤ interpFactor d *
      (𝔼 y ∈ F.combined S, pointHeight (act L y)) := by
  have hh := F.average_graph (S := S) (by omega) (fun y ↦ pointHeight (act L y))
    (fun _ ↦ pointHeight_nonneg _)
  apply (F.interpolate_mean hs L).trans
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (2*d+1))).trans_eq
    (by unfold interpFactor; ring)

end RatMap

theorem expect_erase_zero {X : Type} [DecidableEq X] {T : Finset X} {x : X} (hx : x ∈ T)
    {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) (hz : f x = 0) :
    (𝔼 y ∈ T, f y) ≤ 𝔼 y ∈ T.erase x, f y := by
  by_cases h : (T.erase x).Nonempty
  · rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← add_sum_erase T _ hx,hz,zero_add]
    exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ ↦ hf _) (Nat.cast_pos.mpr h.card_pos)
      (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
  · rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← add_sum_erase T _ hx,hz,zero_add,
      not_nonempty_iff_eq_empty.mp h]
    simp

theorem normalized_mean {T : Finset (PLine K)} {a b c : PLine K}
    (hb : b ∈ T) (hc : c ∈ T.erase b) (ha : a ∈ (T.erase b).erase c) :
    (𝔼 y ∈ T, pointHeight (normalize a b c y)) ≤
       𝔼 x ∈ ((T.erase b).erase c).erase a, absoluteHeight (cross a b c x) := by
  have hab := (mem_erase.mp (mem_erase.mp ha).2).1
  have hac := (mem_erase.mp ha).1
  have hbc := (mem_erase.mp hc).1.symm
  let f := fun y ↦ pointHeight (normalize a b c y)
  have hn (y) : 0 ≤ f y := pointHeight_nonneg _
  refine (expect_erase_zero hb hn ?_).trans ((expect_erase_zero hc hn ?_).trans
    ((expect_erase_zero ha hn ?_).trans_eq ?_))
  · simp [f,normalize_second hab hbc,pointHeight]
  · simp [f,pointHeight]
  · simp [f,normalize_first hab hac,pointHeight]
  · apply expect_congr rfl
    intro x hx
    simp [f,normalize_of_ne hab (mem_erase.mp (mem_erase.mp hx).2).1,pointHeight]

theorem RatMap.lower_configuration (F : RatMap K d) {S : Finset (PLine K)}
    (hs : 2*d+1 ≤ S.card) :
    F.minimalScale ≤ interpFactor d * rho (F.combined S) + interpError d := by
  let T := F.combined S
  have hd := F.positive
  have hm : 3 ≤ T.card := le_trans (by omega : 3 ≤ S.card) (F.combined_lower S)
  rw [← sub_le_iff_le_add, rho,mul_expect]
  apply le_expect (card_pos.mp (by omega : 0 < T.card))
  intro b hb
  rw [mul_expect]
  apply le_expect (erase_nonempty (by omega : 2 ≤ T.card) hb)
  intro c hc
  rw [mul_expect]
  apply le_expect (erase_nonempty (by rw [card_erase_of_mem hb]; omega) hc)
  intro a ha
  obtain ⟨L,hL⟩ := normalize_change (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
    (mem_erase.mp hc).1.symm
  have hu := F.after_change hs L
  rw [hL] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (normalized_mean hb hc ha) (interpFactor_nonneg _))

end UniformSmallPoints
