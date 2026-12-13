import UniformSmallPoints.Slices
import UniformSmallPoints.RootHeights

/-! # Lemma 3.3, with the stated total degree coefficient -/
noncomputable section
namespace UniformSmallPoints
open Finset Function MvPolynomial Classical
open scoped BigOperators
variable {k : ℕ} {K : Type} [Field K] [NumberField K] {Q : MvPolynomial (Fin k) ℚ}

omit [Field K] [NumberField K] in
theorem grid_resample {s : Finset K} (hs : s.Nonempty) (i : Fin k) (f : (Fin k → K) → ℝ) :
    (𝔼 x ∈ grid k s, f x) = 𝔼 a ∈ s, 𝔼 x ∈ grid k s, f (update x i a) := by
  let σ (p : K × (Fin k → K)) := (p.2 i, update p.2 i p.1)
  have hi : Involutive σ := by intro p; simp [σ,update_idem]
  have hm : ∀ p ∈ s ×ˢ grid k s, σ p ∈ s ×ˢ grid k s := by
    intro p hp
    obtain ⟨ha,hx⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨mem_grid.mp hx i,mem_grid.mpr fun j ↦ ?_⟩
    by_cases h : j = i
    · simpa [σ,h] using ha
    · simpa [σ,h] using (mem_grid.mp hx j)
  have he : (𝔼 p ∈ s ×ˢ grid k s, f (σ p).2) = 𝔼 p ∈ s ×ˢ grid k s, f p.2 :=
    expect_nbij σ hm (fun _ _ ↦ rfl) hi.injective.injOn (fun p hp ↦ ⟨_,hm p hp,hi p⟩)
  rw [expect_product,expect_product] at he
  dsimp only at he
  rw [expect_const hs] at he
  exact he.symm

theorem slice_bad {s : Finset K} (i : Fin k) (a : K) (hn : slice Q i a ≠ 0) :
    (𝔼 x ∈ grid k s, bad Q (update x i a)) ≤ (Q.totalDegree : ℝ) / s.card := by
  have h := NNRat.cast_le (K := ℝ) |>.mpr (schwartz_zippel_totalDegree hn s)
  simp only [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow] at h
  simp only [expect_eq_sum_div_card,bad,← slice_eval,sum_boole,card_grid,Nat.cast_pow]
  exact h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (slice_degree Q i a)) (by positivity))

def exceptionalWeight (Q : MvPolynomial (Fin k) ℚ) (i : Fin k) (x : Fin k → K) :=
  bad Q x * absoluteHeight (x i)

theorem grid_exception (hq : Q ≠ 0) (i : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (s : Finset K), s.Nonempty →
      (𝔼 x ∈ grid k s, exceptionalWeight Q i x) ≤
        C + Q.totalDegree / (s.card:ℝ) * (𝔼 a ∈ s, absoluteHeight a) := by
  obtain ⟨p,hp,he⟩ := slice_witness Q i hq
  obtain ⟨C,hC,hp'⟩ := roots_height_bound hp
  refine ⟨C,hC,?_⟩
  intro K _ _ s hs
  rw [grid_resample hs i,mul_expect,← expect_const hs C,← expect_add_distrib]
  refine expect_le_expect fun a _ ↦ ?_
  simp only [exceptionalWeight,update_self]
  by_cases hn : slice Q i a = 0
  · have hh := hp' K a (he K a hn)
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (absoluteHeight_nonneg a)))
    refine (expect_le (grid_nonempty k hs) ?_).trans hh
    intro x _
    unfold bad
    split <;> simp [absoluteHeight_nonneg]
  · rw [← expect_mul]
    exact (mul_le_mul_of_nonneg_right (slice_bad i a hn) (absoluteHeight_nonneg a)).trans
      (le_add_of_nonneg_left hC)

def badMean (Q : MvPolynomial (Fin k) ℚ) (i : Fin k) (T : Finset (PLine K)) : ℝ :=
  𝔼 b ∈ T, 𝔼 c ∈ T.erase b, 𝔼 a ∈ (T.erase b).erase c,
    𝔼 x ∈ grid k (((T.erase b).erase c).erase a), exceptionalWeight Q i (cross a b c ∘ x)

theorem exception (hq : Q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (T : Finset (PLine K)),
      4 ≤ T.card → ∀ i, badMean Q i T ≤ C + Q.totalDegree / ((T.card-3 : ℕ):ℝ) * rho T := by
  choose C hC hc using grid_exception hq
  let A := ∑ i, C i
  refine ⟨A,sum_nonneg (fun i _ ↦ hC i),?_⟩
  intro K _ _ T hm i
  have hT : T.Nonempty := card_pos.mp (by omega)
  unfold badMean rho
  rw [mul_expect,← expect_const hT A,← expect_add_distrib]
  refine expect_le_expect fun b hb ↦ ?_
  have hb' := card_erase_of_mem hb
  rw [mul_expect,← expect_const (erase_nonempty (by omega) hb) A,← expect_add_distrib]
  refine expect_le_expect fun c hc' ↦ ?_
  have hc'' := card_erase_of_mem hc'
  rw [mul_expect,← expect_const (erase_nonempty (by omega) hc') A,← expect_add_distrib]
  refine expect_le_expect fun a ha ↦ ?_
  let s := ((T.erase b).erase c).erase a
  have hs : s.card = T.card-3 := by unfold s; rw [card_erase_of_mem ha]; omega
  have hi : Set.InjOn (cross a b c) s := by
    intro x hx y hy he
    have hax := (mem_erase.mp hx).2
    have hay := (mem_erase.mp hy).2
    rw [cross_div,cross_div] at he
    have hn : ratio b c a ≠ 0 := div_ne_zero (bracket_ne (mem_erase.mp (mem_erase.mp ha).2).1)
      (bracket_ne (mem_erase.mp ha).1)
    exact ratio_inj (mem_erase.mp hc').1.symm (mem_erase.mp hax).1
      (mem_erase.mp hay).1 ((div_left_inj' hn).mp he)
  rw [grid_map hi (exceptionalWeight Q i)]
  have H := hc i K (s.image (cross a b c)) ((card_pos.mp (by omega : 0 < s.card)).image _)
  have hav : (𝔼 z ∈ s.image (cross a b c), absoluteHeight z) =
      𝔼 z ∈ s, absoluteHeight (cross a b c z) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,sum_image hi,card_image_of_injOn hi]
  rw [hav,card_image_of_injOn hi,hs] at H
  exact H.trans (add_le_add_left (single_le_sum (f := C) (fun j _ ↦ hC j) (mem_univ i)) _)

end UniformSmallPoints
