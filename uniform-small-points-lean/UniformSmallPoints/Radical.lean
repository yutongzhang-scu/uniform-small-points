import UniformSmallPoints.Pairs

/-! # Bounding the radical of a telescoping tuple by six pair costs per draw -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Classical
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {v : PrimePlace K} {b c a y : PLine K}
  {B : Finset (PrimePlace K)} {k : ℕ}

structure Four {X : Type*} (b c a x : X) : Prop where
  bc : b ≠ c
  ba : b ≠ a
  bx : b ≠ x
  ca : c ≠ a
  cx : c ≠ x
  ax : a ≠ x

theorem four_mem {X : Type*} [DecidableEq X] {T : Finset X} {b c a x : X}
    (hc : c ∈ T.erase b) (ha : a ∈ (T.erase b).erase c)
    (hx : x ∈ ((T.erase b).erase c).erase a) : Four b c a x := by
  simp only [mem_erase] at hc ha hx
  exact ⟨hc.1.symm, ha.2.1.symm, hx.2.2.1.symm, ha.1.symm, hx.2.1.symm, hx.1.symm⟩

omit [NumberField K] in
theorem Four.nz (h : Four b c a y) : cross a b c y ≠ 0 :=
  cross_ne_zero h.bx.symm h.cx.symm h.ba.symm h.ca.symm

omit [NumberField K] in
theorem Four.no (h : Four b c a y) : cross a b c y ≠ 1 :=
  cross_ne_one h.ax.symm h.cx.symm h.ba.symm h.bc

def placeEdges (B : Finset (PrimePlace K)) (b c a y : PLine K) (v : PrimePlace K) : ℝ :=
  edges (fun x z ↦ localCost B x z v) b c a y

theorem placeEdges_nonneg (B : Finset (PrimePlace K)) (b c a y : PLine K) (v : PrimePlace K) :
    0 ≤ placeEdges B b c a y v :=
  edges_nonneg (fun x z ↦ localCost_nonneg B x z v) b c a y

theorem placeEdges_units (hv : v ∉ B) (h : Four b c a y)
    (hl : placeEdges B b c a y v < primeWeight v) :
    v.valuation K (cross a b c y) = 1 ∧ v.valuation K (1 - cross a b c y) = 1 := by
  have sep (x z : PLine K) (he : localCost B x z v < primeWeight v) : Separated v x z := by
    by_contra hn
    simp [localCost, hv, hn] at he
  unfold placeEdges edges triangle at hl
  have h₁ := localCost_nonneg B b c v
  have h₂ := localCost_nonneg B b a v
  have h₃ := localCost_nonneg B b y v
  have h₄ := localCost_nonneg B c a v
  have h₅ := localCost_nonneg B c y v
  have h₆ := localCost_nonneg B a y v
  have hbc := sep b c (by linarith)
  have hba := sep b a (by linarith)
  have hby := sep b y (by linarith)
  have hca := sep c a (by linarith)
  have hcy := sep c y (by linarith)
  have hay := sep a y (by linarith)
  exact ⟨separated_cross hby.symm hca.symm hcy.symm hba.symm,
    separated_one_sub hay.symm hbc.symm hcy.symm hba.symm h.cx.symm h.ba.symm⟩

theorem placeEdges_sum (B : Finset (PrimePlace K)) (h : Four b c a y)
    (U : Finset (PrimePlace K)) :
    ∑ v ∈ U, placeEdges B b c a y v ≤ edges (pairCost B) b c a y := by
  have h' (x z : PLine K) (hx : x ≠ z) : ∑ v ∈ U, localCost B x z v ≤ pairCost B x z :=
    sum_le_total (localCost_support B hx) (localCost_nonneg B x z) U
  simp only [placeEdges, edges, triangle, sum_add_distrib]
  exact add_le_add (add_le_add (add_le_add (h' _ _ h.bc) (h' _ _ h.ba)) (h' _ _ h.bx))
    (add_le_add (add_le_add (h' _ _ h.ca) (h' _ _ h.cx)) (h' _ _ h.ax))

theorem radical_sample (B : Finset (PrimePlace K)) {x : Fin k → PLine K}
    (h : ∀ i, Four b c a (x i)) :
    radical (telescope (cross a b c ∘ x)) ≤ weight B + ∑ i, edges (pairCost B) b c a (x i) := by
  let A := telescope (cross a b c ∘ x)
  unfold radical
  apply total_le
  intro U
  calc
    _ ≤ ∑ v ∈ U, ((if v ∈ B then primeWeight v else 0) +
        ∑ i, placeEdges B b c a (x i) v) := by
      apply sum_le_sum
      intro v _
      have hn (i : Fin k) : 0 ≤ placeEdges B b c a (x i) v := placeEdges_nonneg _ _ _ _ _ _
      have hs := sum_nonneg (s := univ) (fun i _ ↦ hn i)
      by_cases hv : v ∈ B
      · rw [ite_eq_left hv]
        split
        · exact add_nonneg (primeWeight_pos v).le hs
        · exact le_add_of_nonneg_right hs
      rw [ite_eq_right hv, zero_add]
      by_cases he : primeWeight v ≤ ∑ i, placeEdges B b c a (x i) v
      · split <;> assumption
      have hh (i : Fin k) := placeEdges_units hv (h i)
        ((single_le_sum (s := univ) (fun j _ ↦ hn j) (mem_univ i)).trans_lt (lt_of_not_ge he))
      have hu : ∀ i, v.valuation K (A i) = 1 :=
        telescope_unit v (z := cross a b c ∘ x) (fun i ↦ (hh i).1) (fun i ↦ (hh i).2)
      rw [ite_eq_left (show ∀ i j, v.valuation K (A i) = v.valuation K (A j) from
        fun i j ↦ (hu i).trans (hu j).symm)]
      exact hs
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_comm (s := U)]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun v hv ↦ (mem_filter.mp hv).2)
        (fun w _ _ ↦ (primeWeight_pos w).le)) (sum_le_sum fun i _ ↦ placeEdges_sum B (h i) U)

theorem sample_le {P : MvPolynomial (Fin (k+1)) ℚ} {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (B : Finset (PrimePlace K))
    (abc : ∀ A : Fin (k+1+1) → K, ∑ i, A i = 0 → (∀ i, A i ≠ 0) →
      MvPolynomial.aeval (A ∘ Fin.castSucc) P ≠ 0 →
      tupleHeight A ≤ r * radical A + C)
    {x : Fin k → PLine K} (h : ∀ i, Four b c a (x i)) :
    kept (pullPolynomial P) (cross a b c ∘ x) ≤
      r * (weight B + ∑ i, edges (pairCost B) b c a (x i)) + C := by
  unfold kept
  split
  · exact add_nonneg (mul_nonneg hr (add_nonneg (weight_nonneg B)
      (sum_nonneg fun i _ ↦ edges_nonneg (pairCost_nonneg B) _ _ _ _))) hC
  next hp =>
    rw [eval_pull] at hp
    have ha := abc _ (telescope_sum _) (telescope_ne (fun i ↦ (h i).nz) (fun i ↦ (h i).no)) hp
    exact (telescope_height _).trans (ha.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (radical_sample B h) hr) _))

end UniformSmallPoints
