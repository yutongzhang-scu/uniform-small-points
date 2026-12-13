import UniformSmallPoints.BakerLocal

/-! # Upper triangular sums and ordered pair means -/

noncomputable section
namespace UniformSmallPoints
open Finset Function Classical
open scoped BigOperators

variable {n : ℕ} {X : Type} {K : Type} [Field K] [NumberField K]

def halfSum (f : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j ∈ Ioi i, f i j

theorem halfSum_add (f g : Fin n → Fin n → ℝ) :
    halfSum (fun i j ↦ f i j + g i j) = halfSum f + halfSum g := by
  simp only [halfSum,sum_add_distrib]

theorem halfSum_le {f g : Fin n → Fin n → ℝ} (h : ∀ i j, i < j → f i j ≤ g i j) :
    halfSum f ≤ halfSum g :=
  sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ h i j (mem_Ioi.mp hj)

theorem halfSum_filter (f : Fin n → Fin n → ℝ) :
    halfSum f = ∑ i, ∑ j, if i < j then f i j else 0 := by
  unfold halfSum
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter, show univ.filter (fun j ↦ i < j) = Ioi i by ext; simp]

theorem halfSum_double (f : Fin n → Fin n → ℝ) :
    halfSum f + halfSum (fun i j ↦ f j i) = ∑ i, ∑ j ∈ univ.erase i, f i j := by
  rw [halfSum_filter, halfSum_filter, sum_comm (f := fun i j ↦ if i < j then f j i else 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib, show univ.erase i = univ.filter (fun j ↦ j ≠ i) by ext; simp,
    sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp_all <;> omega

theorem halfSum_points (f : Fin n → ℝ) :
    halfSum (fun i j ↦ f i + f j) = ((n-1 : ℕ) : ℝ) * ∑ i, f i := by
  rw [halfSum_add (fun i _ ↦ f i) (fun _ j ↦ f j), halfSum_double (fun i _ ↦ f i)]
  simp [card_erase_of_mem, mul_sum]

theorem halfSum_pairMean [DecidableEq X] {x : Fin n → X} (hx : Injective x) (f : X → X → ℝ)
    (hf : ∀ a b, f b a = f a b) :
    2 * halfSum (fun i j ↦ f (x i) (x j)) =
      (n : ℝ) * ((n-1 : ℕ) : ℝ) * pairMean (univ.image x) f := by
  have h : (fun i j ↦ f (x j) (x i)) = (fun i j ↦ f (x i) (x j)) :=
    funext fun _ ↦ funext fun _ ↦ hf _ _
  have he := halfSum_double (fun i j ↦ f (x i) (x j))
  rw [h,← two_mul] at he
  rw [he]
  unfold pairMean
  have hd : (fun a b : X ↦ Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq X) := Subsingleton.elim _ _
  have er (s : Finset X) (a : X) :
      @Finset.erase _ (fun x y ↦ Classical.propDecidable (x=y)) s a = s.erase a := by
    rw [hd]
  simp only [er]
  simp only [expect_eq_sum_div_card, ← image_erase hx, card_image_of_injective _ hx,
    card_univ, Fintype.card_fin, sum_image hx.injOn]
  simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ← sum_div]
  by_cases hn : 2 ≤ n
  · have h₁ : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h₂ : ((n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
    field_simp
  interval_cases n <;> simp

theorem Accounts.half {f : Fin n → Fin n → Place K → ℝ} {a : Fin n → Fin n → ℝ}
    (h : ∀ i j, i < j → Accounts (f i j) (a i j)) :
    Accounts (fun v ↦ halfSum (fun i j ↦ f i j v)) (halfSum a) := by
  simp only [halfSum_filter]
  apply Accounts.sumOf univ (F := fun i v ↦ ∑ j, if i < j then f i j v else 0)
  intro i
  apply Accounts.sumOf univ (F := fun j v ↦ if i < j then f i j v else 0)
  intro j
  by_cases he : i < j
  · simp only [ite_eq_left he]
    exact h i j he
  · simp only [ite_eq_right he]
    exact (Accounts.archOnly K 0).congr fun v ↦ by cases v <;> rfl

def localPair (B : Finset (PrimePlace K)) (a b : PLine K) (v : Place K) : ℝ :=
  Module.finrank ℚ K * finLoc (localCost B a b) v

theorem pair_accounts (B : Finset (PrimePlace K)) {a b : PLine K} (h : a ≠ b) :
    Accounts (localPair B a b) (pairCost B a b) := by
  have he := (Accounts.finiteOnly (localCost_support B h)).mul (Module.finrank ℚ K)
  rw [mul_div_cancel₀ _ (degree_pos K).ne'] at he
  exact he

end UniformSmallPoints
