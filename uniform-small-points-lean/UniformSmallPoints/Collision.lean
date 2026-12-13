import UniformSmallPoints.Exceptional

/-! # Local separation and weighted collisions

Separation is the invariant determinant test for two different reductions.
It compares the determinant norm with the product of the two vector norms,
so neither lift has to be rescaled before applying the test.
-/

noncomputable section
namespace UniformSmallPoints
open Finset Function NumberField
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {v : PrimePlace K} {x y : PLine K}

def ν (v : PrimePlace K) : AbsoluteValue K ℝ := (FinitePlace.mk v).val

def pointNorm (w : AbsoluteValue K ℝ) (x : PLine K) : ℝ :=
  max (w (x₀ x)) (w (x₁ x))

omit [NumberField K] in
theorem pointNorm_pos (w : AbsoluteValue K ℝ) (x : PLine K) : 0 < pointNorm w x := by
  cases x <;> simp [pointNorm, x₀, x₁]

theorem ν_add (v : PrimePlace K) (a b : K) :
    ν v (a+b) ≤ max (ν v a) (ν v b) := FinitePlace.add_le (FinitePlace.mk v) a b

theorem norm_eq_one {a : K} (h : ν v a = 1) : v.valuation K a = 1 := by
  change FinitePlace.mk v a = 1 at h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
  apply (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).injective
  rw [map_one]
  exact_mod_cast h

theorem ν_support {a : K} (ha : a ≠ 0) : HasFiniteMulSupport (fun w : PrimePlace K ↦ ν w a) :=
  Set.Finite.preimage (f := (FinitePlace.equivHeightOneSpectrum (K := K)).symm)
    (Equiv.injective _).injOn (FinitePlace.hasFiniteMulSupport ha)

theorem pointNorm_support (x : PLine K) :
    HasFiniteMulSupport (fun w : PrimePlace K ↦ pointNorm (ν w) x) := by
  cases x with
  | none => simp [pointNorm, x₀, x₁, HasFiniteMulSupport]
  | some a =>
    by_cases ha : a = 0
    · simp [pointNorm, x₀, x₁, ha, HasFiniteMulSupport]
    apply Set.Finite.subset (ν_support ha)
    intro w hw he
    apply hw
    change ν w a = 1 at he
    simp [pointNorm, x₀, x₁, he]

/-- Different reductions in the residue projective line. -/
def Separated (v : PrimePlace K) (x y : PLine K) : Prop :=
  ν v (bracket x y) = pointNorm (ν v) x * pointNorm (ν v) y

theorem Separated.symm (h : Separated v x y) : Separated v y x := by
  unfold Separated at *
  rw [bracket_swap x y, map_neg_eq_map, h, mul_comm]

theorem bracket_le (v : PrimePlace K) (x y : PLine K) :
    ν v (bracket x y) ≤ pointNorm (ν v) x * pointNorm (ν v) y := by
  rw [bracket, sub_eq_add_neg]
  apply (ν_add _ _ _).trans
  rw [map_neg_eq_map, map_mul, map_mul, mul_comm (ν v (x₀ y))]
  exact max_le
    (mul_le_mul (le_max_left _ _) (le_max_right _ _) ((ν v).nonneg _) (pointNorm_pos _ _).le)
    (mul_le_mul (le_max_right _ _) (le_max_left _ _) ((ν v).nonneg _) (pointNorm_pos _ _).le)

theorem separated_cross {a b c : PLine K} (hxb : Separated v x b) (hac : Separated v a c)
    (hxc : Separated v x c) (hab : Separated v a b) :
    v.valuation K (cross a b c x) = 1 := by
  apply norm_eq_one
  rw [cross, map_div₀, map_mul, map_mul, hxb, hac, hxc, hab]
  apply (div_eq_one_iff_eq (mul_ne_zero
    (mul_pos (pointNorm_pos _ _) (pointNorm_pos _ _)).ne'
    (mul_pos (pointNorm_pos _ _) (pointNorm_pos _ _)).ne')).mpr
  ring

theorem separated_one_sub {a b c : PLine K} (hxa : Separated v x a) (hcb : Separated v c b)
    (hxc : Separated v x c) (hab : Separated v a b) (nxc : x ≠ c) (nab : a ≠ b) :
    v.valuation K (1 - cross a b c x) = 1 := by
  apply norm_eq_one
  rw [one_sub_cross nxc nab, map_div₀, map_mul, map_mul, hxa, hcb, hxc, hab]
  apply (div_eq_one_iff_eq (mul_ne_zero
    (mul_pos (pointNorm_pos _ _) (pointNorm_pos _ _)).ne'
    (mul_pos (pointNorm_pos _ _) (pointNorm_pos _ _)).ne')).mpr
  ring

theorem primeWeight_pos (v : PrimePlace K) : 0 < primeWeight v :=
  div_pos (Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v))
    (degree_pos K)

theorem weight_nonneg (B : Finset (PrimePlace K)) : 0 ≤ weight B :=
  sum_nonneg fun v _ ↦ (primeWeight_pos v).le

open Classical in
def localCost (B : Finset (PrimePlace K)) (x y : PLine K) (v : PrimePlace K) : ℝ :=
  if v ∈ B ∨ Separated v x y then 0 else primeWeight v

def pairCost (B : Finset (PrimePlace K)) (x y : PLine K) : ℝ := ∑ᶠ v, localCost B x y v

open Classical in
def pairMean {X : Type*} (T : Finset X) (f : X → X → ℝ) : ℝ :=
  𝔼 x ∈ T, 𝔼 y ∈ T.erase x, f x y

def collision (B : Finset (PrimePlace K)) (T : Finset (PLine K)) : ℝ := pairMean T (pairCost B)

variable {B : Finset (PrimePlace K)}

theorem localCost_support (B : Finset (PrimePlace K)) (h : x ≠ y) :
    HasFiniteSupport (localCost B x y) := by
  classical
  apply Set.Finite.subset (((ν_support (bracket_ne h)).union
    (pointNorm_support x)).union (pointNorm_support y))
  intro w hw
  by_contra hnot
  simp only [Set.mem_union, mem_mulSupport, not_or, not_not] at hnot
  have hs : Separated w x y := by
    rw [Separated, hnot.1.1, hnot.1.2, hnot.2, mul_one]
  exact hw (by simp [localCost, hs])

theorem localCost_nonneg (B : Finset (PrimePlace K)) (x y : PLine K) (v : PrimePlace K) :
    0 ≤ localCost B x y v := by
  unfold localCost
  split
  · exact le_rfl
  · exact (primeWeight_pos v).le

theorem pairCost_nonneg (B : Finset (PrimePlace K)) (x y : PLine K) : 0 ≤ pairCost B x y :=
  finsum_nonneg (localCost_nonneg B x y)

theorem pairCost_symm (B : Finset (PrimePlace K)) (x y : PLine K) :
    pairCost B y x = pairCost B x y := by
  unfold pairCost
  congr 1
  funext v
  unfold localCost
  split_ifs with hy hx hx
  · rfl
  · exact (hx (hy.imp_right Separated.symm)).elim
  · exact (hy (hx.imp_right Separated.symm)).elim
  · rfl

theorem collision_nonneg (B : Finset (PrimePlace K)) (T : Finset (PLine K)) :
    0 ≤ collision B T :=
  expect_nonneg fun x _ ↦ expect_nonneg fun y _ ↦ pairCost_nonneg B x y

theorem sum_le_total {ι : Type*} {f : ι → ℝ} (hf : HasFiniteSupport f)
    (hn : ∀ i, 0 ≤ f i) (U : Finset ι) : ∑ i ∈ U, f i ≤ ∑ᶠ i, f i := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := U ∪ hf.toFinset) (by
    intro i hi
    exact mem_union_right _ (hf.mem_toFinset.mpr hi))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ ↦ hn i)

theorem total_le {ι : Type*} {f : ι → ℝ} {C : ℝ} (h : ∀ U : Finset ι, ∑ i ∈ U, f i ≤ C) :
    ∑ᶠ i, f i ≤ C := by
  classical
  rw [finsum_def]
  split
  · exact h _
  · simpa using h ∅

end UniformSmallPoints
