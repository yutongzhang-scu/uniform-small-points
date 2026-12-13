import UniformSmallPoints.Northcott
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Coordinates and cross-ratios on the projective line (§3) -/

noncomputable section
namespace UniformSmallPoints

open Finset Function
open scoped BigOperators

section Coordinates

variable {K : Type*} [Field K] {a b c x y : PLine K}

def x₀ : PLine K → K
  | none => 1
  | some z => z

def x₁ : PLine K → K
  | none => 0
  | some _ => 1

def liftPoint (x : PLine K) : Fin 2 → K := ![x₀ x, x₁ x]

open Classical in
def project (s t : K) : PLine K := if t = 0 then none else some (s / t)

@[simp] theorem project_lift (x : PLine K) : project (x₀ x) (x₁ x) = x := by
  cases x <;> simp [project, x₀, x₁]

theorem lift_ne_zero (x : PLine K) : liftPoint x ≠ 0 := by
  cases x <;> simp [liftPoint, x₀, x₁]

def bracket (x y : PLine K) : K := x₀ x * x₁ y - x₀ y * x₁ x

@[simp] theorem bracket_self (x : PLine K) : bracket x x = 0 := sub_self _

theorem bracket_swap (x y : PLine K) : bracket y x = -bracket x y := by
  unfold bracket
  ring

@[simp] theorem bracket_eq_zero_iff : bracket x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [bracket, x₀, x₁, sub_eq_zero]

theorem bracket_ne (h : x ≠ y) : bracket x y ≠ 0 := mt bracket_eq_zero_iff.mp h

theorem pluecker (x a b c : PLine K) :
    bracket x c * bracket a b - bracket x b * bracket a c = bracket x a * bracket c b := by
  unfold bracket
  ring

/-- Cross-ratio as an affine element. At the pole use `normalize` instead. -/
def cross (a b c x : PLine K) : K :=
  (bracket x b * bracket a c) / (bracket x c * bracket a b)

def ratio (b c x : PLine K) : K := bracket x b / bracket x c

def normalize (a b c x : PLine K) : PLine K :=
  project (bracket x b * bracket a c) (bracket x c * bracket a b)

theorem cross_div (a b c x : PLine K) : cross a b c x = ratio b c x / ratio b c a := by
  rw [cross, ratio, ratio, div_div_div_comm]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem one_sub_cross (hxc : x ≠ c) (hab : a ≠ b) :
    1 - cross a b c x = bracket x a * bracket c b / (bracket x c * bracket a b) := by
  rw [cross, ← pluecker x a b c, sub_div, div_self (mul_ne_zero (bracket_ne hxc) (bracket_ne hab))]

theorem cross_ne_zero (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c) :
    cross a b c x ≠ 0 :=
  div_ne_zero (mul_ne_zero (bracket_ne hxb) (bracket_ne hac))
    (mul_ne_zero (bracket_ne hxc) (bracket_ne hab))

theorem cross_ne_one (hxa : x ≠ a) (hxc : x ≠ c) (hab : a ≠ b) (hbc : b ≠ c) :
    cross a b c x ≠ 1 := by
  apply Ne.symm
  rw [← sub_ne_zero, one_sub_cross hxc hab]
  exact div_ne_zero (mul_ne_zero (bracket_ne hxa) (bracket_ne hbc.symm))
    (mul_ne_zero (bracket_ne hxc) (bracket_ne hab))

theorem ratio_inj (hbc : b ≠ c) (hxc : x ≠ c) (hyc : y ≠ c)
    (he : ratio b c x = ratio b c y) : x = y := by
  rw [ratio, ratio, div_eq_div_iff (bracket_ne hxc) (bracket_ne hyc)] at he
  have hz : bracket x y * bracket c b = 0 := by
    rw [← pluecker, he, mul_comm (bracket x c), sub_self]
  exact bracket_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right (bracket_ne hbc.symm))

theorem cross_inj (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxc : x ≠ c) (hyc : y ≠ c) (he : cross a b c x = cross a b c y) : x = y := by
  rw [cross_div, cross_div] at he
  exact ratio_inj hbc hxc hyc ((div_left_inj'
    (show ratio b c a ≠ 0 from div_ne_zero (bracket_ne hab) (bracket_ne hac))).mp he)

theorem normalize_of_ne (hab : a ≠ b) (hxc : x ≠ c) :
    normalize a b c x = some (cross a b c x) := by
  rw [normalize, project, ite_eq_right (mul_ne_zero (bracket_ne hxc) (bracket_ne hab)), cross]

theorem normalize_first (hab : a ≠ b) (hac : a ≠ c) : normalize a b c a = some 1 := by
  rw [normalize_of_ne hab hac, cross, mul_comm (bracket a b),
    div_self (mul_ne_zero (bracket_ne hac) (bracket_ne hab))]

theorem normalize_second (hab : a ≠ b) (hbc : b ≠ c) : normalize a b c b = some 0 := by
  rw [normalize_of_ne hab hbc, cross, bracket_self, zero_mul, zero_div]

@[simp] theorem normalize_third (a b c : PLine K) : normalize a b c c = none := by
  simp [normalize, project]

theorem normalize_injective (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Injective (normalize a b c) := by
  intro u v h
  by_cases hu : u = c
  · subst u
    by_contra hv
    rw [normalize_third, normalize_of_ne hab (Ne.symm hv)] at h
    contradiction
  by_cases hv : v = c
  · subst v
    rw [normalize_third, normalize_of_ne hab hu] at h
    contradiction
  rw [normalize_of_ne hab hu, normalize_of_ne hab hv] at h
  exact cross_inj hab hac hbc hu hv (Option.some.inj h)

end Coordinates

section Heights

variable {K : Type*} [Field K] [NumberField K]

theorem pointHeight_lift (x : PLine K) :
    pointHeight x = Height.logHeight (liftPoint x) / Module.finrank ℚ K := by
  cases x with
  | none => simp [liftPoint, x₀, x₁, pointHeight]
  | some z => exact congrArg (· / (Module.finrank ℚ K : ℝ)) (Height.logHeight₁_eq_logHeight z)

@[simp] theorem height_zero : absoluteHeight (0 : K) = 0 := by simp [absoluteHeight]

@[simp] theorem height_one : absoluteHeight (1 : K) = 0 := by simp [absoluteHeight]

@[simp] theorem height_inv (x : K) : absoluteHeight x⁻¹ = absoluteHeight x := by
  simp [absoluteHeight, Height.logHeight₁_inv]

theorem height_pow (x : K) (n : ℕ) : absoluteHeight (x^n) = n * absoluteHeight x := by
  rw [absoluteHeight, absoluteHeight, Height.logHeight₁_pow, mul_div_assoc]

theorem height_mul (x y : K) : absoluteHeight (x*y) ≤ absoluteHeight x + absoluteHeight y := by
  unfold absoluteHeight
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (degree_pos K).le

theorem height_div (x y : K) : absoluteHeight (x/y) ≤ absoluteHeight x + absoluteHeight y := by
  rw [div_eq_mul_inv]
  simpa using height_mul x y⁻¹

theorem height_prod {ι : Type*} (s : Finset ι) (z : ι → K) :
    absoluteHeight (∏ i ∈ s, z i) ≤ ∑ i ∈ s, absoluteHeight (z i) := by
  unfold absoluteHeight
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le _ _) (degree_pos K).le

open Classical in
/-- Mean over ordered distinct quadruples, in the order b,c,a,x. -/
def rho (T : Finset (PLine K)) : ℝ :=
  𝔼 b ∈ T, 𝔼 c ∈ T.erase b, 𝔼 a ∈ (T.erase b).erase c,
    𝔼 x ∈ ((T.erase b).erase c).erase a, absoluteHeight (cross a b c x)

theorem rho_nonneg (T : Finset (PLine K)) : 0 ≤ rho T :=
  expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦
    expect_nonneg fun _ _ ↦ absoluteHeight_nonneg _

end Heights
end UniformSmallPoints
