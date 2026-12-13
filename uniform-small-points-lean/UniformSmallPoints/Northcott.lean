import Mathlib.NumberTheory.Height.NumberField
import UniformSmallPoints.Orbits

/-! # Uniform Northcott bound for the projective line

The point at infinity is `none`, and `some x` denotes `[x:1]`. We construct one finite
subset of the complex numbers which works for *every* field of degree at most `D`
and *every* embedding. In particular, no choice of field is used to select the bound.
-/

noncomputable section
namespace UniformSmallPoints

open NumberField Height Polynomial

abbrev PLine (K : Type*) := Option K

variable {K : Type*} [Field K] [NumberField K]

def absoluteHeight (x : K) : ℝ := logHeight₁ x / Module.finrank ℚ K

def pointHeight : PLine K → ℝ
  | none => 0
  | some x => absoluteHeight x

theorem degree_pos (K : Type*) [Field K] [NumberField K] :
    0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos

theorem absoluteHeight_nonneg (x : K) : 0 ≤ absoluteHeight x :=
  div_nonneg (zero_le_logHeight₁ _) (degree_pos K).le

theorem pointHeight_nonneg (x : PLine K) : 0 ≤ pointHeight x := by
  cases x with
  | none => exact le_rfl
  | some z => exact absoluteHeight_nonneg z

theorem norm_embedding_le_mulHeight (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  let v : InfinitePlace K := .mk φ
  have hv : 1 ≤ (v.mult : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr InfinitePlace.mult_ne_zero)
  have hh : Real.log (v x) ≤ logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    refine le_trans ?_ (le_add_of_nonneg_right (finsum_nonneg fun _ ↦ Real.posLog_nonneg))
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun w : InfinitePlace K ↦ (w.mult : ℝ) * Real.posLog (w x))
      (fun _ _ ↦ mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v))
    exact (le_max_right _ _).trans (le_mul_of_one_le_left Real.posLog_nonneg hv)
  have hb := Real.le_exp_of_log_le hh
  rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos _)] at hb
  exact hb

/-- Bound, in one copy of ℂ, all algebraic integers of degree at most D with
every conjugate of norm at most B. -/
theorem integral_pool (D : ℕ) (B : ℝ) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ D → ∀ x : K, IsIntegral ℤ x →
      (∀ ψ : K →+* ℂ, ‖ψ x‖ ≤ B) → ∀ φ : K →+* ℂ, φ x ∈ A := by
  classical
  let c := Nat.ceil (max B 1 ^ D * (D.choose (D/2) : ℝ))
  refine ⟨_, bUnion_roots_finite (algebraMap ℤ ℂ) D (Set.finite_Icc (-c : ℤ) c), ?_⟩
  intro E _ _ hd x hx hb φ
  simp only [Set.mem_iUnion]
  have hm := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine ⟨minpoly ℤ x, ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← hm]
    exact (minpoly.natDegree_le x).trans hd
  · rw [Set.mem_Icc, ← abs_le, ← @Int.cast_le ℝ]
    refine (Eq.trans_le ?_ (Embeddings.coeff_bdd_of_norm_le hb i)).trans ?_
    · rw [hm, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
    · rw [Int.cast_natCast]
      refine le_trans ?_ (Nat.le_ceil _)
      exact mul_le_mul (pow_le_pow_right₀ (le_max_right _ 1) hd)
        (Nat.cast_le.mpr ((Nat.choose_le_choose _ hd).trans (Nat.choose_le_middle _ _)))
        (by positivity) (by positivity)
  · refine mem_rootSet.mpr ⟨minpoly.ne_zero hx, ?_⟩
    rw [← aeval_map_algebraMap ℚ, ← hm, ← RingHom.toRatAlgHom_apply,
      aeval_algHom_apply, minpoly.aeval, map_zero]

theorem mulHeight_le_of_absoluteHeight_le {D : ℕ} {L : ℝ} (hD : Module.finrank ℚ K ≤ D)
    {x : K} (hx : absoluteHeight x ≤ L) : mulHeight₁ x ≤ Real.exp (max L 0 * D) := by
  apply Real.le_exp_of_log_le
  have hl := (div_le_iff₀ (degree_pos K)).mp hx
  exact hl.trans (mul_le_mul (le_max_left _ _) (Nat.cast_le.mpr hD)
    (degree_pos K).le (le_max_right _ _))

/-- A single pool for bounded degree and height, before adjoining infinity. -/
theorem northcott_pool (D : ℕ) (L : ℝ) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ D → ∀ x : K, absoluteHeight x ≤ L → ∀ φ : K →+* ℂ, φ x ∈ A := by
  let B := Real.exp (max L 0 * D)
  obtain ⟨U, hU, hu⟩ := integral_pool D (B * B)
  refine ⟨⋃ n ∈ Set.Iic (Nat.ceil B), (fun z : ℂ ↦ z / (n : ℂ)) '' U,
    (Set.finite_Iic _).biUnion (fun n _ ↦ hU.image _), ?_⟩
  intro E _ _ hd x hx φ
  have hxB : mulHeight₁ x ≤ B := mulHeight_le_of_absoluteHeight_le hd hx
  obtain ⟨n, hn, hnb, hint⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hnB := hnb.trans hxB
  have hφ : ∀ ψ : E →+* ℂ, ‖ψ (n * x)‖ ≤ B * B := by
    intro ψ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    exact mul_le_mul hnB ((norm_embedding_le_mulHeight x ψ).trans hxB)
      (norm_nonneg _) (Real.exp_pos _).le
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iic]
  refine ⟨n, Nat.cast_le (α := ℝ) |>.mp (hnB.trans (Nat.le_ceil _)),
    φ (n * x), hu E hd _ hint hφ φ, ?_⟩
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

/-- Uniform Northcott on the projective line, with finiteness implicit in `AtMost`. -/
theorem uniformNorthcott (D : ℕ) (L : ℝ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
      AtMost (fun x : PLine K ↦ pointHeight x ≤ L) N := by
  obtain ⟨A, ha, hA⟩ := northcott_pool D L
  let T : Set (Option ℂ) := insert none (some '' A)
  have hT : T.Finite := (ha.image some).insert _
  refine ⟨T.ncard, ?_⟩
  intro E _ _ hd S hS
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (Option.map φ) ?_
    (Option.map_injective φ.injective).injOn hT
  rintro (_ | x) hx
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem some (hA E hd x (hS _ hx) φ))

end UniformSmallPoints
