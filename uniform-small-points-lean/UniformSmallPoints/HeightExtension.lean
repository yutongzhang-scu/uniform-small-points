import UniformSmallPoints.HigherABC

/-! # Absolute projective height is invariant under extension of number fields

For integral coordinates the finite product is the reciprocal norm of the
coordinate ideal. At infinity we count extensions of each complex embedding.
-/
noncomputable section
namespace UniformSmallPoints
open NumberField Function Finset Module Classical
open scoped nonZeroDivisors
variable {E K I : Type} [Field E] [NumberField E] [Field K] [NumberField K]
  [Algebra E K] [Finite I]

omit [Finite I] in
theorem arch_product (x : I → E) :
    (∏ v : InfinitePlace E, (⨆ i, v (x i)) ^ v.mult) =
      ∏ φ : E →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise univ InfinitePlace.mk (fun φ ↦ ⨆ i, ‖φ (x i)‖)]
  apply prod_congr rfl
  intro w _
  have he (φ : E →+* ℂ) (h : φ ∈ univ.filter (fun φ ↦ InfinitePlace.mk φ = w)) :
      (⨆ i, ‖φ (x i)‖) = ⨆ i, w (x i) := by rw [← (mem_filter.mp h).2]; rfl
  rw [prod_congr rfl he,prod_const,InfinitePlace.card_filter_mk_eq]

theorem embedding_count (K : Type) [Field K] [NumberField K] [Algebra E K] (φ : E →+* ℂ) :
    Fintype.card {ψ : K →+* ℂ // ψ.comp (algebraMap E K) = φ} = finrank E K := by
  let : Algebra E ℂ := φ.toAlgebra
  let : FiniteDimensional E K := .of_restrictScalars_finite ℚ E K
  let e : {ψ : K →+* ℂ // ψ.comp (algebraMap E K) = φ} ≃ (K →ₐ[E] ℂ) :=
    { toFun := fun ψ ↦ ⟨ψ.1, fun x ↦ DFunLike.congr_fun ψ.2 x⟩
      invFun := fun ψ ↦ ⟨ψ.toRingHom, RingHom.ext fun x ↦ ψ.commutes x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (AlgHom.card E K ℂ)

omit [Finite I] in
theorem arch_extension (K : Type) [Field K] [NumberField K] [Algebra E K] (x : I → E) :
    (∏ v : InfinitePlace K, (⨆ i, v (algebraMap E K (x i))) ^ v.mult) =
      (∏ v : InfinitePlace E, (⨆ i, v (x i)) ^ v.mult) ^ finrank E K := by
  classical
  rw [arch_product (fun i ↦ algebraMap E K (x i)),arch_product,
    ← Fintype.prod_fiberwise (fun ψ : K →+* ℂ ↦ ψ.comp (algebraMap E K)),← prod_pow]
  apply prod_congr rfl
  intro φ _
  let J := {ψ : K →+* ℂ // ψ.comp (algebraMap E K) = φ}
  have he (ψ : J) : (⨆ i, ‖ψ.val (algebraMap E K (x i))‖) = ⨆ i, ‖φ (x i)‖ := by
    exact congrArg (fun σ : E →+* ℂ ↦ ⨆ i, ‖σ (x i)‖) ψ.property
  rw [prod_congr rfl (fun ψ _ ↦ he ψ),prod_const,card_univ,embedding_count]

theorem integral_height {a : I → 𝓞 E} (ha : a ≠ 0) :
    Height.mulHeight (fun i ↦ (a i : E)) =
    (∏ v : InfinitePlace E, (⨆ i, v (a i)) ^ v.mult) / (Ideal.span (Set.range a)).absNorm := by
  have hn : (fun i ↦ (a i : E)) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact Function.ne_iff.mpr ⟨i, by change (a i : E) ≠ 0; exact_mod_cast hi⟩
  rw [NumberField.mulHeight_eq hn,div_eq_mul_inv,inv_eq_of_mul_eq_one_right
    (NumberField.absNorm_mul_finprod_finitePlace_eq_one ha)]

theorem integral_extension (K : Type) [Field K] [NumberField K] [Algebra E K]
    {a : I → 𝓞 E} (ha : a ≠ 0) :
    Height.mulHeight (fun i ↦ algebraMap E K (a i)) =
      Height.mulHeight (fun i ↦ (a i : E)) ^ finrank E K := by
  let b := algebraMap (𝓞 E) (𝓞 K) ∘ a
  have hb : b ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective
      (𝓞 E) (𝓞 K))).mpr hi⟩
  have he : (fun i ↦ algebraMap E K (a i)) = fun i ↦ (b i : K) := rfl
  have hN : (Ideal.span (Set.range b)).absNorm =
      (Ideal.span (Set.range a)).absNorm ^ finrank E K := by
    rw [show b = _ from rfl,Set.range_comp,← Ideal.map_span,Ideal.absNorm_algebraMap,
      IsFractionRing.finrank_eq (𝓞 E) E (𝓞 K) K]
  rw [he,integral_height hb,integral_height ha,div_pow,hN,Nat.cast_pow]
  exact congrArg (· / _) (arch_extension K (fun i ↦ (a i : E)))

theorem tuple_extension (K : Type) [Field K] [NumberField K] [Algebra E K]
    {x : I → E} (hx : x ≠ 0) :
    tupleHeight (algebraMap E K ∘ x) = tupleHeight x := by
  let : FiniteDimensional E K := .of_restrictScalars_finite ℚ E K
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 E)⁰ x
  choose a ha using hb
  let r := algebraMap (𝓞 E) E b.val
  have hr : r ≠ 0 := (IsLocalization.map_units E b).ne_zero
  have ha' : (fun i ↦ (a i : E)) = r • x := funext ha
  have hn : a ≠ 0 := by
    intro he
    apply smul_ne_zero hr hx
    rw [← ha',he]
    simp [funext_iff]
  have h := integral_extension K hn
  have he : (fun i ↦ algebraMap E K (a i)) = algebraMap E K r • (algebraMap E K ∘ x) := by
    funext i
    rw [show (a i : E) = r * x i from congrFun ha' i,map_mul]
    rfl
  rw [he,ha',Height.mulHeight_smul_eq_mulHeight _ ((map_ne_zero_iff _
      (algebraMap E K).injective).mpr hr),Height.mulHeight_smul_eq_mulHeight _ hr] at h
  rw [tupleHeight,tupleHeight,Height.logHeight_eq_log_mulHeight,Height.logHeight_eq_log_mulHeight,
    h,Real.log_pow,← Module.finrank_mul_finrank ℚ E K,Nat.cast_mul]
  have hp : 0 < (finrank E K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  field_simp

theorem absolute_extension (K : Type) [Field K] [NumberField K] [Algebra E K] (x : E) :
    absoluteHeight (algebraMap E K x) = absoluteHeight x := by
  have h := tuple_extension K (x := ![x,1]) (by simp)
  rw [show algebraMap E K ∘ ![x,1] = ![algebraMap E K x,1] by
    funext i; fin_cases i <;> simp] at h
  simpa only [tupleHeight,absoluteHeight,← Height.logHeight₁_div_eq_logHeight,div_one] using h

end UniformSmallPoints
