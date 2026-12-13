import UniformSmallPoints.Exceptional
/-! # Slices of a polynomial on a product grid -/
noncomputable section
namespace UniformSmallPoints
open Finset Function MvPolynomial
variable {k : ℕ} {K : Type} [Field K] [NumberField K]
  (Q : MvPolynomial (Fin k) ℚ) (i : Fin k)

def slice (t : K) := bind₁ (update X i (C t)) (MvPolynomial.map (algebraMap ℚ K) Q)

theorem slice_eval (t : K) (z : Fin k → K) :
    eval z (slice Q i t) = aeval (update z i t) Q := by
  rw [slice,← aeval_eq_eval,aeval_bind₁]
  have he : (fun j ↦ aeval z (update X i (C t) j)) = update z i t := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [he,aeval_eq_eval,eval_map]
  rfl

theorem slice_degree (t : K) : (slice Q i t).totalDegree ≤ Q.totalDegree := by
  classical
  let P := MvPolynomial.map (algebraMap ℚ K) Q
  have hp : P.totalDegree = Q.totalDegree := by
    unfold P totalDegree
    rw [support_map_of_injective _ (algebraMap ℚ K).injective]
  let f := update (X : Fin k → MvPolynomial (Fin k) K) i (C t)
  change (bind₁ f P).totalDegree ≤ _
  conv_lhs => rw [P.as_sum,map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [monomial_eq,map_mul,bind₁_C_right]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,Finsupp.prod,map_prod]
  apply (totalDegree_finsetProd _ _).trans
  refine le_trans ?_ ((le_totalDegree hd).trans_eq hp)
  apply Finset.sum_le_sum
  intro j _
  rw [map_pow,bind₁_X_right]
  apply (totalDegree_pow _ _).trans
  by_cases h : j = i <;> simp [f,h]

theorem slice_witness (hq : Q ≠ 0) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ ∀ (K : Type) [Field K] [NumberField K] (t : K),
      slice Q i t = 0 → Polynomial.aeval t p = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, eval a Q ≠ 0 := by
    by_contra! hn
    exact hq (MvPolynomial.funext fun a ↦ by rw [hn,map_zero])
  let f := update (Polynomial.C ∘ a) i Polynomial.X
  let p := aeval f Q
  have h (K : Type) [Field K] [NumberField K] (t : K) :
      Polynomial.aeval t p = aeval (update (algebraMap ℚ K ∘ a) i t) Q := by
    have he : (Polynomial.aeval t).comp (aeval f) =
        aeval (update (algebraMap ℚ K ∘ a) i t) := by
      ext j
      by_cases e : j = i <;> simp [f,e]
    exact DFunLike.congr_fun he Q
  refine ⟨p,fun he ↦ ha ?_,?_⟩
  · simpa [he,aeval_eq_eval,Function.comp_def] using (h ℚ (a i)).symm
  intro K _ _ t ht
  rw [h,← slice_eval,ht,map_zero]

end UniformSmallPoints
