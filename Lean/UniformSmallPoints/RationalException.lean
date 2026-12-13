import UniformSmallPoints.HigherABC
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Replacing an algebraic exceptional hypersurface by a rational one -/
noncomputable section
namespace UniformSmallPoints
open MvPolynomial
variable {ι E : Type} [Field E] {m n : ℕ}

/-- Each homogeneous part of a multiple of a form is again a multiple. -/
theorem homogeneous_dvd {P : MvPolynomial ι E} (h : P.IsHomogeneous m)
    (Q : MvPolynomial ι E) (n : ℕ) : P ∣ homogeneousComponent n (P*Q) := by
  classical
  by_cases hm : m ≤ n
  · refine ⟨homogeneousComponent (n-m) Q,?_⟩
    ext d
    rw [coeff_homogeneousComponent,coeff_mul,coeff_mul]
    split_ifs with he
    · apply Finset.sum_congr rfl
      intro x hx
      by_cases hz : P.coeff x.1 = 0
      · simp [hz]
      have ha : x.1.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact h hz
      rw [← Finset.mem_antidiagonal.mp hx, map_add] at he
      rw [coeff_homogeneousComponent,ite_eq_left (by omega)]
    · symm
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hz : P.coeff x.1 = 0
      · simp [hz]
      have ha : x.1.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact h hz
      rw [← Finset.mem_antidiagonal.mp hx, map_add] at he
      rw [coeff_homogeneousComponent,ite_eq_right (by omega),mul_zero]
  · refine ⟨0,?_⟩
    ext d
    rw [mul_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,coeff_homogeneousComponent]
    split_ifs with he
    · rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hz : P.coeff x.1 = 0
      · simp [hz]
      have ha : x.1.degree = m := by rw [Finsupp.degree_eq_weight_one]; exact h hz
      rw [← Finset.mem_antidiagonal.mp hx, map_add] at he
      omega
    · rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem rational_exception [CharZero E] [Algebra.IsAlgebraic ℚ E]
    {P : MvPolynomial ι E} (hp : P ≠ 0) (hh : P.IsHomogeneous m) :
    ∃ Q : MvPolynomial ι ℚ, Q ≠ 0 ∧ Q.IsHomogeneous Q.totalDegree ∧
      P ∣ MvPolynomial.map (algebraMap ℚ E) Q := by
  classical
  have hi : IsAlgebraic (MvPolynomial ι ℚ) P := Algebra.IsAlgebraic.isAlgebraic P
  obtain ⟨R,hR,S,he⟩ := hi.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hp)
  rw [MvPolynomial.algebraMap_def] at he
  obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr (show R.support ≠ ∅ by simpa using hR)
  let Q := homogeneousComponent d.degree R
  have hq : Q ≠ 0 := by
    intro hz
    have h := congrArg (fun R : MvPolynomial ι ℚ ↦ R.coeff d) hz
    simp [Q,coeff_homogeneousComponent,mem_support_iff.mp hd] at h
  have hqh : Q.IsHomogeneous d.degree := homogeneousComponent_isHomogeneous _ _
  refine ⟨Q,hq,by rw [hqh.totalDegree hq]; exact hqh,?_⟩
  have hc : MvPolynomial.map (algebraMap ℚ E) Q =
      homogeneousComponent d.degree (MvPolynomial.map (algebraMap ℚ E) R) := by
    ext j
    simp [Q,coeff_map,coeff_homogeneousComponent,apply_ite (algebraMap ℚ E)]
  rw [hc,he]
  exact homogeneous_dvd hh S _

end UniformSmallPoints
