import UniformSmallPoints.RationalMap
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
/-! # The standard reduced fraction in K(z) and its degree-d homogeneous lift -/
noncomputable section
namespace UniformSmallPoints
open Matrix Finset
open scoped Polynomial
variable {K : Type} [Field K] {d : ℕ}

def degreeOfMap (f : RatFunc K) := max f.num.natDegree f.denom.natDegree

def formPair (p q : K[X]) (d : ℕ) : Coeff K d :=
  fun x ↦ (![p,q] x.1).coeff x.2.val

def rows (d : ℕ) : Idx d ≃ Fin (d+d) where
  toFun p := if p.1 = 0 then Fin.natAdd d p.2 else Fin.castAdd d p.2
  invFun j := Fin.addCases (fun i ↦ ((1 : Fin 2),i)) (fun i ↦ (0,i)) j
  left_inv := by rintro ⟨j,i⟩; fin_cases j <;> simp [-Fin.natAdd_eq_addNat]
  right_inv := by intro j; induction j using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

def cols (d : ℕ) : Idx d ≃ Fin (d+d) := finProdFinEquiv.trans (finCongr (two_mul d))

theorem sylvester_value (F : Coeff K d) (r c : Idx d) :
    sylvester F r c = if h : r.2.val ≤ (cols d c).val ∧ (cols d c).val ≤ r.2.val+d
      then F (r.1,⟨(cols d c).val-r.2.val,by omega⟩) else 0 := by
  have hc : (cols d c).val = (finProdFinEquiv c).val := rfl
  rw [sylvester,of_apply]
  split_ifs with h
  · let i : Fin (d+1) := ⟨(cols d c).val-r.2.val,by omega⟩
    have hi : shift r.2 i = finProdFinEquiv c := by
      ext; simp only [shift,i]; omega
    rw [sum_eq_single i,ite_eq_left hi]
    · intro j _ hj; exact ite_eq_right fun he ↦ hj (shift_inj _ (he.trans hi.symm))
    · simp
  · apply sum_eq_zero
    intro j _
    apply ite_eq_right
    intro he
    have hh := congrArg Fin.val he
    simp only [shift] at hh
    omega

theorem sylvester_eq (p q : K[X]) (d : ℕ) : sylvester (formPair p q d) =
    (Polynomial.sylvester p q d d)ᵀ.submatrix (rows d) (cols d) := by
  ext ⟨j,i⟩ c
  rw [sylvester_value]
  fin_cases j <;>
    simp [-Fin.natAdd_eq_addNat,submatrix_apply,Polynomial.sylvester,rows,formPair,Set.mem_Icc,dite_eq_ite]

theorem regular_pair (p q : K[X]) (hd : 0 < d)
    (h : max p.natDegree q.natDegree = d) (hc : IsCoprime p q) :
    (sylvester (formPair p q d)).det ≠ 0 := by
  rw [sylvester_eq,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    Matrix.isUnit_submatrix_equiv,Matrix.isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero]
  change p.resultant q d d ≠ 0
  have he := Polynomial.resultant_ne_zero p q hc
  rcases le_total p.natDegree q.natDegree with hl|hl
  · rw [max_eq_right hl] at h
    subst d
    have hq : q ≠ 0 := by intro h; simp [h] at hd
    have hh := Polynomial.resultant_add_left_deg p q _ q.natDegree
      (q.natDegree-p.natDegree) le_rfl
    rw [Nat.add_sub_of_le hl] at hh
    rw [hh]
    exact mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero _
      (Polynomial.leadingCoeff_ne_zero.mpr hq))) he
  · rw [max_eq_left hl] at h
    subst d
    have hp : p ≠ 0 := by intro h; simp [h] at hd
    have hh := Polynomial.resultant_add_right_deg p q p.natDegree _
      (p.natDegree-q.natDegree) le_rfl
    rw [Nat.add_sub_of_le hl] at hh
    rw [hh]
    exact mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)) he

def ofRatFunc (f : RatFunc K) (hd : 0 < d) (h : degreeOfMap f = d) : RatMap K d :=
  ⟨formPair f.num f.denom d,hd,regular_pair _ _ hd h f.isCoprime_num_denom⟩

theorem ofRatFunc_affine (f : RatFunc K) (hd : 0 < d) (h : degreeOfMap f = d) (a : K) :
    ofRatFunc f hd h (some a) = project (f.num.eval a) (f.denom.eval a) := by
  have he (p : K[X]) (hp : p.natDegree ≤ d) :
      p.eval a = ∑ i : Fin (d+1), p.coeff i.val * a^i.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * a^i) _).symm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (le_of_eq (show max f.num.natDegree f.denom.natDegree = d from h))
  simp [RatMap.apply,ofRatFunc,pt,evaluate,formPair,mon,liftPoint,x₀,x₁,he _ h₁,he _ h₂]

theorem ofRatFunc_infty (f : RatFunc K) (hd : 0 < d) (h : degreeOfMap f = d) :
    ofRatFunc f hd h none = project (f.num.coeff d) (f.denom.coeff d) := by
  have he (p : K[X]) :
      (∑ i : Fin (d+1), p.coeff i.val * (0:K)^(d-i.val)) = p.coeff d := by
    rw [sum_eq_single (Fin.last d)]
    · simp
    · intro i _ hi
      have hn : d-i.val ≠ 0 := by
        have : i.val ≠ d := fun h ↦ hi (Fin.ext h)
        omega
      simp [zero_pow hn]
    · simp
  simp [RatMap.apply,ofRatFunc,pt,evaluate,formPair,mon,liftPoint,x₀,x₁,he]

end UniformSmallPoints
