import UniformSmallPoints.RatFunc
import UniformSmallPoints.ConjugateExtension
/-! # The introductory example over ℚ

The two signs of the cubic have the same minimum height. They are not
rationally conjugate but become conjugate on adjoining a square root of -1.
-/
noncomputable section
namespace UniformSmallPoints.Cubic
open Polynomial Function Finset

def cubic (s : ℚ) (hs : s ≠ 0) : RatMap ℚ 3 :=
  ⟨formPair (C s * X^3) 1 3,by decide,regular_pair _ _ (by decide)
    (by simp [natDegree_C_mul hs]) isCoprime_one_right⟩

def plus := cubic 1 one_ne_zero
def minus := cubic (-1) (by norm_num)

theorem coeff (s : ℚ) (hs : s ≠ 0) (p : Idx 4) :
    (cubic s hs).coeff p = if p.1 = 0 then (if p.2 = 3 then s else 0)
      else (if p.2 = 0 then 1 else 0) := by
  rcases p with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [cubic,formPair,Polynomial.coeff_X_pow,Polynomial.coeff_one]

theorem cubic_height {s : ℚ} (hs : s ≠ 0) (h : s = 1 ∨ s = -1) :
    (cubic s hs).height = 0 := by
  apply le_antisymm _ (RatMap.height_nonneg _)
  refine (Accounts.vector (cubic s hs).coeff_ne).le (Accounts.scalar (K := ℚ) one_ne_zero) ?_
  intro v
  apply Real.log_le_log (mag_pos _ (RatMap.coeff_ne _))
  apply mag_le
  intro i
  rw [coeff]
  rcases h with rfl | rfl <;> split_ifs <;> simp

theorem min_scale (F : RatMap ℚ 3) (h : F.height = 0) : F.minimalScale = 1 := by
  refine le_antisymm ((F.minimalScale_le (Conjugate.refl F)).trans_eq ?_) (RatMap.one_le_scale _)
  simp [RatMap.scale,h]

theorem both_minimal : plus.height = 0 ∧ minus.height = 0 ∧
    plus.minimalScale = 1 ∧ minus.minimalScale = 1 := by
  have hp : plus.height = 0 := cubic_height _ (Or.inl rfl)
  have hm : minus.height = 0 := cubic_height _ (Or.inr rfl)
  exact ⟨hp,hm,min_scale _ hp,min_scale _ hm⟩

theorem cubic_apply (s : ℚ) (hs : s ≠ 0) (x : PLine ℚ) :
    cubic s hs x = x.map (fun t ↦ s * t^3) := by
  classical
  cases x <;> simp [RatMap.apply,pt,project,evaluate,coeff,mon,liftPoint,x₀,x₁]

def fixedPlus : Finset (PLine ℚ) := {none,some 0,some 1,some (-1)}
def fixedMinus : Finset (PLine ℚ) := {none,some 0}

theorem plus_iff (x : PLine ℚ) : plus x = x ↔ x ∈ fixedPlus := by
  cases x with
  | none => simp [plus,cubic_apply,fixedPlus]
  | some t =>
    simp [plus,cubic_apply,fixedPlus]
    rw [← sub_eq_zero,show t^3-t = t*(t-1)*(t+1) by ring]
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]

theorem minus_iff (x : PLine ℚ) : minus x = x ↔ x ∈ fixedMinus := by
  cases x with
  | none => simp [minus,cubic_apply,fixedMinus]
  | some t =>
    simp [minus,cubic_apply,fixedMinus]
    have hn : t^2+1 ≠ 0 := by positivity
    rw [← sub_eq_zero,show -(t^3)-t = -t*(t^2+1) by ring]
    simp [hn]

theorem fixed_counts : {x | plus x = x}.ncard = 4 ∧ {x | minus x = x}.ncard = 2 := by
  have hp : {x | plus x = x} = ↑fixedPlus := Set.ext plus_iff
  have hm : {x | minus x = x} = ↑fixedMinus := Set.ext minus_iff
  rw [hp,hm,Set.ncard_coe_finset,Set.ncard_coe_finset]
  norm_num [fixedPlus,fixedMinus]

theorem not_conjugate : ¬ Conjugate plus minus := by
  rintro ⟨L,hL⟩
  have h : fixedPlus.image (act L) ⊆ fixedMinus := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (minus_iff _).mp ((hL y).symm.trans (congrArg _ ((plus_iff _).mpr hy)))
  have he := card_le_card h
  rw [card_image_of_injective _ (act_bij L).injective] at he
  norm_num [fixedPlus,fixedMinus] at he

section Extension
variable {L : Type} [Field L] [Algebra ℚ L]

def mult (a : L) (ha : a ≠ 0) : Change L where
  toFun z := ![a*z 0,z 1]
  invFun z := ![a⁻¹*z 0,z 1]
  left_inv z := by funext j; fin_cases j <;> simp [ha]
  right_inv z := by funext j; fin_cases j <;> simp [ha]
  map_add' x y := by funext j; fin_cases j <;> simp [mul_add]
  map_smul' t x := by funext j; fin_cases j <;> simp [mul_left_comm]

omit [Algebra ℚ L] in
theorem mult_act (a : L) (ha : a ≠ 0) (x : PLine L) :
    act (mult a ha) x = x.map (a * ·) := by
  cases x <;> simp [act,mult,pt,project,liftPoint,x₀,x₁]

theorem extended (s : ℚ) (hs : s ≠ 0) (x : PLine L) :
    ((cubic s hs).extend L) x = x.map (fun t ↦ algebraMap ℚ L s * t^3) := by
  classical
  cases x <;> simp [RatMap.apply,RatMap.extend,pt,project,evaluate,coeff,mon,liftPoint,x₀,x₁,
    apply_ite (algebraMap ℚ L)]

theorem conjugate_over (i : L) (hi : i^2 = -1) :
    Conjugate (plus.extend L) (minus.extend L) := by
  have hn : i ≠ 0 := by intro h; simp [h] at hi
  refine ⟨mult i hn, fun x ↦ ?_⟩
  cases x <;> simp [mult_act,plus,minus,extended]
  rw [mul_pow,pow_succ i 2,hi]
  ring

end Extension
end UniformSmallPoints.Cubic
