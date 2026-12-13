import UniformSmallPoints.Collision

/-! # Summing estimates over the places of a number field

`Accounts f a` records both finite support at nonarchimedean places and the
value of the normalized weighted sum. This keeps track of the hypotheses of
the finite-support sum operations used in the local-to-global arguments.
-/

noncomputable section
namespace UniformSmallPoints
open Finset Function NumberField Real

abbrev Place (K : Type) [Field K] [NumberField K] := InfinitePlace K ⊕ PrimePlace K

variable {K : Type} [Field K] [NumberField K] {ι : Type}

def av : Place K → AbsoluteValue K ℝ := Sum.elim (fun w ↦ w.val) ν

def arch (a : ℝ) : Place K → ℝ := Sum.elim (fun _ ↦ a) (fun _ ↦ 0)

def finLoc (f : PrimePlace K → ℝ) : Place K → ℝ := Sum.elim (fun _ ↦ 0) f

def mag {L : Type*} [Field L] {I : Type*} (w : AbsoluteValue L ℝ) (x : I → L) : ℝ :=
  ⨆ i, w (x i)

section Magnitude
variable {L : Type} [Field L] {I : Type*}

theorem mag_nonneg (w : AbsoluteValue L ℝ) (x : I → L) : 0 ≤ mag w x :=
  Real.iSup_nonneg_of_nonnegHomClass w x

theorem le_mag [Finite I] (w : AbsoluteValue L ℝ) (x : I → L) (i : I) : w (x i) ≤ mag w x :=
  Finite.le_ciSup_of_le i le_rfl

theorem mag_pos [Finite I] (w : AbsoluteValue L ℝ) {x : I → L} (hx : x ≠ 0) : 0 < mag w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (w.pos_iff.mpr hi).trans_le (le_mag w x i)

theorem mag_le [Nonempty I] (w : AbsoluteValue L ℝ) {x : I → L} {b : ℝ}
    (h : ∀ i, w (x i) ≤ b) : mag w x ≤ b := ciSup_le h

theorem mag_two (w : AbsoluteValue L ℝ) (x : Fin 2 → L) :
    mag w x = max (w (x 0)) (w (x 1)) := by
  refine le_antisymm (mag_le w ?_) (max_le (le_mag w x _) (le_mag w x _))
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem mag_lift (w : AbsoluteValue L ℝ) (x : PLine L) :
    mag w (liftPoint x) = pointNorm w x := mag_two _ _

end Magnitude

theorem mag_support [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    HasFiniteMulSupport (fun v : PrimePlace K ↦ mag (ν v) x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  let s (j : ι) := {v : PrimePlace K | x j ≠ 0 ∧ ν v (x j) ≠ 1}
  have hs (j : ι) : (s j).Finite := by
    by_cases hj : x j = 0
    · simp [s,hj]
    exact (ν_support hj).subset fun v hv ↦ hv.2
  apply (Set.finite_iUnion hs).subset
  intro v hv
  by_contra h
  have he (j : ι) (hj : x j ≠ 0) : ν v (x j) = 1 := by
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨j,hj,hn⟩)
  apply hv
  apply le_antisymm (mag_le _ ?_) ((he i hi).symm.le.trans (le_mag _ _ _))
  intro j
  by_cases hj : x j = 0
  · simp [hj]
  exact (he j hj).le

def logMag (x : ι → K) (v : Place K) : ℝ := log (mag (av v) x)

structure Accounts (f : Place K → ℝ) (a : ℝ) : Prop where
  finite : HasFiniteSupport fun v : PrimePlace K ↦ f (.inr v)
  value : (∑ v : InfinitePlace K, (v.mult : ℝ) * f (.inl v)) +
    (∑ᶠ v : PrimePlace K, f (.inr v)) = a * Module.finrank ℚ K

namespace Accounts
variable {f g : Place K → ℝ} {a b : ℝ}

theorem le (h : Accounts f a) (h' : Accounts g b) (he : ∀ v, f v ≤ g v) : a ≤ b := by
  apply le_of_mul_le_mul_right _ (degree_pos K)
  rw [← h.value, ← h'.value]
  exact add_le_add (sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (he _) (by positivity))
    (finsum_le_finsum h.finite h'.finite fun v ↦ he _)

theorem congr (h : Accounts f a) (he : ∀ v, f v = g v) : Accounts g a := funext he ▸ h

theorem add (h : Accounts f a) (h' : Accounts g b) : Accounts (fun v ↦ f v + g v) (a+b) := by
  refine ⟨h.finite.fun_add h'.finite, ?_⟩
  simp only [mul_add, sum_add_distrib, finsum_add_distrib h.finite h'.finite]
  linarith [h.value,h'.value]

theorem sub (h : Accounts f a) (h' : Accounts g b) : Accounts (fun v ↦ f v - g v) (a-b) := by
  refine ⟨h.finite.fun_sub h'.finite, ?_⟩
  simp only [mul_sub, sum_sub_distrib, finsum_sub_distrib h.finite h'.finite]
  linarith [h.value,h'.value]

theorem mul (c : ℝ) (h : Accounts f a) : Accounts (fun v ↦ c * f v) (c*a) := by
  refine ⟨h.finite.fun_mul_right (fun _ ↦ c), ?_⟩
  simp_rw [mul_left_comm (b := c)]
  rw [← mul_sum, ← mul_finsum, ← mul_add, h.value, mul_assoc]

theorem sumOf {I : Type*} (s : Finset I) {F : I → Place K → ℝ} {A : I → ℝ}
    (h : ∀ i, Accounts (F i) (A i)) :
    Accounts (fun v ↦ ∑ i ∈ s, F i v) (∑ i ∈ s, A i) := by
  refine ⟨HasFiniteSupport.sum (fun i ↦ (h i).finite) s, ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm, finsum_sum_comm _ _ (fun i _ ↦ (h i).finite), ← sum_add_distrib, sum_mul]
  exact sum_congr rfl fun i _ ↦ (h i).value

theorem archOnly (K : Type) [Field K] [NumberField K] (a : ℝ) : Accounts (arch (K := K) a) a := by
  constructor
  · change HasFiniteSupport (fun _ : PrimePlace K ↦ (0 : ℝ))
    simp [HasFiniteSupport]
  · change (∑ v : InfinitePlace K, (v.mult : ℝ) * a) + (∑ᶠ _v : PrimePlace K, (0 : ℝ)) = _
    rw [← sum_mul, finsum_zero, add_zero, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_comm]

theorem finiteOnly {h : PrimePlace K → ℝ} (hh : HasFiniteSupport h) :
    Accounts (finLoc h) ((∑ᶠ v, h v) / Module.finrank ℚ K) := by
  refine ⟨hh, ?_⟩
  rw [div_mul_cancel₀ _ (degree_pos K).ne']
  simp [finLoc]

theorem vector [Finite ι] {x : ι → K} (hx : x ≠ 0) : Accounts (logMag x) (tupleHeight x) := by
  constructor
  · apply (mag_support hx).subset
    intro v hv he
    change mag (ν v) x = 1 at he
    exact hv (by change log (mag (ν v) x) = 0; rw [he, log_one])
  · have h (w : AbsoluteValue K ℝ) : 0 < mag w x := mag_pos w hx
    have h₁ : 0 < ∏ v : InfinitePlace K, mag v.val x ^ v.mult := prod_pos fun v _ ↦ pow_pos (h _) _
    have h₂ : 0 < ∏ᶠ v : FinitePlace K, mag v.val x := by
      classical
      rw [finprod_def]
      split
      · exact prod_pos fun v _ ↦ h _
      · exact one_pos
    rw [tupleHeight, div_mul_cancel₀ _ (degree_pos K).ne', Height.logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hx]
    change _ = log ((∏ v : InfinitePlace K, mag v.val x ^ v.mult) *
      ∏ᶠ v : FinitePlace K, mag v.val x)
    rw [Real.log_mul h₁.ne' h₂.ne', Real.log_prod (fun v _ ↦ (pow_pos (h _) _).ne'),
      Real.log_finprod (fun v : FinitePlace K ↦ h v.val)]
    simp only [Real.log_pow]
    exact congrArg (_ + ·) (finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun v ↦ log (mag v.val x)))

theorem scalar {t : K} (ht : t ≠ 0) : Accounts (fun v : Place K ↦ log (av v t)) 0 := by
  have hn : (fun _ : Unit ↦ t) ≠ 0 := fun h ↦ ht (congrFun h ())
  have h := vector hn
  rw [tupleHeight, Height.logHeight_eq_zero_of_subsingleton, zero_div] at h
  exact h.congr fun v ↦ by simp [logMag, mag]

end Accounts
end UniformSmallPoints
