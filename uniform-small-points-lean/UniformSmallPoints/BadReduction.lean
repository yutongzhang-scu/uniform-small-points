import UniformSmallPoints.Model

/-! # The primes of bad reduction and their weight -/

noncomputable section
namespace UniformSmallPoints
open Finset Function NumberField Real
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem norm_gap (v : PrimePlace K) {a : K} (h : 1 < ν v a) :
    (v.asIdeal.absNorm : ℝ) ≤ ν v a := by
  change 1 < ‖FinitePlace.embedding v a‖ at h
  change (v.asIdeal.absNorm : ℝ) ≤ ‖FinitePlace.embedding v a‖
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (by aesop)]
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  norm_cast
  conv_lhs => rw [← zpow_one (v.asIdeal.absNorm : NNReal)]
  apply zpow_le_zpow_right₀ he.le
  simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
    WithZero.lt_unzero_iff] using Valued.toNormedField.one_lt_norm_iff.1 h

theorem log_norm_gap (v : PrimePlace K) {a b : K} (ha : a ≠ 0) (h : ν v a < ν v b) :
    log (ν v a) + log v.asIdeal.absNorm ≤ log (ν v b) := by
  have h₁ := (ν v).pos_iff.mpr ha
  have h₂ := h₁.trans h
  have h₃ : 1 < ν v (b/a) := by rw [map_div₀]; exact (one_lt_div h₁).mpr h
  have h₄ : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have he := Real.log_le_log h₄ (norm_gap v h₃)
  rw [map_div₀, log_div h₂.ne' h₁.ne'] at he
  linarith

omit [NumberField K] in
theorem exists_mag {I : Type} [Finite I] [Nonempty I] (w : AbsoluteValue K ℝ) (x : I → K) :
    ∃ i, w (x i) = mag w x := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j ↦ w (x j)) univ_nonempty
  exact ⟨i,le_antisymm (le_mag _ _ _) (mag_le _ (fun j ↦ hi j (mem_univ _)))⟩

namespace RatMap
variable (F : RatMap K d)

theorem bad_finite : {v : PrimePlace K | ¬ F.Good v}.Finite := by
  apply ((ν_support F.regular).union (mag_support F.coeff_ne)).subset
  intro v hv
  by_contra hn
  simp only [Set.mem_union, mem_mulSupport, not_or, not_not] at hn
  exact hv (by rw [Good, hn.1, hn.2, one_pow])

def badPlaces : Finset (PrimePlace K) := F.bad_finite.toFinset

@[simp] theorem mem_bad (v : PrimePlace K) : v ∈ F.badPlaces ↔ ¬ F.Good v :=
  Set.Finite.mem_toFinset _

theorem good_of_not_mem {v : PrimePlace K} (hv : v ∉ F.badPlaces) : F.Good v :=
  not_not.mp (mt (F.mem_bad v).mpr hv)

def loss (v : PrimePlace K) : ℝ :=
  (2*d : ℕ) * log (mag (ν v) F.coeff) - log (ν v (sylvester F.coeff).det)

theorem loss_zero {v : PrimePlace K} (h : F.Good v) : F.loss v = 0 := by
  rw [loss, h, log_pow, sub_self]

theorem loss_ge {v : PrimePlace K} (h : v ∈ F.badPlaces) :
    log v.asIdeal.absNorm ≤ F.loss v := by
  have hs := av_resultant (.inr v) F.coeff
  simp only [av,archFactor,Sum.elim_inr,one_mul] at hs
  obtain ⟨i,hi⟩ := exists_mag (ν v) F.coeff
  have hl := hs.lt_of_ne ((F.mem_bad v).mp h)
  have h' : ν v (sylvester F.coeff).det < ν v (F.coeff i ^ (2*d)) := by
    rw [map_pow,hi]
    exact hl
  have hh := log_norm_gap v F.regular h'
  rw [map_pow, hi, log_pow] at hh
  rw [loss]
  linarith

theorem loss_support : HasFiniteSupport F.loss := by
  apply F.bad_finite.subset
  intro v hv h
  exact hv (F.loss_zero h)

def resultCost : ℝ := (∑ᶠ v, F.loss v) / Module.finrank ℚ K

theorem resultCost_bound : F.resultCost ≤ (2*d : ℕ) * F.height + log (2*d).factorial := by
  have h := (Accounts.scalar F.regular).add (Accounts.finiteOnly F.loss_support)
  rw [zero_add] at h
  refine h.le (((Accounts.vector F.coeff_ne).mul _).add (Accounts.archOnly K _)) ?_
  intro v
  cases v with
  | inl v =>
    have hs := Real.log_le_log ((av (.inl v)).pos_iff.mpr F.regular)
      (av_resultant (.inl v) F.coeff)
    rw [log_mul (archFactor_pos _ (Nat.factorial_pos _)).ne'
      (pow_pos (mag_pos _ F.coeff_ne) _).ne', log_archFactor, log_pow, add_comm] at hs
    simp only [finLoc,Sum.elim_inl,add_zero]
    exact hs
  | inr v =>
    simp only [av,logMag,finLoc,arch,Sum.elim_inr,loss]
    linarith

/-- The first inequality in Lemma 4.1, with its stated constant. -/
theorem bad_weight : weight F.badPlaces ≤ 2*d * F.height + log (2*d).factorial := by
  have ht : weight F.badPlaces ≤ F.resultCost := by
    rw [resultCost, finsum_eq_sum_of_support_subset _ (s := F.badPlaces) (by
      intro v hv
      exact (F.mem_bad v).mpr fun hg ↦ hv (F.loss_zero hg)), sum_div]
    exact sum_le_sum fun v hv ↦ div_le_div_of_nonneg_right (F.loss_ge hv) (degree_pos K).le
  simpa using ht.trans F.resultCost_bound

theorem bad_cost : weight F.badPlaces ≤ heightConstant d * F.scale := by
  have hl : 0 ≤ log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) d)])
  have hh := F.height_nonneg
  have hr := log_factorial_nonneg (2*d)
  apply F.bad_weight.trans
  unfold heightConstant scale
  nlinarith [mul_nonneg hl hh, mul_nonneg hr hh, Nat.cast_nonneg (α := ℝ) d]

end RatMap
end UniformSmallPoints
