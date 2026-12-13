import UniformSmallPoints.HigherABC

/-! # The ramification charge is bounded by the log discriminant -/

noncomputable section
namespace UniformSmallPoints
open NumberField Finset Function Real
variable {E : Type} [Field E] [NumberField E]

attribute [local instance] FractionRing.liftAlgebra

theorem ramification_divides (v : PrimePlace E) :
    v.asIdeal ^ (v.asIdeal.ramificationIdx (𝓞 ℚ) - 1) ∣ differentIdeal (𝓞 ℚ) (𝓞 E) := by
  have hp := Ideal.under_ne_bot (𝓞 ℚ) v.ne_bot
  have : (v.asIdeal.under (𝓞 ℚ)).IsMaximal := Ideal.IsMaximal.under _ _
  apply pow_sub_one_dvd_differentIdeal _ _ _ hp
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ v.asIdeal hp]
  exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'

theorem ramification_finite (E : Type) [Field E] [NumberField E] :
    HasFiniteSupport (fun v : PrimePlace E ↦
      ((v.asIdeal.ramificationIdx (𝓞 ℚ) : ℝ) - 1) * log v.asIdeal.absNorm) := by
  have h : differentIdeal (𝓞 ℚ) (𝓞 E) ≠ 0 := differentIdeal_ne_bot
  apply (Ideal.finite_factors h).subset
  intro v hv
  have hv' : v.asIdeal.ramificationIdx (𝓞 ℚ) ≠ 1 := by
    intro he
    exact hv (by simp [he])
  have hp := v.asIdeal.ramificationIdx_pos (𝓞 ℚ)
  exact dvd_trans (dvd_pow_self _ (by omega)) (ramification_divides v)

theorem ramification_prod (S : Finset (PrimePlace E)) :
    ∏ v ∈ S, (v.asIdeal.absNorm ^ (v.asIdeal.ramificationIdx (𝓞 ℚ) - 1)) ∣
      (discr E).natAbs := by
  have hd : (∏ v ∈ S, v.asIdeal ^ (v.asIdeal.ramificationIdx (𝓞 ℚ) - 1)) ∣
      differentIdeal (𝓞 ℚ) (𝓞 E) := by
    refine Finset.prod_dvd_of_coprime ?_ fun v _ ↦ ramification_divides v
    intro v _ w _ hvw
    exact (Ideal.isCoprime_of_isMaximal (fun he ↦ hvw
      (IsDedekindDomain.HeightOneSpectrum.ext he))).pow
  have h := map_dvd Ideal.absNorm hd
  rw [map_prod] at h
  simp only [map_pow] at h
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ (𝓞 ℚ) E (𝓞 E)]
  exact h.trans (dvd_mul_right _ _)

theorem charge_le_discriminant (E : Type) [Field E] [NumberField E] :
    charge ℚ E ≤ normalizedLogDiscriminant E := by
  classical
  apply div_le_div_of_nonneg_right _ (degree_pos E).le
  rw [finsum_def,dite_eq_left (ramification_finite E)]
  generalize (ramification_finite E).toFinset = S
  have hp (v : PrimePlace E) : 0 < (v.asIdeal.absNorm : ℝ) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero E)) (ramification_prod S)
  have hu := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_prod,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at hu
  simp only [Nat.cast_pow] at hu
  refine le_trans ?_ (Real.log_le_log (prod_pos (fun v _ ↦ pow_pos (hp v) _)) hu)
  rw [Real.log_prod (fun v _ ↦ (pow_pos (hp v) _).ne')]
  exact le_of_eq (sum_congr rfl fun v _ ↦ by
    rw [Real.log_pow,Nat.cast_sub (v.asIdeal.ramificationIdx_pos (𝓞 ℚ)),Nat.cast_one])

end UniformSmallPoints
