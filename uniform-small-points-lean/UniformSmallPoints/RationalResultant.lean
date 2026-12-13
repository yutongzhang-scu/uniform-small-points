import UniformSmallPoints.Resultant

/-! # The alternative in §6.1 with rational changes at each prime -/
noncomputable section
namespace UniformSmallPoints
open NumberField Real Finset Classical Module
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
namespace RatMap
variable (F : RatMap K d)

def rationalAttained (v : PrimePlace K) (n : ℕ) : Prop :=
  ∃ G : RatMap K d, Conjugate F G ∧ G.loss v = n * log v.asIdeal.absNorm

theorem rationalAttainable (v : PrimePlace K) : ∃ n, F.rationalAttained v n := by
  obtain ⟨n,hn⟩ := local_integral v (F.extend (LocalFieldAt v))
  exact ⟨n,F,Conjugate.refl _,(loss_extend v F).symm.trans hn⟩

def rationalExponent (v : PrimePlace K) : ℕ := Nat.find (F.rationalAttainable v)

theorem exponent_le_rational (v : PrimePlace K) : F.exponentAt v ≤ F.rationalExponent v := by
  obtain ⟨G,hg,he⟩ := Nat.find_spec (F.rationalAttainable v)
  exact Nat.find_min' (F.attainable v) ⟨_,hg.extend _,(loss_extend v G).trans he⟩

theorem rationalExponent_le {G : RatMap K d} (hg : Conjugate F G) (v : PrimePlace K) :
    F.rationalExponent v * log v.asIdeal.absNorm ≤ G.loss v := by
  obtain ⟨n,hn⟩ := local_integral v (G.extend (LocalFieldAt v))
  have he := (loss_extend v G).symm.trans hn
  rw [he]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' (F.rationalAttainable v)
    ⟨G,hg,he⟩)) (log_prime_pos v).le

theorem rationalExponent_support {G : RatMap K d} (hg : Conjugate F G) :
    Function.support F.rationalExponent ⊆ (G.badPlaces : Set (PrimePlace K)) := by
  intro v hv
  by_contra hn
  have h := F.rationalExponent_le hg v
  rw [G.loss_zero (G.good_of_not_mem hn)] at h
  exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)) (log_prime_pos v)).not_ge h

def rationalResultant : Ideal (𝓞 K) :=
  ∏ v ∈ F.badPlaces, v.asIdeal ^ F.rationalExponent v

theorem rationalResultant_eq {G : RatMap K d} (hg : Conjugate F G) :
    F.rationalResultant = ∏ v ∈ G.badPlaces, v.asIdeal ^ F.rationalExponent v := by
  have s := F.badPlaces.finite_toSet.subset (F.rationalExponent_support (Conjugate.refl F))
  have h (H : RatMap K d) (hh : Conjugate F H) :
      ∏ v ∈ s.toFinset, v.asIdeal ^ F.rationalExponent v =
        ∏ v ∈ H.badPlaces, v.asIdeal ^ F.rationalExponent v := by
    apply prod_subset
    · exact fun v hv ↦ F.rationalExponent_support hh (s.mem_toFinset.mp hv)
    · intro v _ hv
      have hz : F.rationalExponent v = 0 := not_not.mp (fun he ↦ hv (s.mem_toFinset.mpr he))
      rw [hz,pow_zero]
  exact (h F (Conjugate.refl F)).symm.trans (h G hg)

def rationalResultantHeight := log F.rationalResultant.absNorm / finrank ℚ K

theorem rationalResultantHeight_le {G : RatMap K d} (hg : Conjugate F G) :
    F.rationalResultantHeight ≤ G.resultCost := by
  apply div_le_div_of_nonneg_right _ (degree_pos K).le
  rw [F.rationalResultant_eq hg,map_prod,Nat.cast_prod,finsum_eq_sum_of_support_subset _
    (s := G.badPlaces) (by intro v hv; exact (G.mem_bad v).mpr fun he ↦ hv (G.loss_zero he))]
  simp only [map_pow,Nat.cast_pow]
  rw [log_prod (fun v _ ↦ pow_ne_zero _ (by exact_mod_cast
    (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'))]
  exact sum_le_sum (fun v _ ↦ by rw [log_pow]; exact F.rationalExponent_le hg v)

theorem rationalResultantHeight_bound :
    F.rationalResultantHeight ≤ heightConstant d * F.minimalScale := by
  obtain ⟨G,hg,hm⟩ := F.exists_minimal
  rw [F.minimalScale_eq hg hm]
  apply ((F.rationalResultantHeight_le hg).trans G.resultCost_bound).trans
  have hl : 0 ≤ log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) d)])
  have hh := G.height_nonneg
  have hr := log_factorial_nonneg (2*d)
  unfold heightConstant scale
  push_cast
  nlinarith [mul_nonneg hl hh,mul_nonneg hr hh,Nat.cast_nonneg (α := ℝ) d]

end RatMap
end UniformSmallPoints
