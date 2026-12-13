import UniformSmallPoints.LocalResultant
import UniformSmallPoints.ConjugateExtension

/-! # Minimal resultant ideal, with separate minimization at each prime -/
noncomputable section
namespace UniformSmallPoints
open NumberField Real Finset Classical Module
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
namespace RatMap
variable (F : RatMap K d)

/-- Allow all changes of coordinates over the completion. -/
def attained (v : PrimePlace K) (n : ℕ) : Prop :=
  ∃ H : RatMap (LocalFieldAt v) d, Conjugate (F.extend (LocalFieldAt v)) H ∧
      localLoss v H = n * log v.asIdeal.absNorm

theorem attainable (v : PrimePlace K) : ∃ n, F.attained v n := by
  obtain ⟨n,hn⟩ := local_integral v (F.extend (LocalFieldAt v))
  exact ⟨n,_,Conjugate.refl _,hn⟩

def exponentAt (v : PrimePlace K) : ℕ := Nat.find (F.attainable v)

theorem exponent_attained (v : PrimePlace K) : F.attained v (F.exponentAt v) :=
  Nat.find_spec (F.attainable v)

theorem exponent_le {G : RatMap K d} (hg : Conjugate F G) (v : PrimePlace K) :
    F.exponentAt v * log v.asIdeal.absNorm ≤ G.loss v := by
  obtain ⟨n,hn⟩ := local_integral v (G.extend (LocalFieldAt v))
  have h : F.attained v n := ⟨_,hg.extend _,hn⟩
  rw [← loss_extend v G,hn]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' (F.attainable v) h))
    (log_prime_pos v).le

theorem exponent_le_local (v : PrimePlace K) {H : RatMap (LocalFieldAt v) d}
    (hh : Conjugate (F.extend (LocalFieldAt v)) H) :
    F.exponentAt v * log v.asIdeal.absNorm ≤ localLoss v H := by
  obtain ⟨n,hn⟩ := local_integral v H
  rw [hn]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.find_min' (F.attainable v) ⟨H,hh,hn⟩)) (log_prime_pos v).le

theorem exponent_support {G : RatMap K d} (hg : Conjugate F G) :
    Function.support F.exponentAt ⊆ (G.badPlaces : Set (PrimePlace K)) := by
  intro v hv
  by_contra hn
  have h := F.exponent_le hg v
  rw [G.loss_zero (G.good_of_not_mem hn)] at h
  exact (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)) (log_prime_pos v)).not_ge h

def minimalResultant : Ideal (𝓞 K) :=
  ∏ v ∈ F.badPlaces, v.asIdeal ^ F.exponentAt v

theorem resultant_eq {G : RatMap K d} (hg : Conjugate F G) :
    F.minimalResultant = ∏ v ∈ G.badPlaces, v.asIdeal ^ F.exponentAt v := by
  have s := F.badPlaces.finite_toSet.subset (F.exponent_support (Conjugate.refl F))
  have h (H : RatMap K d) (hh : Conjugate F H) :
      ∏ v ∈ s.toFinset, v.asIdeal ^ F.exponentAt v =
        ∏ v ∈ H.badPlaces, v.asIdeal ^ F.exponentAt v := by
    apply prod_subset
    · exact fun v hv ↦ F.exponent_support hh (s.mem_toFinset.mp hv)
    · intro v _ hv
      have hz : F.exponentAt v = 0 := not_not.mp (fun he ↦ hv (s.mem_toFinset.mpr he))
      rw [hz,pow_zero]
  exact (h F (Conjugate.refl F)).symm.trans (h G hg)

def resultantHeight := log F.minimalResultant.absNorm / finrank ℚ K

theorem resultantHeight_le {G : RatMap K d} (hg : Conjugate F G) :
    F.resultantHeight ≤ G.resultCost := by
  apply div_le_div_of_nonneg_right _ (degree_pos K).le
  rw [F.resultant_eq hg,map_prod,Nat.cast_prod,finsum_eq_sum_of_support_subset _
    (s := G.badPlaces) (by intro v hv; exact (G.mem_bad v).mpr fun he ↦ hv (G.loss_zero he))]
  simp only [map_pow,Nat.cast_pow]
  rw [log_prod (fun v _ ↦ pow_ne_zero _ (by exact_mod_cast
    (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'))]
  exact sum_le_sum (fun v _ ↦ by rw [log_pow]; exact F.exponent_le hg v)

theorem resultantHeight_bound :
    F.resultantHeight ≤ heightConstant d * F.minimalScale := by
  obtain ⟨G,hg,hm⟩ := F.exists_minimal
  rw [F.minimalScale_eq hg hm]
  apply ((F.resultantHeight_le hg).trans G.resultCost_bound).trans
  have hl : 0 ≤ log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) d)])
  have hh := G.height_nonneg
  have hr := log_factorial_nonneg (2*d)
  unfold heightConstant scale
  push_cast
  nlinarith [mul_nonneg hl hh,mul_nonneg hr hh,Nat.cast_nonneg (α := ℝ) d]

end RatMap
end UniformSmallPoints
