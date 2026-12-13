import UniformSmallPoints.Degree
/-! # The valuation of a primitive resultant over the completion -/
noncomputable section
namespace UniformSmallPoints
open NumberField Real Finset Matrix Classical
variable {K : Type} [Field K] [NumberField K] {d : ℕ}
variable (v : PrimePlace K)

abbrev LocalFieldAt (v : PrimePlace K) := v.adicCompletion K

theorem log_discrete {x : LocalFieldAt v} (hx : x ≠ 0) :
    ∃ n : ℤ, log ‖x‖ = n * log v.asIdeal.absNorm := by
  have hn : Valued.v x ≠ 0 := by simpa using hx
  refine ⟨Multiplicative.toAdd (WithZero.unzero hn),?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hn,NNReal.coe_zpow,
    Real.log_zpow]
  simp

def localMag (F : RatMap (LocalFieldAt v) d) := ⨆ i, ‖F.coeff i‖

theorem local_max (F : RatMap (LocalFieldAt v) d) :
    ∃ i, ‖F.coeff i‖ = localMag v F := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j ↦ ‖F.coeff j‖) univ_nonempty
  exact ⟨i,le_antisymm (Finite.le_ciSup (fun j ↦ ‖F.coeff j‖) i) (ciSup_le fun j ↦ hi j (mem_univ _))⟩

theorem local_pos (F : RatMap (LocalFieldAt v) d) : 0 < localMag v F := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp F.coeff_ne
  exact (norm_pos_iff.mpr hi).trans_le (Finite.le_ciSup (fun j ↦ ‖F.coeff j‖) i)

def localLoss (F : RatMap (LocalFieldAt v) d) :=
  (2*d : ℕ) * log (localMag v F) - log ‖(sylvester F.coeff).det‖

theorem local_det_le (F : RatMap (LocalFieldAt v) d) :
    ‖(sylvester F.coeff).det‖ ≤ localMag v F ^ (2*d) := by
  rw [Matrix.det_apply]
  have hna : IsNonarchimedean (fun x : LocalFieldAt v ↦ ‖x‖) :=
    IsUltrametricDist.isNonarchimedean_norm
  apply (hna.apply_sum_le_sup univ_nonempty).trans
  apply sup'_le
  intro σ _
  have hsign (x : LocalFieldAt v) : ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs,Units.smul_def]
  rw [hsign,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (g := fun _ ↦ localMag v F)
    (fun i _ ↦ ?_)).trans_eq (by rw [prod_const,card_univ,card_idx])
  rcases sylvester_entry F.coeff (σ i) i with h|⟨k,h⟩
  · rw [h,norm_zero]; exact (local_pos v F).le
  · rw [h]; exact Finite.le_ciSup (fun j ↦ ‖F.coeff j‖) _

theorem log_prime_pos : 0 < log v.asIdeal.absNorm :=
  Real.log_pos (Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v))

theorem local_integral (F : RatMap (LocalFieldAt v) d) :
    ∃ n : ℕ, localLoss v F = n * log v.asIdeal.absNorm := by
  obtain ⟨i,hi⟩ := local_max v F
  have ht := log_le_log (norm_pos_iff.mpr F.regular) (local_det_le v F)
  rw [log_pow] at ht
  obtain ⟨a,ha⟩ := log_discrete v (norm_pos_iff.mp ((local_pos v F).trans_eq hi.symm))
  obtain ⟨b,hb⟩ := log_discrete v F.regular
  rw [hi] at ha
  let t : ℤ := (2*d : ℕ)*a-b
  have he : localLoss v F = (t:ℝ)*log v.asIdeal.absNorm := by
    rw [localLoss,ha,hb]
    unfold t; push_cast; ring
  have hn : 0 ≤ t := by
    have hh : 0 ≤ localLoss v F := sub_nonneg.mpr ht
    rw [he] at hh
    exact_mod_cast nonneg_of_mul_nonneg_left hh (log_prime_pos v)
  exact ⟨t.toNat,by rw [he,show (t.toNat : ℝ) = (t:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn]⟩

theorem loss_extend (F : RatMap K d) :
    localLoss v (F.extend (LocalFieldAt v)) = F.loss v := by
  have he : sylvester (F.extend (LocalFieldAt v)).coeff =
      (FinitePlace.embedding v).mapMatrix (sylvester F.coeff) := by
    change sylvester (FinitePlace.embedding v ∘ F.coeff) = _
    ext p q
    simp [sylvester,map_sum,apply_ite (FinitePlace.embedding v)]
  rw [localLoss,he,← RingHom.map_det]
  rfl

end UniformSmallPoints
