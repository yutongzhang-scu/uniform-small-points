import UniformSmallPoints.RationalResultant
import UniformSmallPoints.Interpolation

/-! # Independence of the homogeneous lift

Agreement at 2d+1 distinct points forces proportional coefficients.
We also identify the local formula for the resultant with an actual
primitive lift over the completion.
-/
noncomputable section
namespace UniformSmallPoints
open Function Matrix Finset Real

variable {K I J : Type} [Field K] {d : ℕ}

theorem kernel_proportional [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hc : Fintype.card J = Fintype.card I + 1) (M : Matrix I J K)
    (hM : Surjective M.mulVec) {x y : J → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : M *ᵥ x = 0) (hy' : M *ᵥ y = 0) :
    ∃ r : K, r ≠ 0 ∧ y = r • x := by
  obtain ⟨j,hj⟩ := ne_iff.mp hx
  change x j ≠ 0 at hj
  obtain ⟨e⟩ := cut_equiv hc j
  let r := y j / x j
  let z := y - r • x
  have hz : z j = 0 := by simp [z,r,div_mul_cancel₀ _ hj]
  have hm : M *ᵥ z = 0 := by simp [z,mulVec_sub,mulVec_smul,hx',hy']
  have hcut : cut M j e *ᵥ (fun k ↦ z (e k)) = 0 := by
    funext i
    have hi := congrFun hm i
    rw [cut_mul M j e,hz,mul_zero,zero_add] at hi
    exact hi
  have hzero : (fun k ↦ z (e k)) = 0 :=
    mulVec_injective_iff_isUnit.mpr (cut_unit M hM hx' hj e) (by rw [hcut,mulVec_zero])
  have he : y = r • x := by
    apply sub_eq_zero.mp
    change z = 0
    funext i
    by_cases h : i = j
    · exact h.symm ▸ hz
    obtain ⟨k,hk⟩ := e.surjective ⟨i,h⟩
    have h' := congrFun hzero k
    change z (e k) = 0 at h'
    rw [hk] at h'
    exact h'
  exact ⟨r,fun hr ↦ hy (by rw [he,hr,zero_smul]),he⟩

theorem sylvester_smul (c : Coeff K d) (r : K) :
    sylvester (r • c) = r • sylvester c := by
  ext p q
  simp [sylvester,mul_sum,mul_ite]

theorem res_smul (c : Coeff K d) (r : K) :
    (sylvester (r • c)).det = r^(2*d) * (sylvester c).det := by
  rw [sylvester_smul,det_smul,card_idx]

namespace RatMap
variable {F G : RatMap K d}

theorem proportional_at {x : Fin (2*d+1) → PLine K} (hx : Injective x)
    (h : ∀ i, F (x i) = G (x i)) :
    ∃ r : K, r ≠ 0 ∧ G.coeff = r • F.coeff := by
  refine kernel_proportional (by simp [Idx]; omega) _ (F.full_rank hx) F.coeff_ne G.coeff_ne
    (funext fun i ↦ F.incidence_zero (x i)) ?_
  funext i
  change incidence d (x i) (F (x i)) ⬝ᵥ G.coeff = 0
  rw [h]
  exact G.incidence_zero _

theorem proportional [Infinite K] (h : ∀ x, F x = G x) :
    ∃ r : K, r ≠ 0 ∧ G.coeff = r • F.coeff := by
  let e : Fin (2*d+1) ↪ K :=
    (⟨Fin.val,Fin.val_injective⟩ : Fin (2*d+1) ↪ ℕ).trans (Infinite.natEmbedding K)
  exact proportional_at (x := fun i ↦ some (e i))
    (fun _ _ he ↦ e.injective (Option.some.inj he)) fun _ ↦ h _

theorem height_eq_of_apply_eq [NumberField K] (h : ∀ x, F x = G x) :
    F.height = G.height := by
  obtain ⟨r,hr,he⟩ := proportional h
  simp only [height,tupleHeight,he,Height.logHeight_smul_eq_logHeight _ hr]

def rescale (F : RatMap K d) (r : K) (hr : r ≠ 0) : RatMap K d where
  coeff := r • F.coeff
  positive := F.positive
  regular := by rw [res_smul]; exact mul_ne_zero (pow_ne_zero _ hr) F.regular

theorem rescale_apply (F : RatMap K d) {r : K} (hr : r ≠ 0) (x : PLine K) :
    F.rescale r hr x = F x := by
  have he : evaluate (r • F.coeff) (liftPoint x) = r • evaluate F.coeff (liftPoint x) := by
    funext i
    simp [evaluate,mul_sum,mul_assoc]
  change pt (evaluate (r • F.coeff) _) = _
  rw [he,pt_smul _ hr]
  rfl

end RatMap
section Completion
variable [NumberField K] (v : PrimePlace K) (F : RatMap (LocalFieldAt v) d)

/-- Every coefficient is integral and at least one is a unit. -/
def PrimitiveAt : Prop :=
  (∀ i, ‖F.coeff i‖ ≤ 1) ∧ ∃ i, ‖F.coeff i‖ = 1

theorem primitive_iff_mag : PrimitiveAt v F ↔ localMag v F = 1 := by
  constructor
  · rintro ⟨hl,i,hi⟩
    exact le_antisymm (ciSup_le hl) (hi.symm.trans_le
      (Finite.le_ciSup (fun j ↦ ‖F.coeff j‖) i))
  · intro h
    obtain ⟨i,hi⟩ := local_max v F
    exact ⟨fun i ↦ (Finite.le_ciSup (fun j ↦ ‖F.coeff j‖) i).trans_eq h, i,hi.trans h⟩

theorem mag_scale {G : RatMap (LocalFieldAt v) d} {r : LocalFieldAt v}
    (h : G.coeff = r • F.coeff) : localMag v G = ‖r‖ * localMag v F := by
  have he (i) : ‖G.coeff i‖ = ‖r‖ * ‖F.coeff i‖ := by
    rw [h,Pi.smul_apply,smul_eq_mul,norm_mul]
  obtain ⟨i,hi⟩ := local_max v F
  refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
  · rw [he]
    exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun k ↦ ‖F.coeff k‖) j) (norm_nonneg _)
  · rw [← hi,← he]
    exact Finite.le_ciSup (fun j ↦ ‖G.coeff j‖) i

theorem loss_scale {G : RatMap (LocalFieldAt v) d} {r : LocalFieldAt v} (hr : r ≠ 0)
    (h : G.coeff = r • F.coeff) : localLoss v G = localLoss v F := by
  rw [localLoss,localLoss,mag_scale v F h,h,res_smul,norm_mul,norm_pow,
    log_mul (norm_ne_zero_iff.mpr hr) (local_pos v F).ne',
    log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hr)) (norm_ne_zero_iff.mpr F.regular),log_pow]
  ring

theorem loss_eq_of_apply_eq {G : RatMap (LocalFieldAt v) d} (h : ∀ x, F x = G x) :
    localLoss v G = localLoss v F := by
  let : Infinite (LocalFieldAt v) := Infinite.of_injective (algebraMap K (LocalFieldAt v)) (algebraMap K (LocalFieldAt v)).injective
  obtain ⟨r,hr,he⟩ := RatMap.proportional h
  exact loss_scale v F hr he

theorem primitive_loss (hp : PrimitiveAt v F) :
    localLoss v F = -log ‖(sylvester F.coeff).det‖ := by
  rw [localLoss,(primitive_iff_mag v F).mp hp,log_one,mul_zero,zero_sub]

theorem primitive_lift : ∃ G : RatMap (LocalFieldAt v) d,
    (∀ x, F x = G x) ∧ PrimitiveAt v G ∧
    localLoss v F = -log ‖(sylvester G.coeff).det‖ := by
  obtain ⟨i,hi⟩ := local_max v F
  have hn := (local_pos v F).trans_eq hi.symm
  have hr := inv_ne_zero (norm_pos_iff.mp hn)
  let G := F.rescale _ hr
  have he : ∀ x, F x = G x := fun x ↦ (F.rescale_apply hr x).symm
  have hp : PrimitiveAt v G := by
    rw [primitive_iff_mag,mag_scale v F (G := G) (r := (F.coeff i)⁻¹) rfl,norm_inv,hi,
        inv_mul_cancel₀ (local_pos v F).ne']
  exact ⟨G,he,hp,(loss_eq_of_apply_eq v F he).symm.trans (primitive_loss v G hp)⟩

/-- The minimum in §6.1 is attained on a genuine primitive lift. -/
theorem RatMap.primitive_minimum (A : RatMap K d) :
    IsLeast {a : ℝ | ∃ G : RatMap (LocalFieldAt v) d,
      Conjugate (A.extend (LocalFieldAt v)) G ∧ PrimitiveAt v G ∧
      -log ‖(sylvester G.coeff).det‖ = a}
      (A.exponentAt v * log v.asIdeal.absNorm) := by
  constructor
  · obtain ⟨B,hB,hb⟩ := A.exponent_attained v
    obtain ⟨G,he,hp,hg⟩ := primitive_lift v B
    have hc : Conjugate B G := by
      refine ⟨LinearEquiv.refl _ _,fun x ↦ ?_⟩
      simpa [act] using he x
    exact ⟨G,hB.trans hc,hp,hg.symm.trans hb⟩
  · rintro a ⟨G,hG,hp,rfl⟩
    rw [← primitive_loss v G hp]
    exact A.exponent_le_local v hG

end Completion
end UniformSmallPoints
