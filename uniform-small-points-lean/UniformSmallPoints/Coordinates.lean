import UniformSmallPoints.Baker

/-! # Projective linear changes of coordinates -/

noncomputable section
namespace UniformSmallPoints
open Function Matrix Finset Submodule

abbrev Change (K : Type) [Field K] := Vec K ≃ₗ[K] Vec K

variable {K : Type} [Field K] {d n : ℕ}

def act (L : Change K) (x : PLine K) : PLine K := pt (L (liftPoint x))

theorem act_pt (L : Change K) {z : Vec K} (hz : z ≠ 0) : act L (pt z) = pt (L z) := by
  obtain ⟨r,hr,he⟩ := pt_spec hz
  rw [act, show L z = r • L (liftPoint (pt z)) from
    (congrArg L he).trans (map_smul _ _ _), pt_smul _ hr]

theorem act_trans (L M : Change K) (x : PLine K) :
    act (L.trans M) x = act M (act L x) :=
  (act_pt M (L.map_ne_zero_iff.mpr (lift_ne_zero x))).symm

@[simp] theorem act_inv (L : Change K) (x : PLine K) : act L.symm (act L x) = x := by
  rw [← act_trans]
  simp [act]

@[simp] theorem inv_act (L : Change K) (x : PLine K) : act L (act L.symm x) = x :=
  act_inv L.symm x

theorem act_bij (L : Change K) : Bijective (act L) :=
  ⟨LeftInverse.injective (act_inv L),RightInverse.surjective (inv_act L)⟩

theorem linear_binary (L : Change K) (i : Fin 2) : Binary 1 (fun z ↦ L z i) := by
  let M := Matrix.toLin'.symm L.toLinearMap
  have h (z : Vec K) : L z = M *ᵥ z := by
    rw [← Matrix.toLin'_apply, show Matrix.toLin' M = L.toLinearMap by simp [M]]
    rfl
  simp_rw [h]
  exact Form.sum univ (u := fun j z ↦ M i j * z j)
    (fun j ↦ Binary.scale (Form.coord j trivial) _)

theorem linear_combo (L : Change K) (i : Fin 2) :
    ∃ a : Fin 2 → K, ∀ z, L z i = ∑ j, a j * z j := by
  let M := Matrix.toLin'.symm L.toLinearMap
  refine ⟨M i,fun z ↦ ?_⟩
  change L z i = (M *ᵥ z) i
  rw [← Matrix.toLin'_apply, show Matrix.toLin' M = L.toLinearMap by simp [M]]
  rfl

theorem normalize_change {a b c : PLine K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L : Change K, act L = normalize a b c := by
  let M : Matrix (Fin 2) (Fin 2) K :=
    !![x₁ b * bracket a c, -x₀ b * bracket a c;
       x₁ c * bracket a b, -x₀ c * bracket a b]
  have hd : M.det = bracket b c * bracket a b * bracket a c := by
    simp [M,det_fin_two,bracket]
    ring
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det,hd]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (bracket_ne hbc) (bracket_ne hab))
      (bracket_ne hac))
  let L := LinearEquiv.ofBijective (Matrix.toLin' M)
    ⟨Matrix.mulVec_injective_of_isUnit hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  refine ⟨L,?_⟩
  funext x
  change pt (M *ᵥ liftPoint x) = normalize a b c x
  unfold pt normalize
  congr 1 <;> simp [M,mulVec,dotProduct,Fin.sum_univ_two,liftPoint,bracket] <;> ring

theorem spans_to_regular [Infinite K] {F : Coeff K d} (h : spans (sylForms F) (2*d)) :
    (sylvester F).det ≠ 0 := by
  classical
  let e : Fin (2*d) ↪ K := (⟨Fin.val,Fin.val_injective⟩ : Fin (2*d) ↪ ℕ).trans (Infinite.natEmbedding K)
  let x : Fin (2*d) → PLine K := fun i ↦ some (e i)
  have hx : Injective x := fun i j he ↦ e.injective (Option.some.inj he)
  let s : Idx d ≃ Fin (2*d) := finProdFinEquiv
  have hh : spans (fun j ↦ sylForms F (s.symm j)) (2*d) := by
    intro i
    have hr : Set.range (fun j ↦ sylForms F (s.symm j)) = Set.range (sylForms F) :=
      by
        ext a
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨_,rfl⟩
        · rintro ⟨p,rfl⟩
          exact ⟨s p,congrArg (sylForms F) (s.symm_apply_apply p)⟩
    rw [hr]
    exact h i
  have hu := columns_unit hh hx
  let A := (sylvester F).submatrix s.symm s.symm
  have he : columns (fun j ↦ sylForms F (s.symm j)) x = vander x * Aᵀ := by
    ext i j
    rw [columns,of_apply,syl_repr,mul_apply,← s.symm.sum_comp]
    apply sum_congr rfl
    intro q _
    rw [vander_apply,transpose_apply,show A j q = sylvester F (s.symm j) (s.symm q) from rfl,
      highPowers,show finProdFinEquiv (s.symm q) = q from s.apply_symm_apply _,mul_comm]
  rw [Matrix.isUnit_iff_isUnit_det,he,det_mul,det_transpose,isUnit_iff_ne_zero] at hu
  have ha := (mul_ne_zero_iff.mp hu).2
  rwa [show A = _ from rfl, Matrix.det_submatrix_equiv_self] at ha

end UniformSmallPoints
