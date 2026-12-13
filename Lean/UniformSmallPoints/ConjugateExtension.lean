import UniformSmallPoints.Degree
/-! # Conjugacy commutes with extension of infinite ground fields -/
noncomputable section
namespace UniformSmallPoints
open Matrix Function
variable {K L : Type} [Field K] [Field L] {d : ℕ}

theorem extend_change (L : Type) [Field L] [Algebra K L] (A : Change K) :
    ∃ B : Change L, ∀ x, extendPoint L (act A x) = act B (extendPoint L x) := by
  let φ := algebraMap K L
  let M (a : Change K) := Matrix.toLin'.symm a.toLinearMap
  let T (a : Change K) := Matrix.toLin' (φ.mapMatrix (M a))
  have aux (a : Change K) : (T a).comp (T a.symm) = LinearMap.id := by
    have h : M a * M a.symm = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_one]
      simp [M]
    unfold T
    rw [← Matrix.toLin'_mul,← map_mul,h,map_one,Matrix.toLin'_one]
  let B : Change L := LinearEquiv.ofLinearMap (T A) (T A.symm) (aux A) (aux A.symm)
  refine ⟨B,fun x ↦ ?_⟩
  rw [act,act,extend_pt,extend_lift]
  apply congrArg pt
  have he : A (liftPoint x) = M A *ᵥ liftPoint x := by
    rw [← Matrix.toLin'_apply]
    simp [M]
  rw [he]
  exact funext (φ.map_mulVec (M A) (liftPoint x))

theorem pt_same {z w : Vec L} (hz : z ≠ 0) (hw : w ≠ 0) :
    z 0 * w 1 - z 1 * w 0 = 0 ↔ pt z = pt w := by
  obtain ⟨r,hr,he⟩ := pt_spec hz
  obtain ⟨s,hs,he'⟩ := pt_spec hw
  have h : z 0 * w 1 - z 1 * w 0 = r*s*bracket (pt z) (pt w) := by
    conv_lhs => rw [he,he']
    simp only [Pi.smul_apply,smul_eq_mul,bracket,liftPoint,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  rw [h,mul_eq_zero,or_iff_right (mul_ne_zero hr hs),bracket_eq_zero_iff]

theorem semiconj_of_infinite (F G : RatMap L d) (B : Change L)
    (h : {x | act B (F x) = G (act B x)}.Infinite) :
    Semiconj (act B) F G := by
  let u := fun z ↦ B (evaluate F.coeff z)
  let v := fun z ↦ evaluate G.coeff (B z)
  have hu (i : Fin 2) : Binary d (fun z ↦ u z i) := by
    simpa only [mul_one] using Binary.comp (linear_binary B i)
      (u := evaluate F.coeff) (fun j ↦ Form.component F.coeff j (fun _ ↦ trivial))
  have hv (i : Fin 2) : Binary d (fun z ↦ v z i) :=
    lin_binary_comp (Form.component G.coeff i (fun _ ↦ trivial)) B
  let f := fun z ↦ u z 0 * v z 1 - u z 1 * v z 0
  have hf : Binary (d+d) f := by
    simpa only [f,neg_one_mul,sub_eq_add_neg] using
      ((hu 0).mul (hv 1)).add (((hu 1).mul (hv 0)).scale (-1))
  have iff' (x : PLine L) : f (liftPoint x) = 0 ↔ act B (F x) = G (act B x) := by
    rw [show F x = pt (evaluate F.coeff (liftPoint x)) from rfl,act_pt B (F.evaluate_ne (lift_ne_zero x)),
      act,G.apply_pt (B.map_ne_zero_iff.mpr (lift_ne_zero x))]
    exact pt_same (B.map_ne_zero_iff.mpr (F.evaluate_ne (lift_ne_zero x)))
      (G.evaluate_ne (B.map_ne_zero_iff.mpr (lift_ne_zero x)))
  intro x
  apply (iff' x).mp
  by_contra hn
  exact h ((atMost_iff.mp (binary_zeros hf ⟨_,hn⟩)).1.subset (fun y hy ↦ (iff' y).mpr hy))

theorem Conjugate.extend (L : Type) [Field L] [Algebra K L] [Infinite K]
    {F G : RatMap K d} (h : Conjugate F G) : Conjugate (F.extend L) (G.extend L) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := extend_change L A
  refine ⟨B,semiconj_of_infinite _ _ _ ?_⟩
  apply (Set.infinite_univ.image (extend_inj (E := K) (K := L)).injOn).mono
  rintro _ ⟨x,_,rfl⟩
  change act B (F.extend L (extendPoint L x)) = G.extend L (act B (extendPoint L x))
  rw [← F.extend_semiconj x,← hB,← hB,hA, G.extend_semiconj]

end UniformSmallPoints
