import UniformSmallPoints.Minimum

/-! # A full rank system with one more column than rows

Delete a column where a kernel vector is nonzero. The remaining matrix is
invertible. Cramer's rule then bounds all projective coordinates using
only determinants of the row size, without an extra normalization row.
-/

noncomputable section
namespace UniformSmallPoints
open Function Matrix Finset Real
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq J]

def cut (M : Matrix I J K) (j : J) (e : I ≃ {l // l ≠ j}) : Matrix I I K :=
  Matrix.of fun i k ↦ M i (e k)

theorem cut_mul (M : Matrix I J K) (j : J) (e : I ≃ {l // l ≠ j}) (x : J → K) (i : I) :
    (M *ᵥ x) i = M i j * x j + (cut M j e *ᵥ (fun k ↦ x (e k))) i := by
  simp only [mulVec,dotProduct,cut,of_apply]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
  exact congrArg (_ + ·) (e.sum_comp (fun l ↦ M i l * x l)).symm

theorem cut_unit [DecidableEq I] (M : Matrix I J K) (hM : Surjective M.mulVec)
    {x : J → K} (hx : M *ᵥ x = 0) {j : J} (hj : x j ≠ 0) (e : I ≃ {l // l ≠ j}) :
    IsUnit (cut M j e) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro b
  obtain ⟨z,hz⟩ := hM b
  let y := z - (z j / x j) • x
  have hy : y j = 0 := by simp [y,div_mul_cancel₀ _ hj]
  have he : M *ᵥ y = b := by rw [show y = _ from rfl, mulVec_sub,mulVec_smul,hx,smul_zero,sub_zero,hz]
  refine ⟨fun k ↦ y (e k), ?_⟩
  funext i
  have h := congrFun he i
  rw [cut_mul M j e,hy,mul_zero,zero_add] at h
  exact h

theorem cut_equiv (hc : Fintype.card J = Fintype.card I + 1) (j : J) :
    Nonempty (I ≃ {l // l ≠ j}) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_subtype_compl (fun l ↦ l = j)]
  simp [hc]

theorem kernel_bound [DecidableEq I] [Nonempty J] [NumberField K] (v : Place K)
    {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) (M : Matrix I J K)
    (h : ∀ i j, av v (M i j) ≤ b i) {x : J → K} (hx : M *ᵥ x = 0)
    {j : J} (hj : x j ≠ 0) (e : I ≃ {l // l ≠ j}) :
    av v (cut M j e).det * mag (av v) ((x j)⁻¹ • x) ≤
      archFactor (Fintype.card I).factorial v * ∏ i, b i := by
  let y := (x j)⁻¹ • x
  have hy : y j = 1 := inv_mul_cancel₀ hj
  have he : M *ᵥ y = 0 := by simp [y,mulVec_smul,hx]
  let A := cut M j e
  let z := fun k ↦ y (e k)
  have ha (i : I) : (A *ᵥ z) i = -(M i j) := by
    have hh := congrFun he i
    rw [cut_mul M j e,hy,mul_one,Pi.zero_apply] at hh
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh)
  have h₁ (l : J) : av v A.det * av v (y l) ≤
      archFactor (Fintype.card I).factorial v * ∏ i, b i := by
    by_cases hl : l = j
    · rw [hl,hy,map_one,mul_one]
      exact det_bound_rows v A hb (fun i k ↦ h i _)
    obtain ⟨k,hk⟩ := e.surjective ⟨l,hl⟩
    have ht : A.cramer (A *ᵥ z) k = A.det * y l := by
      rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
        Pi.smul_apply,smul_eq_mul, show z k = y l by simp [z,hk]]
    rw [← map_mul,← ht,cramer_apply]
    apply det_bound_rows v _ hb
    intro i r
    rw [updateCol_apply]
    split
    · rw [ha, map_neg_eq_map]
      exact h i _
    · exact h i _
  rcases eq_or_ne A.det 0 with ht|ht
  · change av v A.det * mag (av v) y ≤ _
    simpa only [ht,map_zero,zero_mul] using h₁ j
  · exact (le_div_iff₀' ((av v).pos_iff.mpr ht)).mp
      (mag_le _ (fun l ↦ (le_div_iff₀' ((av v).pos_iff.mpr ht)).mpr (h₁ l)))

theorem kernel_height [DecidableEq I] [Nonempty J] [NumberField K]
    (hc : Fintype.card J = Fintype.card I + 1) {M : Matrix I J K} (hM : Surjective M.mulVec)
    {x : J → K} (hx : x ≠ 0) (hx' : M *ᵥ x = 0)
    {b : I → Place K → ℝ} {B : I → ℝ} (hb : ∀ i v, 0 < b i v)
    (ha : ∀ i, Accounts (fun v ↦ log (b i v)) (B i)) (h : ∀ v i j, av v (M i j) ≤ b i v) :
    tupleHeight x ≤ log (Fintype.card I).factorial + ∑ i, B i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  obtain ⟨e⟩ := cut_equiv hc j
  have hn := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (cut_unit M hM hx' hj e))
  have hy : (x j)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hj) hx
  have he : tupleHeight x = 0 + tupleHeight ((x j)⁻¹ • x) := by
    rw [zero_add,tupleHeight,tupleHeight,Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hj)]
  rw [he]
  refine ((Accounts.scalar hn).add (Accounts.vector hy)).le
    ((Accounts.archOnly K _).add (Accounts.sumOf _ ha)) ?_
  intro v
  have ht := Real.log_le_log (mul_pos ((av v).pos_iff.mpr hn) (mag_pos _ hy))
    (kernel_bound v (b := fun i ↦ b i v) (fun i ↦ (hb i v).le) M (h v) hx' hj e)
  rwa [log_mul ((av v).pos_iff.mpr hn).ne' (mag_pos _ hy).ne',
    log_mul (archFactor_pos _ (Nat.factorial_pos _)).ne' (prod_pos (fun i _ ↦ hb i v)).ne',
    log_archFactor,Real.log_prod (fun i _ ↦ (hb i v).ne')] at ht

end UniformSmallPoints
