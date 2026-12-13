import UniformSmallPoints.Main
/-! # Counting roots of iterate equations, including the point at infinity -/
noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Classical
variable {K L : Type} [Field K] [Field L] {d n M : ℕ}

theorem binary_zeros {f : Vec L → L} (hf : Binary n f) (hn : ∃ z, f z ≠ 0) :
    AtMost (fun x ↦ f (liftPoint x) = 0) n := by
  intro S hs
  by_contra! h
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show n+1 ≤ S.card from h)
  obtain ⟨x,hx,rfl⟩ := enumerate ht
  obtain ⟨a,ha⟩ := Binary.repr hf
  have hz : vander x *ᵥ a = 0 := by
    funext i
    have he := hs (x i) (hT (mem_image_of_mem _ (mem_univ i)))
    change f (liftPoint (x i)) = 0 at he
    rw [ha] at he
    simpa only [mulVec,dotProduct,vander_apply,Pi.zero_apply,mul_comm] using he
  have hzero := mulVec_injective_of_isUnit (vander_unit hx) (hz.trans (mulVec_zero _).symm)
  obtain ⟨z,hz⟩ := hn
  exact hz (by rw [ha,hzero]; simp)

namespace RatMap
variable (F : RatMap K d)

def iterVec (n : ℕ) := (evaluate F.coeff)^[n]

theorem iter_ne (n : ℕ) {z : Vec K} (hz : z ≠ 0) : F.iterVec n z ≠ 0 := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [iterVec,iterate_succ_apply']; exact F.evaluate_ne ih

theorem iter_pt (n : ℕ) (x : PLine K) :
    pt (F.iterVec n (liftPoint x)) = F.apply^[n] x := by
  induction n with
  | zero => exact pt_lift _
  | succ n ih =>
    rw [iterate_succ_apply',← ih,F.apply_pt (F.iter_ne _ (lift_ne_zero _))]
    exact congrArg pt (iterate_succ_apply' _ _ _)

theorem iter_binary (n : ℕ) (i : Fin 2) : Binary (d^n) (fun z ↦ F.iterVec n z i) := by
  induction n generalizing i with
  | zero => exact Form.coord i trivial
  | succ n ih =>
    rw [pow_succ]
    simp only [iterVec,iterate_succ_apply']
    exact Binary.comp (Form.component F.coeff i (fun _ ↦ trivial)) ih

def equation (i j : ℕ) (z : Vec K) :=
  F.iterVec i z 0 * F.iterVec j z 1 - F.iterVec i z 1 * F.iterVec j z 0

theorem equation_binary (i j : ℕ) : Binary (d^i+d^j) (F.equation i j) := by
  have h₁ := (F.iter_binary i 0).mul (F.iter_binary j 1)
  have h₂ := ((F.iter_binary i 1).mul (F.iter_binary j 0)).scale (-1)
  unfold equation
  simpa only [neg_one_mul,sub_eq_add_neg] using h₁.add h₂

theorem equation_zero (i j : ℕ) (x : PLine K) :
    F.equation i j (liftPoint x) = 0 ↔ F.apply^[i] x = F.apply^[j] x := by
  obtain ⟨r,hr,he⟩ := pt_spec (F.iter_ne i (lift_ne_zero x))
  obtain ⟨s,hs,he'⟩ := pt_spec (F.iter_ne j (lift_ne_zero x))
  rw [F.iter_pt] at he he'
  have h : F.equation i j (liftPoint x) = r*s*bracket (F.apply^[i] x) (F.apply^[j] x) := by
    rw [equation,he,he']
    simp only [Pi.smul_apply,smul_eq_mul,bracket,liftPoint,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  rw [h,mul_eq_zero,or_iff_right (mul_ne_zero hr hs),bracket_eq_zero_iff]

theorem coincidence (w : PLine K) (hw : Wandering F w) {i j : ℕ} (hij : i < j) :
    AtMost (fun x ↦ F.apply^[i] x = F.apply^[j] x) (d^i+d^j) := by
  apply AtMost.mono (binary_zeros (F.equation_binary i j) ⟨liftPoint w,?_⟩)
  · exact fun x hx ↦ (F.equation_zero i j x).mpr hx
  · exact fun h ↦ hw (preperiodic_of_repeat hij ((F.equation_zero i j w).mp h))

end RatMap

def orbitBound (d M : ℕ) := ∑ j ∈ range (M+1), ∑ i ∈ range j, (d^i+d^j)

theorem AtMost.union {X : Type} {s : Finset ℕ} {P : ℕ → X → Prop} {m : ℕ → ℕ}
    (h : ∀ i ∈ s, AtMost (P i) (m i)) :
    AtMost (fun x ↦ ∃ i ∈ s, P i x) (∑ i ∈ s, m i) := by
  intro T hT
  have hs : T ⊆ s.biUnion (fun i ↦ T.filter (P i)) := by
    intro x hx
    obtain ⟨i,hi,hp⟩ := hT _ hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hp⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum
    fun i hi ↦ h i hi _ fun x hx ↦ (mem_filter.mp hx).2))

theorem count_repeats (F : RatMap K d) (w : PLine K) (hw : Wandering F w) (M : ℕ) :
    AtMost (fun x ↦ ∃ j ∈ range (M+1), ∃ i ∈ range j, F.apply^[i] x = F.apply^[j] x)
      (orbitBound d M) :=
  AtMost.union fun _j _ ↦ AtMost.union fun _i hi ↦ F.coincidence w hw (mem_range.mp hi)

end UniformSmallPoints
