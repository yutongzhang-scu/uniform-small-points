import UniformSmallPoints.Iterates
/-! # Points of bounded relative degree (§6.2) -/
noncomputable section
namespace UniformSmallPoints
open Function Finset Module Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {d D r M : ℕ} {δ : ℝ}

namespace RatMap

def extend (F : RatMap K d) (L : Type) [Field L] [Algebra K L] : RatMap L d where
  coeff := algebraMap K L ∘ F.coeff
  positive := F.positive
  regular := by
    have he : sylvester (algebraMap K L ∘ F.coeff) = (algebraMap K L).mapMatrix (sylvester F.coeff) := by
      ext p q
      simp [sylvester,map_sum,apply_ite (algebraMap K L)]
    rw [he,← RingHom.map_det]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr F.regular

theorem extend_semiconj (F : RatMap K d) :
    Semiconj (extendPoint L) F (F.extend L) := by
  intro x
  change extendPoint L (pt (evaluate F.coeff (liftPoint x))) = pt (evaluate _ (liftPoint _))
  rw [extend_pt,extend_lift]
  apply congrArg pt
  funext i
  simp [evaluate,mon,map_sum,extend]

theorem extend_tower (F : RatMap K d) (A : IntermediateField K L) :
    (F.extend A).extend L = F.extend L := by
  have he : (algebraMap A L ∘ (algebraMap K A ∘ F.coeff)) = algebraMap K L ∘ F.coeff := by
    funext i; exact (IsScalarTower.algebraMap_apply K A L _).symm
  unfold extend
  congr

end RatMap

theorem semiconj_preperiodic {X Y : Type} {f : X → X} {g : Y → Y} {φ : X → Y}
    (h : Semiconj φ f g) (hi : Injective φ) (x : X) :
    Preperiodic g (φ x) ↔ Preperiodic f x := by
  rw [preperiodic_iff_repeat,preperiodic_iff_repeat]
  simp only [← (h.iterate_right _) x, hi.eq_iff]

theorem early_repeat {X : Type} {f : X → X} (h : AtMost (Preperiodic f) M)
    {x : X} (hx : Preperiodic f x) :
    ∃ j ∈ range (M+1), ∃ i ∈ range j, f^[i] x = f^[j] x := by
  by_contra! hn
  let u (i : ℕ) := f^[i] x
  have hi : Set.InjOn u (range (M+1)) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (hn j hj i (mem_range.mpr h) he).elim
    · exact h
    · exact (hn i hi j (mem_range.mpr h) he.symm).elim
  have hh := h ((range (M+1)).image u) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    apply Set.Finite.subset hx
    rintro _ ⟨j,rfl⟩
    exact ⟨j+i,iterate_add_apply f j i x⟩)
  rw [card_image_of_injOn hi,card_range] at hh
  omega

/-- The field of definition of infinity is the ground field. -/
def pointField (K : Type) [Field K] [Algebra K L] (x : PLine L) :=
  IntermediateField.adjoin K {x₀ x}

theorem point_defined (K : Type) [Field K] [Algebra K L] (x : PLine L) :
    ∃ y : PLine (pointField K x), extendPoint L y = x := by
  cases x with
  | none => exact ⟨none,rfl⟩
  | some a => exact ⟨some ⟨a,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩,rfl⟩

variable [NumberField K]

theorem bounded_degree (hr₀ : 1 ≤ r) (hd : 2 ≤ d) (hδ : 0 < δ) (h : UniformBound d (D*r) δ M)
    (hK : finrank ℚ K ≤ D) (F : RatMap K d) [Algebra.IsAlgebraic K L] :
    AtMost (fun x : PLine L ↦ Preperiodic (F.extend L) x ∧ finrank K (pointField K x) ≤ r)
      (orbitBound d M) := by
  have hw : ∃ w : PLine K, Wandering F w := by
    by_contra! he
    have hb := (atMost_iff.mp (mortonSilverman hd (F.scales hd) F.minimalScale_pos.le hδ
      (h K (hK.trans (Nat.le_mul_of_pos_right D hr₀)) F))).1
    exact Set.infinite_univ (hb.subset (fun x _ ↦ not_not.mp (he x)))
  obtain ⟨w,hw⟩ := hw
  have hw' : Wandering (F.extend L) (extendPoint L w) :=
    fun hp ↦ hw ((semiconj_preperiodic F.extend_semiconj extend_inj w).mp hp)
  apply (count_repeats (F.extend L) _ hw' M).mono
  rintro x ⟨hx,hr⟩
  let A := pointField K x
  let : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (x₀ x)).isIntegral
  let : NumberField A := NumberField.of_module_finite K A
  have hA : finrank ℚ A ≤ D*r := by
    rw [← finrank_mul_finrank ℚ K A]
    exact Nat.mul_le_mul hK hr
  obtain ⟨y,rfl'⟩ := point_defined K x
  have hc : Semiconj (extendPoint L) (F.extend A) (F.extend L) := by
    rw [← F.extend_tower A]; exact RatMap.extend_semiconj _
  have hy : Preperiodic (F.extend A) y := (semiconj_preperiodic hc extend_inj y).mp (rfl'.symm ▸ hx)
  obtain ⟨j,hj,i,hi,he⟩ := early_repeat ((h.consequences hd hδ A hA (F.extend A)).1) hy
  refine ⟨j,hj,i,hi,?_⟩
  exact (congrArg ((F.extend L).apply^[i]) rfl'.symm).trans
    (((hc.iterate_right i) y).symm.trans ((congrArg (extendPoint L) he).trans
    (((hc.iterate_right j) y).trans (congrArg ((F.extend L).apply^[j]) rfl'))))

end UniformSmallPoints
