import UniformSmallPoints.Conjugation

/-! # The minimum over the rational conjugacy class -/

noncomputable section
namespace UniformSmallPoints
open Height NumberField
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {I : Type} [Finite I]

theorem height_ratio (a : I → K) (i j : I) : absoluteHeight (a i / a j) ≤ tupleHeight a := by
  rw [absoluteHeight, tupleHeight, logHeight₁_div_eq_logHeight]
  have he : ![a i, a j] = a ∘ ![i,j] := by funext k; fin_cases k <;> rfl
  rw [he]
  exact div_le_div_of_nonneg_right (logHeight_comp_le _ _) (degree_pos K).le

theorem finite_height_values (I K : Type) [Field K] [NumberField K] [Finite I] (B : ℝ) :
    {h | ∃ a : I → K, a ≠ 0 ∧ tupleHeight a = h ∧ h ≤ B}.Finite := by
  let s := {x : K | logHeight₁ x ≤ B * Module.finrank ℚ K}
  have hs : s.Finite := finite_setOfPred_logHeight₁_le K _
  have ht : {a : I → K | ∀ i, a i ∈ s}.Finite :=
    Set.Finite.pi' (t := fun _ : I ↦ s) (fun _ ↦ hs)
  apply (ht.image tupleHeight).subset
  rintro _ ⟨a,ha,rfl,hB⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change a j ≠ 0 at hj
  refine ⟨(a j)⁻¹ • a, fun i ↦ ?_, ?_⟩
  · change logHeight₁ ((a j)⁻¹ * a i) ≤ _
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (degree_pos K)).mp ((height_ratio a i j).trans hB)
  · rw [tupleHeight, logHeight_smul_eq_logHeight _ (inv_ne_zero hj)]
    rfl

namespace RatMap
variable (F : RatMap K d)

def Minimal : Prop := ∀ G : RatMap K d, Conjugate F G → F.height ≤ G.height

theorem exists_minimal : ∃ G : RatMap K d, Conjugate F G ∧ G.Minimal := by
  let s := {h | ∃ G : RatMap K d, Conjugate F G ∧ G.height = h ∧ h ≤ F.height}
  have hs : s.Finite := by
    apply (finite_height_values (Idx (d+1)) K F.height).subset
    rintro _ ⟨G,_,rfl,hG⟩
    exact ⟨G.coeff,G.coeff_ne,rfl,hG⟩
  have hne : s.Nonempty := ⟨_,F,Conjugate.refl F,rfl,le_rfl⟩
  obtain ⟨_,⟨G,hG,rfl,hle⟩,hmin⟩ := Set.exists_min_image s id hs hne
  refine ⟨G,hG, fun H hH ↦ ?_⟩
  rcases le_total H.height F.height with h | h
  · exact hmin H.height ⟨H,hG.trans hH,rfl,h⟩
  · exact hle.trans h

/-- The scale ℋ_K(f) from (1.1), including the additive 1. -/
def minimalScale : ℝ := (Classical.choose F.exists_minimal).scale

theorem minimalScale_le {G : RatMap K d} (h : Conjugate F G) : F.minimalScale ≤ G.scale := by
  obtain ⟨hc,hm⟩ := Classical.choose_spec F.exists_minimal
  exact add_le_add_right (hm G (hc.symm.trans h)) _

theorem minimalScale_eq {G : RatMap K d} (h : Conjugate F G) (hm : G.Minimal) :
    F.minimalScale = G.scale := by
  obtain ⟨hc,_⟩ := Classical.choose_spec F.exists_minimal
  exact le_antisymm (F.minimalScale_le h) (add_le_add_right (hm _ (h.symm.trans hc)) _)

theorem minimalScale_pos : 0 < F.minimalScale := (Classical.choose F.exists_minimal).scale_pos

end RatMap
end UniformSmallPoints
