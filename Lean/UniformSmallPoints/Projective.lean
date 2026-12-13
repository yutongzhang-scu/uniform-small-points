import UniformSmallPoints.Lifts
import UniformSmallPoints.RatFunc
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Interoperability with Mathlib's projective space

All maps are evaluated on homogeneous representatives. We verify the
agreement of both height normalizations and of the conjugacy minimum.
-/
noncomputable section
namespace UniformSmallPoints
open Function Projectivization Filter Topology
abbrev POne (K : Type) [Field K] := Projectivization K (Vec K)
variable {K : Type} [Field K] {d : ℕ}

def affineChart (x : POne K) : PLine K := pt x.rep

theorem affine_mk (z : Vec K) (hz : z ≠ 0) :
    affineChart (mk K z hz) = pt z := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep K z hz
  rw [affineChart,← ha]
  exact pt_smul z a.ne_zero

def projectiveEquiv (K : Type) [Field K] : POne K ≃ PLine K where
  toFun := affineChart
  invFun x := mk K (liftPoint x) (lift_ne_zero x)
  left_inv x := by
    obtain ⟨r,_,he⟩ := pt_spec x.rep_nonzero
    exact Eq.trans (((mk_eq_mk_iff' K _ _ x.rep_nonzero (lift_ne_zero (affineChart x))).mpr
      ⟨r,he.symm⟩).symm) (mk_rep x)
  right_inv x := by rw [affine_mk,pt_lift]

def onProjective (F : RatMap K d) (x : POne K) : POne K :=
  mk K (evaluate F.coeff x.rep) (F.evaluate_ne x.rep_nonzero)

theorem projective_semiconj (F : RatMap K d) :
    Semiconj (projectiveEquiv K) (onProjective F) F := by
  intro x
  change affineChart (mk K _ _) = F (pt x.rep)
  rw [affine_mk,F.apply_pt x.rep_nonzero]

theorem projective_eval (F : RatMap K d) (z : Vec K) (hz : z ≠ 0) :
    onProjective F (mk K z hz) =
      mk K (evaluate F.coeff z) (F.evaluate_ne hz) := by
  apply (projectiveEquiv K).injective
  rw [projective_semiconj F (mk K z hz)]
  change F (affineChart _) = affineChart _
  rw [affine_mk,affine_mk,F.apply_pt hz]

def coordAction (L : Change K) : POne K → POne K :=
  Projectivization.map L.toLinearMap L.injective

theorem coordAction_chart (L : Change K) (x : POne K) :
    projectiveEquiv K (coordAction L x) = act L (projectiveEquiv K x) := by
  induction x using Projectivization.ind with
  | h z hz =>
    change affineChart (coordAction L _) = act L (affineChart _)
    rw [coordAction,Projectivization.map_mk,affine_mk,affine_mk,act_pt L hz]
    rfl

theorem conjugate_iff_projective (F G : RatMap K d) :
    Conjugate F G ↔ ∃ L : Change K, Semiconj (coordAction L) (onProjective F) (onProjective G) := by
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L,fun x ↦ (projectiveEquiv K).injective ?_⟩
    rw [coordAction_chart,projective_semiconj F x,projective_semiconj G _,coordAction_chart,hL]
  · rintro ⟨L,hL⟩
    refine ⟨L,fun x ↦ ?_⟩
    obtain ⟨y,rfl⟩ := (projectiveEquiv K).surjective x
    rw [← projective_semiconj F y,← coordAction_chart,← coordAction_chart,hL,projective_semiconj G _]

variable [NumberField K]

def projectiveHeight (x : POne K) : ℝ := Height.logHeight x.rep / Module.finrank ℚ K

theorem projective_height_eq (x : POne K) :
    projectiveHeight x = pointHeight (projectiveEquiv K x) := tuple_pt x.rep_nonzero

def projectiveHat (F : RatMap K d) (x : POne K) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ projectiveHeight ((onProjective F)^[n] x) / (d:ℝ)^n)

theorem projective_limit (F : RatMap K d) (hd : 2 ≤ d) (x : POne K) :
    Tendsto (fun n : ℕ ↦ projectiveHeight ((onProjective F)^[n] x) / (d:ℝ)^n)
      atTop (𝓝 (F.hat (projectiveEquiv K x))) := by
  refine (F.heightError.tendsto hd (projectiveEquiv K x)).congr ?_
  intro n
  rw [normalizedIterate,projective_height_eq,(projective_semiconj F).iterate_right n x]

theorem projective_hat_eq (F : RatMap K d) (hd : 2 ≤ d) (x : POne K) :
    projectiveHat F x = F.hat (projectiveEquiv K x) :=
  (projective_limit F hd x).limUnder_eq

/-- A coefficient formula indexed solely by invertible linear changes. -/
def conjugated (F : RatMap K d) (L : Change K) : RatMap K d :=
  Classical.choose (conjugate_by F L)

theorem conjugated_apply (F : RatMap K d) (L : Change K) (x : PLine K) :
    conjugated F L x = act L (F (act L.symm x)) := by
  have h := Classical.choose_spec (conjugate_by F L) (act L.symm x)
  rw [inv_act] at h
  exact h.symm

theorem least_height (F : RatMap K d) :
    IsLeast (Set.range fun L : Change K ↦ (conjugated F L).height) (F.minimalScale - 1) := by
  obtain ⟨G,hG,hmin⟩ := F.exists_minimal
  rw [F.minimalScale_eq hG hmin, RatMap.scale,add_sub_cancel_left]
  constructor
  · obtain ⟨L,hL⟩ := hG
    refine ⟨L,RatMap.height_eq_of_apply_eq fun x ↦ ?_⟩
    rw [conjugated_apply,hL,inv_act]
  · rintro _ ⟨L,rfl⟩
    exact hmin _ (hG.symm.trans ⟨L,Classical.choose_spec (conjugate_by F L)⟩)

def projectiveScale (F : RatMap K d) : ℝ :=
  1 + ⨅ L : Change K, (conjugated F L).height

theorem projective_scale_eq (F : RatMap K d) : projectiveScale F = F.minimalScale := by
  unfold projectiveScale
  rw [iInf,(least_height F).csInf_eq]
  ring

/-- Transport finiteness, the two counts, and the strict inequality
simultaneously. Both projective quantities are defined independently. -/
theorem projective_conclusions {D M : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ)
    (h : UniformBound d D δ M) (hK : Module.finrank ℚ K ≤ D) (F : RatMap K d) :
    {x | projectiveHat F x ≤ δ * projectiveScale F}.Finite ∧
    {x | projectiveHat F x ≤ δ * projectiveScale F}.ncard ≤ M ∧
    {x | Preperiodic (onProjective F) x}.Finite ∧
    {x | Preperiodic (onProjective F) x}.ncard ≤ M ∧
    ∀ x, Wandering (onProjective F) x →
      δ / (d:ℝ)^M * projectiveScale F < projectiveHat F x := by
  rw [projective_scale_eq]
  have hp := semiconj_preperiodic (projective_semiconj F) (projectiveEquiv K).injective
  obtain ⟨hpre,hw⟩ := h.consequences hd hδ K hK F
  have h₁ : AtMost (fun x ↦ projectiveHat F x ≤ δ * F.minimalScale) M :=
    AtMost.pullback (h K hK F) (projectiveEquiv K).injective
      (fun x hx ↦ by rwa [projective_hat_eq F hd] at hx)
  have h₂ : AtMost (Preperiodic (onProjective F)) M :=
    AtMost.pullback hpre (projectiveEquiv K).injective fun x ↦ (hp x).mpr
  refine ⟨(atMost_iff.mp h₁).1,(atMost_iff.mp h₁).2,
    (atMost_iff.mp h₂).1,(atMost_iff.mp h₂).2,fun x hx ↦ ?_⟩
  rw [projective_hat_eq F hd]
  exact hw _ (fun he ↦ hx ((hp x).mp he))

end UniformSmallPoints

