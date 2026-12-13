import UniformSmallPoints.GeometricHeight
import UniformSmallPoints.Strong
import Mathlib.RingTheory.Polynomial.Basic
/-! # Corollary 6.1 on the geometric conjugacy quotient

We work with geometric points. Local projective coordinates are specified
on principal opens of coefficient space. No finite atlas or height estimate
is assumed. The finite subcover follows from the Hilbert basis theorem.
-/
noncomputable section
namespace UniformSmallPoints
open Finset Module Classical
variable {d N D M : ℕ} {δ : ℝ} {K : Type} [Field K] [NumberField K]

def moduliSetoid (d : ℕ) : Setoid (RatMap Qbar d) where
  r := Conjugate
  iseqv := ⟨Conjugate.refl,Conjugate.symm,Conjugate.trans⟩

abbrev Moduli (d : ℕ) := Quotient (moduliSetoid d)

def moduliPoint (F : RatMap Qbar d) : Moduli d := Quotient.mk _ F

theorem moduli_eq {F G : RatMap Qbar d} : moduliPoint F = moduliPoint G ↔ Conjugate F G :=
  Quotient.eq

def geometricMap (φ : K →ₐ[ℚ] Qbar) (F : RatMap K d) : RatMap Qbar d :=
  let : Algebra K Qbar := φ.toRingHom.toAlgebra
  F.extend Qbar

theorem moduli_conj (φ : K →ₐ[ℚ] Qbar) {F G : RatMap K d} (h : Conjugate F G) :
    moduliPoint (geometricMap φ F) = moduliPoint (geometricMap φ G) := by
  let : Algebra K Qbar := φ.toRingHom.toAlgebra
  exact moduli_eq.mpr (h.extend Qbar)

abbrev CoordPoly (d : ℕ) := MvPolynomial (Idx (d+1)) Qbar

/-- Homogeneous coordinates for a map out of the geometric quotient.
The image lies in projective N-space. Only regularity of the pullback
to coefficient space is needed, so we need no injectivity hypothesis. -/
structure ModuliCoordinates (d N : ℕ) where
  rep : Moduli d → Fin (N+1) → Qbar
  nz : ∀ m, rep m ≠ 0
  regular : ∀ F : RatMap Qbar d, ∃ g : CoordPoly d, MvPolynomial.eval F.coeff g ≠ 0 ∧
    ∃ P : Chart Qbar d, ∃ e : Fin (P.outputs+1) ≃ Fin (N+1),
    ∀ G : RatMap Qbar d, MvPolynomial.eval G.coeff g ≠ 0 →
      ∃ r : Qbar, r ≠ 0 ∧ P.eval G.coeff = r • (rep (moduliPoint G) ∘ e)

namespace ModuliCoordinates
variable (ι : ModuliCoordinates d N)

def height (m : Moduli d) := geometricHeight (ι.rep m)

theorem local_height (F : RatMap Qbar d) :
    ∃ g : CoordPoly d, MvPolynomial.eval F.coeff g ≠ 0 ∧
    ∃ P : Chart Qbar d, ∀ G : RatMap Qbar d, MvPolynomial.eval G.coeff g ≠ 0 →
      P.eval G.coeff ≠ 0 ∧ geometricHeight (P.eval G.coeff) = ι.height (moduliPoint G) := by
  obtain ⟨g,hg,P,e,he⟩ := ι.regular F
  refine ⟨g,hg,P,fun G h ↦ ?_⟩
  obtain ⟨r,hr,hr'⟩ := he G h
  have hn : ι.rep (moduliPoint G) ∘ e ≠ 0 := by
    intro hz
    apply ι.nz
    funext i
    simpa using congrFun hz (e.symm i)
  rw [hr',geometric_smul _ hn _ hr,geometric_reindex _ (ι.nz _) e]
  exact ⟨smul_ne_zero hr hn,rfl⟩

theorem finite_charts : ∃ S : Finset (Chart Qbar d),
    ∀ F : RatMap Qbar d, ∃ P ∈ S,
      P.eval F.coeff ≠ 0 ∧ geometricHeight (P.eval F.coeff) = ι.height (moduliPoint F) := by
  choose g hg P hp using ι.local_height
  let s := Set.range g
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := CoordPoly d) s).mp (isNoetherian_def.mp inferInstance _)
  have hm (i : t) : ∃ F, g F = i.val := ht i.property
  choose f hf using hm
  refine ⟨univ.image (fun i : t ↦ P (f i)),fun F ↦ ?_⟩
  have hex : ∃ i : t, MvPolynomial.eval F.coeff i.val ≠ 0 := by
    by_contra! hn
    have hk : Ideal.span (t : Set (CoordPoly d)) ≤ RingHom.ker (MvPolynomial.eval F.coeff) :=
      Ideal.span_le.mpr (fun x hx ↦ hn ⟨x,hx⟩)
    have hmem : g F ∈ Ideal.span (t : Set (CoordPoly d)) := by
      change g F ∈ Submodule.span (CoordPoly d) _
      rw [← he]
      exact Submodule.subset_span ⟨F,rfl⟩
    exact hg F (hk hmem)
  obtain ⟨i,hi⟩ := hex
  exact ⟨P (f i),mem_image_of_mem _ (mem_univ i),hp _ F (by rw [hf]; exact hi)⟩

theorem height_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [NumberField K]
    (φ : K →ₐ[ℚ] Qbar) (F : RatMap K d),
    ι.height (moduliPoint (geometricMap φ F)) ≤ A * F.minimalScale := by
  obtain ⟨S,hS⟩ := ι.finite_charts
  refine ⟨∑ P ∈ S, P.heightFactor,sum_nonneg (fun P _ ↦ P.heightFactor_nonneg),?_⟩
  intro K _ _ φ F
  obtain ⟨G,hg,hm⟩ := F.exists_minimal
  obtain ⟨P,hp,hn,he⟩ := hS (geometricMap φ G)
  rw [F.minimalScale_eq hg hm,moduli_conj φ hg,← he]
  exact (P.geometric_eval φ G hn).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := Chart.heightFactor) (fun p _ ↦ p.heightFactor_nonneg) hp) G.scale_pos.le)

end ModuliCoordinates
end UniformSmallPoints
