import UniformSmallPoints.Orbits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # The canonical height

Convergence, comparison with ordinary height, functoriality, and invariance under
a change of coordinates of bounded height distortion. No prior existence of
the canonical height is assumed.
-/

noncomputable section
namespace UniformSmallPoints

open Filter Topology Function

variable {X Y : Type*} {f : X → X} {g : Y → Y} {h : X → ℝ} {h' : Y → ℝ}
  {d : ℕ} {C : ℝ}

def normalizedIterate (d : ℕ) (f : X → X) (h : X → ℝ) (x : X) (n : ℕ) : ℝ :=
  h (f^[n] x) / (d : ℝ) ^ n

/-- Equation (1.1). All uses of the limit below come with a convergence proof. -/
def canonical (d : ℕ) (f : X → X) (h : X → ℝ) (x : X) : ℝ :=
  limUnder atTop (normalizedIterate d f h x)

/-- One-step height estimate, before telescoping. -/
def HeightError (d : ℕ) (f : X → X) (h : X → ℝ) (C : ℝ) : Prop :=
  ∀ x, |h (f x) - d * h x| ≤ C

private lemma degree_gt (hd : 2 ≤ d) : 1 < (d : ℝ) := by
  exact_mod_cast (show 1 < d by omega)

private lemma HeightError.step (e : HeightError d f h C) (hd : 2 ≤ d) (x : X) (n : ℕ) :
    dist (normalizedIterate d f h x n) (normalizedIterate d f h x (n+1)) ≤
      C / (d : ℝ) * ((d : ℝ)⁻¹)^n := by
  have hd' := (zero_lt_one.trans (degree_gt hd))
  rw [dist_comm, Real.dist_eq, normalizedIterate, normalizedIterate, iterate_succ_apply']
  have he : h (f (f^[n] x)) / (d : ℝ)^(n+1) - h (f^[n] x) / (d : ℝ)^n =
      (h (f (f^[n] x)) - d * h (f^[n] x)) / (d : ℝ)^(n+1) := by
    rw [pow_succ]; field_simp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < (d : ℝ)^(n+1))]
  refine (div_le_div_of_nonneg_right (e _) (by positivity : 0 ≤ (d : ℝ)^(n+1))).trans_eq ?_
  rw [pow_succ, inv_pow]
  field_simp

theorem HeightError.tendsto (e : HeightError d f h C) (hd : 2 ≤ d) (x : X) :
    Tendsto (normalizedIterate d f h x) atTop (𝓝 (canonical d f h x)) := by
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (inv_lt_one_of_one_lt₀ (degree_gt hd)) (e.step hd x)))

theorem HeightError.comparison (e : HeightError d f h C) (hd : 2 ≤ d) (x : X) :
    |h x - canonical d f h x| ≤ C / ((d : ℝ) - 1) := by
  have h1 := degree_gt hd
  have h0 := zero_lt_one.trans h1
  have hb := dist_le_of_le_geometric_of_tendsto₀ _ _ (inv_lt_one_of_one_lt₀ h1)
    (e.step hd x) (e.tendsto hd x)
  have hh : C / (d : ℝ) / (1 - (d : ℝ)⁻¹) = C / ((d : ℝ) - 1) := by
    have hm := sub_pos.mpr h1
    have hmi := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
    field_simp
  rw [hh, Real.dist_eq] at hb
  simpa [normalizedIterate] using hb

theorem HeightError.scales (e : HeightError d f h C) (hd : 2 ≤ d) :
    Scales d f (canonical d f h) := by
  intro x
  have h0 := zero_lt_one.trans (degree_gt hd)
  have ht := ((tendsto_add_atTop_iff_nat 1).mpr (e.tendsto hd x)).const_mul (d : ℝ)
  refine tendsto_nhds_unique_of_eventuallyEq (e.tendsto hd (f x)) ht (Eventually.of_forall ?_)
  intro n
  dsimp only [normalizedIterate]
  rw [iterate_succ_apply, pow_succ]
  field_simp

theorem HeightError.nonneg (e : HeightError d f h C) (hd : 2 ≤ d)
    (hh : ∀ x, 0 ≤ h x) (x : X) : 0 ≤ canonical d f h x :=
  ge_of_tendsto (e.tendsto hd x) (Eventually.of_forall fun _ ↦
    div_nonneg (hh _) (by positivity))

/-- Transport along a semiconjugacy. Only convergence for the source is needed. -/
theorem HeightError.transport (e : HeightError d f h C) (hd : 2 ≤ d)
    (φ : X → Y) (hg : Semiconj φ f g) {B : ℝ} (hB : ∀ x, |h' (φ x) - h x| ≤ B) (x : X) :
    canonical d g h' (φ x) = canonical d f h x := by
  have h0 := zero_lt_one.trans (degree_gt hd)
  have ht : Tendsto (fun n : ℕ ↦ B * ((d : ℝ)⁻¹)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr h0.le)
      (inv_lt_one_of_one_lt₀ (degree_gt hd))).const_mul B
  have hz : Tendsto (fun n ↦ normalizedIterate d g h' (φ x) n -
      normalizedIterate d f h x n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ dist_nonneg) ?_
    intro n
    simp only [Real.dist_eq, sub_zero, normalizedIterate, ← (hg.iterate_right n) x, ← sub_div,
      abs_div, abs_of_pos (pow_pos h0 n), inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hB _) (by positivity)
  apply Tendsto.limUnder_eq
  simpa using hz.add (e.tendsto hd x)

end UniformSmallPoints
