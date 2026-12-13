import UniformSmallPoints.RationalException
import UniformSmallPoints.Variants
/-! # Section 6.3 with algebraic coefficients and an unbounded sequence of lengths -/
noncomputable section
namespace UniformSmallPoints
open Filter MvPolynomial
variable {E K : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
  [CharZero E] [Algebra.IsAlgebraic ℚ E] {d : ℕ}

/-- We eliminate the last coordinate of the projective sum-zero hyperplane.
The length is k+2. The exceptional hypersurface may be defined over any
algebraic extension E containing K. -/
def SublinearABC (K E : Type) [Field K] [NumberField K] [Field E] [Algebra K E] : Prop :=
  ∃ (k : ℕ → ℕ) (c C : ℕ → ℝ), Tendsto k atTop atTop ∧
    Tendsto (fun i ↦ c i / ((k i : ℝ)+2)) atTop (nhds 0) ∧
    ∀ i, 0 < c i ∧ ∃ P : MvPolynomial (Fin (k i+1)) E,
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      ∀ a : Fin (k i+1+1) → K, ∑ j, a j = 0 → (∀ j, a j ≠ 0) →
        eval (algebraMap K E ∘ (a ∘ Fin.castSucc)) P ≠ 0 →
        tupleHeight a ≤ c i * radical a + C i

theorem SublinearABC.weak (h : SublinearABC K E) : WeakABC K := by
  obtain ⟨k,c,C,hk,ht,h⟩ := h
  intro ε hε
  obtain ⟨i,hi,hc⟩ := ((hk.eventually (eventually_ge_atTop 2)).and
    (ht.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  obtain ⟨hpos,P,hp,hh,ha⟩ := h i
  obtain ⟨R,hr,hr',S,he⟩ := rational_exception hp hh
  refine ⟨k i,c i,C i,R,by omega,hpos,?_,hr,hr',?_⟩
  · have hi' : 2 ≤ (k i : ℝ) := by exact_mod_cast hi
    have h1 := (div_lt_iff₀ (by positivity : 0 < (k i : ℝ)+2)).mp hc
    rw [div_le_iff₀ (by linarith : 0 < (k i : ℝ))]
    nlinarith
  intro a hsum hn hz
  apply ha a hsum hn
  intro hf
  apply hz
  apply (algebraMap K E).injective
  rw [map_zero,aeval_def,eval₂_comp_left,← IsScalarTower.algebraMap_eq,← eval_map,he,
    map_mul,hf,zero_mul]

theorem fixed_field_algebraic (hd : 2 ≤ d) (h : SublinearABC K E) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧
      ∀ F : RatMap K d, SmallBound F.hat F.minimalScale δ M :=
  fixed_field hd h.weak

end UniformSmallPoints
