import UniformSmallPoints.Resultant
/-! # Uniform estimates for homogeneous charts with algebraic coefficients

A polynomial is written as a sum of ordered monomials of a fixed degree.
A zero coefficient may be used for padding. All coefficients of a chart
are taken in one number field E. Evaluation takes place in any common
extension L of the coefficient and argument fields.
-/
noncomputable section
namespace UniformSmallPoints
open Finset Function Module Real
variable {K L E : Type} [Field K] [Field L] [Field E] [NumberField K]
  [NumberField L] [NumberField E] {d : ℕ}

structure Chart (E : Type) [Field E] (d : ℕ) where
  degree : ℕ
  outputs : ℕ
  terms : ℕ
  coeff : Fin (outputs+1) × Fin (terms+1) → E
  nz : coeff ≠ 0
  index : Fin (outputs+1) → Fin (terms+1) → Fin degree → Idx (d+1)

namespace Chart
variable (P : Chart E d)

def eval [Algebra E L] (x : Coeff L d) (i : Fin (P.outputs+1)) : L :=
  ∑ j, algebraMap E L (P.coeff (i,j)) * ∏ t, x (P.index i j t)

def size := log (P.terms+1 : ℕ) + tupleHeight P.coeff + P.degree

theorem size_nonneg : 0 ≤ P.size := by
  have h₁ : 0 ≤ log (P.terms+1 : ℕ) := log_nonneg (Nat.one_le_cast.mpr (by omega))
  have h₂ : 0 ≤ tupleHeight P.coeff :=
    div_nonneg (Height.logHeight_nonneg _) (degree_pos E).le
  unfold size
  positivity

variable [Algebra E L]

omit [NumberField E] in
theorem local_eval (v : Place L) (x : Coeff L d) :
    mag (av v) (P.eval x) ≤ archFactor (P.terms+1) v *
      (mag (av v) (algebraMap E L ∘ P.coeff) * mag (av v) x ^ P.degree) := by
  apply mag_le
  intro i
  conv_rhs => lhs; rw [← Fintype.card_fin (P.terms+1)]
  apply local_sum v (mul_nonneg (mag_nonneg _ _) (pow_nonneg (mag_nonneg _ _) _))
  intro j
  rw [map_mul,map_prod]
  apply mul_le_mul (le_mag (av v) (algebraMap E L ∘ P.coeff) (i,j)) _
    (prod_nonneg fun _ _ ↦ (av v).nonneg _) (mag_nonneg _ _)
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ (av v).nonneg _)
    (fun t _ ↦ le_mag (av v) x (P.index i j t))).trans_eq (by simp)

theorem eval_bound [Algebra K L] (F : RatMap K d)
    (hn : P.eval (algebraMap K L ∘ F.coeff) ≠ 0) :
    tupleHeight (P.eval (algebraMap K L ∘ F.coeff)) ≤ P.size * F.scale := by
  let x := algebraMap K L ∘ F.coeff
  let a := algebraMap E L ∘ P.coeff
  have hx : x ≠ 0 := by simpa [x,funext_iff] using F.coeff_ne
  have ha : a ≠ 0 := by simpa [a,funext_iff] using P.nz
  have h := (Accounts.archOnly L (log (P.terms+1 : ℕ))).add
    ((Accounts.vector ha).add ((Accounts.vector hx).mul P.degree))
  apply ((Accounts.vector hn).le h ?_).trans
  · dsimp only [a,x]
    rw [tuple_extension L P.nz,tuple_extension L F.coeff_ne]
    have h₁ : 0 ≤ log (P.terms+1 : ℕ) := log_nonneg (Nat.one_le_cast.mpr (by omega))
    have h₂ : 0 ≤ tupleHeight P.coeff :=
      div_nonneg (Height.logHeight_nonneg _) (degree_pos E).le
    unfold size RatMap.scale
    change _ + (_ + _ * F.height) ≤ _
    nlinarith [mul_nonneg h₁ F.height_nonneg,mul_nonneg h₂ F.height_nonneg,
      Nat.cast_nonneg (α := ℝ) P.degree]
  intro v
  have hb := log_le_log (mag_pos (av v) hn) (P.local_eval v x)
  rw [log_mul (archFactor_pos v (Nat.succ_pos _)).ne'
    (mul_pos (mag_pos _ ha) (pow_pos (mag_pos _ hx) _)).ne',
    log_mul (mag_pos _ ha).ne' (pow_pos (mag_pos _ hx) _).ne',log_pow,log_archFactor] at hb
  exact hb

end Chart

/-- Data supplied by a finite homogeneous presentation of an invariant height.
The predicate contains no height *inequality*. -/
def HasCharts (P : Finset (Chart E d)) (F : RatMap K d) (h : ℝ) : Prop :=
  ∀ G : RatMap K d, Conjugate F G → ∃ p ∈ P,
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L) (_ : Algebra K L),
      p.eval (algebraMap K L ∘ G.coeff) ≠ 0 ∧
      h = tupleHeight (p.eval (algebraMap K L ∘ G.coeff))

theorem moduli_height {P : Finset (Chart E d)} {F : RatMap K d} {h : ℝ}
    (hp : HasCharts P F h) : h ≤ (∑ p ∈ P, p.size) * F.minimalScale := by
  obtain ⟨G,hg,hm⟩ := F.exists_minimal
  obtain ⟨p,hmem,L,_,_,_,_,hn,rfl⟩ := hp G hg
  rw [F.minimalScale_eq hg hm]
  exact (p.eval_bound G hn).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := Chart.size) (fun q _ ↦ q.size_nonneg) hmem) G.scale_pos.le)

end UniformSmallPoints
