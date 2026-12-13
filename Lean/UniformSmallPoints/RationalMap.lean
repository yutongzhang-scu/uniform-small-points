import UniformSmallPoints.MatrixBounds

/-! # A concrete model of rational maps on the projective line

The two components are homogeneous binary forms with their coefficients
listed in increasing powers of the first variable. Regularity is tested by
the determinant of the 2d by 2d Sylvester matrix. The row order only affects
the sign. No abstract height estimates are part of the definition.
-/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix

abbrev Vec (K : Type) := Fin 2 → K
abbrev Idx (n : ℕ) := Fin 2 × Fin n
abbrev Coeff (K : Type) (d : ℕ) := Idx (d+1) → K

variable {K : Type} [Field K] {n d : ℕ}

def pt (z : Vec K) : PLine K := project (z 0) (z 1)

@[simp] theorem pt_lift (x : PLine K) : pt (liftPoint x) = x := project_lift x

theorem vec_ne_iff (z : Vec K) : z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  rw [Function.ne_iff]
  simp [Fin.exists_fin_two]

theorem pt_smul (z : Vec K) {r : K} (hr : r ≠ 0) : pt (r • z) = pt z := by
  classical
  simp [pt, project, hr, mul_div_mul_left]

theorem pt_spec {z : Vec K} (hz : z ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ z = r • liftPoint (pt z) := by
  classical
  by_cases hy : z 1 = 0
  · refine ⟨z 0, (vec_ne_iff z |>.mp hz).resolve_right (not_not.mpr hy), ?_⟩
    funext i
    fin_cases i <;> simp [liftPoint,pt,project,x₀,x₁,hy]
  · refine ⟨z 1, hy, ?_⟩
    funext i
    fin_cases i <;> simp [liftPoint,pt,project,x₀,x₁,hy,mul_div_cancel₀]

theorem tuple_pt [NumberField K] {z : Vec K} (hz : z ≠ 0) :
    tupleHeight z = pointHeight (pt z) := by
  obtain ⟨r, hr, he⟩ := pt_spec hz
  rw [pointHeight_lift, tupleHeight, ← Height.logHeight_smul_eq_logHeight (liftPoint _) hr, ← he]

def mon (i : Fin n) (z : Vec K) : K := z 0 ^ i.val * z 1 ^ (n-1-i.val)

theorem mon_smul (i : Fin n) (z : Vec K) (r : K) :
    mon i (r • z) = r^(n-1) * mon i z := by
  simp only [mon, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (show i.val ≤ n-1 by omega)]

theorem mon_le (w : AbsoluteValue K ℝ) (i : Fin n) (z : Vec K) :
    w (mon i z) ≤ mag w z ^ (n-1) := by
  rw [mon, map_mul, map_pow, map_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (w.nonneg _) (le_mag w z 0) _)
    (pow_le_pow_left₀ (w.nonneg _) (le_mag w z 1) _) (pow_nonneg (w.nonneg _) _)
    (pow_nonneg (mag_nonneg _ _) _)).trans_eq (by
      rw [← pow_add, Nat.add_sub_of_le (show i.val ≤ n-1 by omega)])

theorem max_mon (w : AbsoluteValue K ℝ) (z : Vec K) (hn : 0 < n) :
    ∃ i : Fin n, w (mon i z) = mag w z ^ (n-1) := by
  rw [mag_two]
  rcases le_total (w (z 1)) (w (z 0)) with h|h
  · refine ⟨⟨n-1,by omega⟩, ?_⟩
    simp [mon, max_eq_left h]
  · refine ⟨⟨0,hn⟩, ?_⟩
    simp [mon, max_eq_right h]

def evaluate (F : Coeff K d) (z : Vec K) : Vec K :=
  fun l ↦ ∑ i : Fin (d+1), F (l,i) * mon i z

theorem evaluate_smul (F : Coeff K d) (z : Vec K) (r : K) :
    evaluate F (r • z) = r^d • evaluate F z := by
  funext l
  simp only [evaluate, mon_smul, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

def shift (j : Fin d) (i : Fin (d+1)) : Fin (2*d) := ⟨j.val+i.val, by omega⟩

theorem shift_inj (j : Fin d) : Injective (shift j) := by
  intro i i' he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

theorem shift_mon (j : Fin d) (i : Fin (d+1)) (z : Vec K) :
    mon (shift j i) z = mon j z * mon i z := by
  simp only [mon, shift, Nat.add_sub_cancel]
  rw [show 2*d-1-(j.val+i.val) = (d-1-j.val) + (d-i.val) by omega, pow_add, pow_add]
  ring

def sylvester (F : Coeff K d) : Matrix (Idx d) (Idx d) K :=
  Matrix.of (fun p q ↦ ∑ i : Fin (d+1), if shift p.2 i = finProdFinEquiv q then F (p.1,i) else 0)

theorem sylvester_entry (F : Coeff K d) (p q : Idx d) :
    sylvester F p q = 0 ∨ ∃ i, sylvester F p q = F (p.1,i) := by
  by_cases he : ∃ i, shift p.2 i = finProdFinEquiv q
  · obtain ⟨i,hi⟩ := he
    right
    refine ⟨i, ?_⟩
    simp [sylvester, ← hi, (shift_inj p.2).eq_iff]
  · left
    push Not at he
    simp [sylvester, he]

def highPowers (d : ℕ) (z : Vec K) (q : Idx d) : K := mon (finProdFinEquiv q) z

theorem sylvester_mul (F : Coeff K d) (z : Vec K) (p : Idx d) :
    (sylvester F *ᵥ highPowers d z) p = evaluate F z p.1 * mon p.2 z := by
  simp only [mulVec, dotProduct, sylvester, of_apply, evaluate, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (finProdFinEquiv.symm (shift p.2 i))]
  · rw [highPowers, Equiv.apply_symm_apply, ite_eq_left rfl, shift_mon]
    ring
  · intro q _ hn
    rw [ite_eq_right (fun he ↦ hn ((Equiv.eq_symm_apply _).mpr he.symm)), zero_mul]
  · simp

structure RatMap (K : Type) [Field K] (d : ℕ) where
  coeff : Coeff K d
  positive : 0 < d
  regular : (sylvester coeff).det ≠ 0

namespace RatMap
variable (F : RatMap K d)

def apply (x : PLine K) : PLine K := pt (evaluate F.coeff (liftPoint x))

instance : CoeFun (RatMap K d) (fun _ ↦ PLine K → PLine K) := ⟨apply⟩

theorem unit : IsUnit (sylvester F.coeff) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr F.regular)

theorem evaluate_ne {z : Vec K} (hz : z ≠ 0) : evaluate F.coeff z ≠ 0 := by
  intro he
  have hs : sylvester F.coeff *ᵥ highPowers d z = 0 := by
    funext p
    rw [sylvester_mul, he, Pi.zero_apply, zero_mul, Pi.zero_apply]
  have hu : highPowers d z = 0 := mulVec_injective_of_isUnit F.unit (hs.trans (mulVec_zero _).symm)
  have hd := F.positive
  rcases (vec_ne_iff z).mp hz with hx|hy
  · have h := congrFun hu (finProdFinEquiv.symm ⟨2*d-1,by omega⟩)
    rw [highPowers, Equiv.apply_symm_apply] at h
    simp [mon,hx] at h
  · have h := congrFun hu (finProdFinEquiv.symm ⟨0,by omega⟩)
    rw [highPowers, Equiv.apply_symm_apply] at h
    simp [mon,hy] at h

theorem coeff_ne : F.coeff ≠ 0 := by
  intro he
  apply F.evaluate_ne (lift_ne_zero none)
  simp [he, evaluate, funext_iff]

theorem apply_pt {z : Vec K} (hz : z ≠ 0) : F (pt z) = pt (evaluate F.coeff z) := by
  obtain ⟨r,hr,he⟩ := pt_spec hz
  rw [apply, show evaluate F.coeff z = r^d • evaluate F.coeff (liftPoint (pt z)) from
    (congrArg (evaluate F.coeff) he).trans (evaluate_smul _ _ _), pt_smul _ (pow_ne_zero _ hr)]

variable [NumberField K]

def height : ℝ := tupleHeight F.coeff
def scale : ℝ := 1 + F.height

theorem height_nonneg : 0 ≤ F.height :=
  div_nonneg (Height.logHeight_nonneg _) (degree_pos K).le

theorem one_le_scale : 1 ≤ F.scale := le_add_of_nonneg_right F.height_nonneg

theorem scale_pos : 0 < F.scale := zero_lt_one.trans_le F.one_le_scale

end RatMap
end UniformSmallPoints
