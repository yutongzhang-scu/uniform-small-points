import UniformSmallPoints.RationalMap
import UniformSmallPoints.Canonical

/-! # Height bounds for rational maps (Lemma 4.1)

We apply Cramer's rule directly to the vector of all monomials of degree
2d−1. This gives both the reverse height inequality and the local equality
at primes of good reduction.
-/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Real
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

def heightConstant (d : ℕ) : ℝ :=
  2*d + log (d+1) + log (2*d).factorial

theorem log_factorial_nonneg (n : ℕ) : 0 ≤ log n.factorial :=
  Real.log_nonneg (Nat.one_le_cast.mpr (Nat.factorial_pos n))

theorem heightConstant_nonneg (d : ℕ) : 0 ≤ heightConstant d :=
  add_nonneg (add_nonneg (by positivity) (log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) d)])))
    (log_factorial_nonneg _)

theorem av_evaluate (v : Place K) (F : Coeff K d) (z : Vec K) :
    mag (av v) (evaluate F z) ≤
      archFactor (d+1) v * (mag (av v) F * mag (av v) z ^ d) := by
  apply mag_le
  intro i
  rw [show archFactor (K := K) (d+1) = archFactor (Fintype.card (Fin (d+1))) by simp]
  unfold evaluate
  apply local_sum _ (mul_nonneg (mag_nonneg _ _) (pow_nonneg (mag_nonneg _ _) _))
  intro j
  rw [map_mul]
  exact mul_le_mul (le_mag _ _ _) (mon_le (av v) j z) ((av v).nonneg _) (mag_nonneg _ _)

theorem av_sylvester (v : Place K) (F : Coeff K d) (i j : Idx d) :
    av v (sylvester F i j) ≤ mag (av v) F := by
  rcases sylvester_entry F i j with he|⟨k,he⟩
  · rw [he,map_zero]
    exact mag_nonneg _ _
  · rw [he]
    exact le_mag _ _ _

@[simp] theorem card_idx (d : ℕ) : Fintype.card (Idx d) = 2*d := by simp [Idx]

theorem av_resultant (v : Place K) (F : Coeff K d) :
    av v (sylvester F).det ≤ archFactor (2*d).factorial v * mag (av v) F ^ (2*d) := by
  simpa only [card_idx] using det_bound_const v (sylvester F) (mag_nonneg _ _) (av_sylvester v F)

theorem reverse_evaluate (v : Place K) (F : Coeff K d) {z : Vec K} (hz : z ≠ 0) (hd : 0 < d) :
    av v (sylvester F).det * mag (av v) z ^ d ≤ archFactor (2*d).factorial v *
      (mag (av v) F ^ (2*d-1) * mag (av v) (evaluate F z)) := by
  have : Nonempty (Idx d) := ⟨0,⟨0,hd⟩⟩
  obtain ⟨i, hi⟩ := max_mon (av v) z (by omega : 0 < 2*d)
  have h := det_bound_cramer v (sylvester F) (highPowers d z)
    (mag_nonneg _ _) (av_sylvester v F) (finProdFinEquiv.symm i)
  rw [highPowers, Equiv.apply_symm_apply, hi, card_idx] at h
  have h' : mag (av v) (sylvester F *ᵥ highPowers d z) ≤
      mag (av v) (evaluate F z) * mag (av v) z ^ (d-1) := by
    apply mag_le
    intro p
    rw [sylvester_mul, map_mul]
    exact mul_le_mul (le_mag _ _ _) (mon_le _ _ _) ((av v).nonneg _) (mag_nonneg _ _)
  apply le_of_mul_le_mul_right _ (pow_pos (mag_pos (av v) hz) (d-1))
  rw [mul_assoc, ← pow_add, show d+(d-1) = 2*d-1 by omega]
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h' (pow_nonneg (mag_nonneg _ _) _))
    (archFactor_pos _ (Nat.factorial_pos _)).le).trans_eq (by ring))

namespace RatMap
variable (F : RatMap K d)

def Good (v : PrimePlace K) : Prop :=
  ν v (sylvester F.coeff).det = mag (ν v) F.coeff ^ (2*d)

theorem good_mag {v : PrimePlace K} (hg : F.Good v) {z : Vec K} (hz : z ≠ 0) :
    mag (ν v) (evaluate F.coeff z) = mag (ν v) F.coeff * mag (ν v) z ^ d := by
  have hu := av_evaluate (.inr v) F.coeff z
  have hl := reverse_evaluate (.inr v) F.coeff hz F.positive
  simp only [av, archFactor, Sum.elim_inr, one_mul] at hu hl
  unfold Good at hg
  rw [hg, ← pow_sub_one_mul (show 2*d ≠ 0 by have := F.positive; omega), mul_assoc] at hl
  exact le_antisymm hu (le_of_mul_le_mul_left hl (pow_pos (mag_pos _ F.coeff_ne) _))

theorem upper (x : PLine K) : pointHeight (F x) ≤ log (d+1) + (F.height + d * pointHeight x) := by
  let z := liftPoint x
  have hz := lift_ne_zero x
  have he := F.evaluate_ne hz
  rw [apply, ← tuple_pt he, pointHeight_lift x]
  change tupleHeight (evaluate F.coeff z) ≤ log (d+1) +
      (tupleHeight F.coeff + d * tupleHeight z)
  refine (Accounts.vector he).le ((Accounts.archOnly K _).add
    ((Accounts.vector F.coeff_ne).add ((Accounts.vector hz).mul d))) ?_
  intro v
  have ha := archFactor_pos v (Nat.succ_pos d)
  have hb := mag_pos (av v) F.coeff_ne
  have hc := mag_pos (av v) hz
  have h := Real.log_le_log (mag_pos (av v) he) (av_evaluate v F.coeff z)
  rw [log_mul ha.ne' (mul_pos hb (pow_pos hc d)).ne', log_mul hb.ne' (pow_pos hc d).ne',
    log_pow, log_archFactor, Nat.cast_succ] at h
  exact h

theorem lower (x : PLine K) :
    d * pointHeight x ≤ log (2*d).factorial + (((2*d-1 : ℕ) : ℝ) * F.height + pointHeight (F x)) := by
  let z := liftPoint x
  have hz := lift_ne_zero x
  have he := F.evaluate_ne hz
  rw [apply, ← tuple_pt he, pointHeight_lift x, ← zero_add ((d : ℝ) * _)]
  refine ((Accounts.scalar F.regular).add ((Accounts.vector hz).mul d)).le
    ((Accounts.archOnly K _).add (((Accounts.vector F.coeff_ne).mul _).add
      (Accounts.vector he))) ?_
  intro v
  have h₁ := (av v).pos_iff.mpr F.regular
  have h₂ := pow_pos (mag_pos (av v) hz) d
  have h₃ := archFactor_pos v (Nat.factorial_pos (2*d))
  have h₄ := pow_pos (mag_pos (av v) F.coeff_ne) (2*d-1)
  have h₅ := mag_pos (av v) he
  have h := Real.log_le_log (mul_pos h₁ h₂) (reverse_evaluate v F.coeff hz F.positive)
  rw [log_mul h₁.ne' h₂.ne', log_mul h₃.ne' (mul_pos h₄ h₅).ne', log_mul h₄.ne' h₅.ne',
    log_pow, log_pow, log_archFactor] at h
  exact h

theorem heightError : HeightError d F pointHeight (heightConstant d * F.scale) := by
  intro x
  have hd := F.positive
  have hh := F.height_nonneg
  have h₀ : 0 ≤ log ((d : ℝ)+1) := log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) d)])
  have h₁ := log_factorial_nonneg (2*d)
  have h₂ : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h₃ := F.lower x
  rw [Nat.cast_sub (by omega : 1 ≤ 2*d)] at h₃
  push_cast at h₃
  rw [abs_le, heightConstant, scale]
  constructor <;> nlinarith [F.upper x, mul_nonneg h₀ hh, mul_nonneg h₁ hh]

def hat (x : PLine K) : ℝ := canonical d F pointHeight x

theorem scales (hd : 2 ≤ d) : Scales d F F.hat := F.heightError.scales hd

theorem hat_nonneg (hd : 2 ≤ d) (x : PLine K) : 0 ≤ F.hat x :=
  F.heightError.nonneg hd pointHeight_nonneg x

theorem comparison (hd : 2 ≤ d) (x : PLine K) :
    |pointHeight x - F.hat x| ≤ heightConstant d * F.scale := by
  apply (F.heightError.comparison hd x).trans
  apply div_le_self (mul_nonneg (heightConstant_nonneg _) F.scale_pos.le)
  have h : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

theorem ordinary_le (hd : 2 ≤ d) (x : PLine K) :
    pointHeight x ≤ F.hat x + heightConstant d * F.scale := by
  linarith [(abs_le.mp (F.comparison hd x)).2]

end RatMap
end UniformSmallPoints
