import UniformSmallPoints.Determinant
import UniformSmallPoints.Averaging
import UniformSmallPoints.Absorption

/-! # The determinant estimate for arbitrary finite sets (Proposition 4.2) -/

noncomputable section
namespace UniformSmallPoints
open Finset Real Classical
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {d r n m : ℕ}

def detConstant (d : ℕ) : ℝ :=
  4 * d * (1 + ((d-1 : ℕ) : ℝ) * heightConstant d / log 2)

theorem detConstant_nonneg (d : ℕ) : 0 ≤ detConstant d := by
  have := heightConstant_nonneg d
  have : 0 < log 2 := Real.log_pos (by norm_num)
  unfold detConstant
  positivity

theorem remainder_nonneg (m : ℕ) : 0 ≤ remainder m := by
  by_cases hm : m = 0
  · simp [remainder,hm]
  have h : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
  exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)

theorem log_factorial_le (_hn : 2 ≤ n) :
    log n.factorial ≤ n * log (n : ℝ) := by
  have h : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have he := Real.log_le_log h (Nat.cast_le (α := ℝ) |>.mpr (Nat.factorial_le_pow n))
  rwa [Nat.cast_pow,Real.log_pow] at he

theorem det_error_le (hd : 2 ≤ d) (hn : 2 ≤ n) (he : n = d^r)
    (hm : n ≤ m) (hm' : m < n*d) {H : ℝ} (hH : 1 ≤ H) :
    2 * (log n.factorial + n * (((d-1 : ℕ) : ℝ) * r * heightConstant d * H)) ≤
      (n : ℝ) * ((n-1 : ℕ) : ℝ) * (detConstant d * remainder m * H) := by
  have h₀ : 0 < log 2 := Real.log_pos (by norm_num)
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm₀ : (n : ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (m : ℝ) ≤ n*d := by exact_mod_cast hm'.le
  have hm₂ : 0 < (m : ℝ) := by linarith
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hl : 0 ≤ log (2 * (m : ℝ)) := log_nonneg (by linarith)
  have hl' : log (n : ℝ) ≤ log (2 * (m : ℝ)) := log_le_log hn₀ (by linarith)
  have h₁ : (r : ℝ) ≤ log (2 * (m : ℝ)) / log 2 := by
    rw [le_div_iff₀ h₀, ← log_pow]
    apply (Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) r) _).trans hl'
    rw [he,Nat.cast_pow]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _
  let A := ((d-1 : ℕ) : ℝ) * heightConstant d
  have ha : 0 ≤ A := mul_nonneg (by positivity) (heightConstant_nonneg _)
  have h₂ : A * r * H ≤ A * (log (2 * (m : ℝ)) / log 2) * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ ha) (by linarith)
  have h₃ : log n.factorial ≤ n * (log (2 * (m : ℝ)) * H) :=
    (log_factorial_le hn).trans (mul_le_mul_of_nonneg_left
      (hl'.trans (le_mul_of_one_le_right hl hH)) hn₀.le)
  have h₄ : 2 ≤ ((n-1 : ℕ) : ℝ) * (4*d / m) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,← mul_div_assoc, le_div_iff₀ hm₂]
    nlinarith [(Nat.cast_nonneg (α := ℝ) d)]
  have ht := mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ n * ((1 + A / log 2) * log (2 * (m : ℝ)) * H) by positivity)
  apply le_trans _ (ht.trans_eq (by unfold detConstant remainder A; ring))
  unfold A at h₂ ⊢
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₃, mul_le_mul_of_nonneg_left h₂ hn₀.le]

namespace RatMap
variable (F : RatMap K d)

/-- The factor 2 on the canonical mean is independent of the degree. -/
theorem determinant (hd : 2 ≤ d) (T : Finset (PLine K)) (hm : d ≤ T.card) :
    collision F.badPlaces T ≤ 2 * (𝔼 x ∈ T, F.hat x) +
      detConstant d * remainder T.card * F.scale := by
  let r := Nat.log d T.card
  have hh : 1 ≤ r := Nat.le_log_of_pow_le hd (by simpa using hm)
  have hn : 2 ≤ d^r := hd.trans (le_self_pow₀ (by omega) (by omega))
  have h₁ : d^r ≤ T.card := Nat.pow_log_le_self _ (by omega)
  have h₂ : T.card < d^r*d := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self hd _
  refine subsample_le _ _ _ _ hn ?_ T h₁
  intro S hs
  obtain ⟨x,hx,rfl⟩ := enumerate hs
  have ht := F.det_power hd hx
  have hb := det_error_le hd hn rfl h₁ h₂ F.one_le_scale
  have hp : 0 < ((d^r : ℕ) : ℝ) := by exact_mod_cast (show 0 < d^r by omega)
  have hp' : 0 < ((d^r-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d^r-1 by omega)
  rw [expect_eq_sum_div_card,sum_image hx.injOn,card_image_of_injective _ hx,
    card_univ,Fintype.card_fin]
  apply le_of_mul_le_mul_left _ (mul_pos hp hp')
  change _ * collision _ _ ≤ _
  have hc : (↑(d^r : ℕ) : ℝ) * ((d^r-1 : ℕ) : ℝ) * (2 * ((∑ i, F.hat (x i)) / (d^r : ℕ))) =
      2 * ((d^r-1 : ℕ) : ℝ) * ∑ i, F.hat (x i) := by field_simp
  rw [mul_add, hc]
  linarith

end RatMap
end UniformSmallPoints
