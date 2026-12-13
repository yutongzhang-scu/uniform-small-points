import UniformSmallPoints.Different
/-! # A small integral spanning family from generators of bounded height -/
noncomputable section
namespace UniformSmallPoints
open NumberField Module Submodule Real
variable {E : Type} [Field E] [NumberField E] {L : ℝ} {D : ℕ}

def pool (E : Type) [Field E] (B : ℝ) : Set E :=
  {x | IsIntegral ℤ x ∧ ∀ σ : E →+* ℂ, ‖σ x‖ ≤ B}

theorem pool_span_step (s : Set E) (hs : IntermediateField.adjoin ℚ s = ⊤)
    (B R : ℝ) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hg : ∀ x ∈ s, ∃ n : ℕ, n ≠ 0 ∧ (n : E) * x ∈ pool E B)
    (ht : span ℚ (pool E R) ≠ ⊤) :
    span ℚ (pool E R) < span ℚ (pool E (B * R)) := by
  let V := span ℚ (pool E R)
  have h1 : (1 : E) ∈ V := subset_span (show (1 : E) ∈ pool E R from
    ⟨isIntegral_one, fun σ ↦ by simpa using hR⟩)
  refine lt_of_le_not_ge (span_mono fun x hx ↦ ⟨hx.1, fun σ ↦ (hx.2 σ).trans
    (le_mul_of_one_le_left (by linarith) hB)⟩) ?_
  intro he
  have stable (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ V) : x * y ∈ V := by
    obtain ⟨n,hn,hnx⟩ := hg x hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have h : (n : E) * x * y ∈ V := he (subset_span
        (show _ ∈ pool E (B * R) from ⟨hnx.1.mul hy.1,fun σ ↦ by
          rw [map_mul,norm_mul]
          exact mul_le_mul (hnx.2 σ) (hy.2 σ) (norm_nonneg _) (by linarith)⟩))
      have ht' := V.smul_mem ((n : ℚ)⁻¹) h
      rwa [Algebra.smul_def,map_inv₀,map_natCast,mul_assoc,
        inv_mul_cancel_left₀ (by exact_mod_cast hn : (n : E) ≠ 0)] at ht'
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact V.smul_mem _ ha
  apply ht
  apply eq_top_iff.mpr
  intro x hx₀
  clear hx₀
  have hx : x ∈ Algebra.adjoin ℚ s := by
    rw [← IntermediateField.adjoin_toSubalgebra,hs]; trivial
  suffices ∀ y ∈ V, x * y ∈ V by simpa using this 1 h1
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact stable a ha
  | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact V.smul_mem _ hy
  | add a b _ _ ha hb => intro y hy; rw [add_mul]; exact V.add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)

theorem pool_span (s : Set E) (hs : IntermediateField.adjoin ℚ s = ⊤)
    (hD : finrank ℚ E ≤ D) (hL : 0 ≤ L) (hg : ∀ x ∈ s, absoluteHeight x ≤ L) :
    span ℚ (pool E (exp (2*L*D) ^ D)) = ⊤ := by
  let B := exp (2*L*D)
  have hB : 1 ≤ B := one_le_exp_iff.mpr (by positivity)
  have hg' (x : E) (hx : x ∈ s) : ∃ n : ℕ, n ≠ 0 ∧ (n : E) * x ∈ pool E B := by
    obtain ⟨n, hn, hnb, hint⟩ := NumberField.exists_nat_le_mulHeight₁ x
    have hb := mulHeight_le_of_absoluteHeight_le hD (hg x hx)
    rw [max_eq_left hL] at hb
    refine ⟨n,hn,hint,fun σ ↦ ?_⟩
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul (hnb.trans hb) ((norm_embedding_le_mulHeight x σ).trans hb)
      (norm_nonneg _) (exp_pos _).le).trans_eq (by rw [← exp_add]; unfold B; ring_nf)
  let V (i : ℕ) := span ℚ (pool E (B ^ i))
  have step (i : ℕ) (hi : V i ≠ ⊤) : V i < V (i+1) := by
    unfold V; rw [pow_succ']
    exact pool_span_step s hs _ _ hB (one_le_pow₀ hB) hg' hi
  have hd (i : ℕ) (hi : V i ≠ ⊤) : i ≤ finrank ℚ (V i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hn : V i ≠ ⊤ := by
        intro h
        apply hi
        apply eq_top_iff.mpr
        rw [← h]
        unfold V; rw [pow_succ']
        exact span_mono fun x hx ↦ ⟨hx.1,fun σ ↦ (hx.2 σ).trans
          (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hB)) hB)⟩
      exact lt_of_le_of_lt (ih hn) (Submodule.finrank_lt_finrank_of_lt (step i hn))
  by_contra hn
  exact hn (Submodule.eq_top_of_finrank_eq (le_antisymm (V D).finrank_le (hD.trans (hd D hn))))

end UniformSmallPoints
