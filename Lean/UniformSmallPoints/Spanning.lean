import UniformSmallPoints.Forms

/-! # Sylvester surjectivity and powers of pairs of binary forms

Surjectivity of the Sylvester matrix first gives spanning in degree 2d−1.
Splitting off extra monomials and iterating gives the algebraic part of
Baker's basis argument, without invoking a function-field degree theorem.
-/

noncomputable section
namespace UniformSmallPoints
open Finset Function Matrix Submodule

variable {K : Type} [Field K] {d n : ℕ}

def spans {I : Type} (u : I → Vec K → K) (n : ℕ) : Prop :=
  ∀ i : Fin n, (fun z ↦ mon i z) ∈ Submodule.span K (Set.range u)

theorem spans_push {I J : Type} {u : I → Vec K → K} {v : J → Vec K → K}
    {k : Vec K → Vec K} {w f : Vec K → K}
    (h : f ∈ Submodule.span K (Set.range u))
    (h₁ : ∀ i, (fun z ↦ w z * u i (k z)) ∈ Submodule.span K (Set.range v)) :
    (fun z ↦ w z * f (k z)) ∈ Submodule.span K (Set.range v) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h₁ i
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a]
    exact Submodule.smul_mem _ a hx

theorem spans_all {I : Type} {u : I → Vec K → K} (h : spans u (n+1)) {f : Vec K → K}
    (hf : Binary n f) : f ∈ Submodule.span K (Set.range u) := by
  induction hf with
  | zero => exact Submodule.zero_mem _
  | term i hp => exact Submodule.smul_mem _ _ (h i)
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂

def sylForms (F : Coeff K d) (p : Idx d) (z : Vec K) : K :=
  mon p.2 z * evaluate F z p.1

theorem syl_repr (F : Coeff K d) (p : Idx d) (z : Vec K) :
    sylForms F p z = ∑ q, sylvester F p q * highPowers d z q := by
  rw [sylForms, mul_comm, ← sylvester_mul]
  rfl

theorem RatMap.syl_spans (F : RatMap K d) : spans (sylForms F.coeff) (2*d) := by
  classical
  intro i
  let j := finProdFinEquiv.symm i
  obtain ⟨c,hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr F.unit (Pi.single j 1)
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c,?_⟩
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, syl_repr, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  change ∑ q, (c ᵥ* sylvester F.coeff) q * highPowers d z q = _
  change c ᵥ* sylvester F.coeff = Pi.single j 1 at hc
  rw [hc, sum_eq_single j]
  · rw [Pi.single_eq_same, one_mul, highPowers, show j = finProdFinEquiv.symm i from rfl, Equiv.apply_symm_apply]
  · intro q _ hn
    rw [Pi.single_eq_of_ne hn, zero_mul]
  · simp

theorem RatMap.high_spans (F : RatMap K d) (hn : 2*d ≤ n) :
    spans (fun p : Fin 2 × Fin (n-d) ↦
      fun z ↦ mon p.2 z * evaluate F.coeff z p.1) n := by
  have hd := F.positive
  intro i
  obtain ⟨j,l,hl⟩ := mon_split (K := K) (r := n-2*d+1) (s := 2*d)
    (by omega) (by omega) (by omega) i
  simp_rw [hl]
  apply spans_push (k := id) (w := fun z ↦ mon j z) (F.syl_spans l)
  intro p
  have h : ∃ m : Fin (n-d), ∀ z : Vec K, mon j z * mon p.2 z = mon m z := by
    refine ⟨⟨j.val+p.2.val,by omega⟩,fun z ↦ ?_⟩
    simp only [mon,Nat.add_sub_cancel]
    rw [show n-d-1-(j.val+p.2.val) = (n-2*d-j.val)+(d-1-p.2.val) by omega,
      pow_add,pow_add]
    ring
  obtain ⟨m,hm⟩ := h
  apply Submodule.subset_span
  exact ⟨(p.1,m),funext fun z ↦ by simp only [id_eq, sylForms, ← mul_assoc, hm]⟩

theorem RatMap.layer (F : RatMap K d) (hn : 0 < n) :
    spans (fun p : Fin n × Fin d ↦ fun z ↦ mon p.2 z * mon p.1 (evaluate F.coeff z)) (n*d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      intro i
      apply Submodule.subset_span
      refine ⟨(0, ⟨i.val, by simpa using i.isLt⟩), ?_⟩
      funext z
      simp [mon]
    | succ n =>
      have h₀ : 2*d ≤ (n+1+1)*d := by exact Nat.mul_le_mul_right _ (by omega)
      intro i
      refine (Submodule.span_le.mpr ?_) (F.high_spans h₀ i)
      rintro _ ⟨p,rfl⟩
      have hl : (n+1+1)*d - d = (n+1)*d := by rw [Nat.succ_mul,Nat.add_sub_cancel]
      let j := Fin.cast hl p.2
      have he (z : Vec K) : mon p.2 z = mon j z := by simp [mon,j,hl]
      simp only [he]
      simp_rw [mul_comm _ (evaluate F.coeff _ p.1)]
      apply spans_push (k := id) (w := fun z ↦ evaluate F.coeff z p.1)
        (ih (Nat.succ_pos _) j)
      intro q
      apply Submodule.subset_span
      obtain ⟨a,b⟩ := p
      fin_cases a
      · refine ⟨(q.1.succ,q.2),funext fun z ↦ ?_⟩
        simp only [id_eq,mon,Fin.val_succ,Nat.add_sub_cancel,
          show n+1-(q.1.val+1) = n-q.1.val by omega, pow_succ]
        ring!
      · refine ⟨(q.1.castSucc,q.2),funext fun z ↦ ?_⟩
        simp only [id_eq,mon,Fin.val_castSucc,Nat.add_sub_cancel,
          show n+1-q.1.val = n-q.1.val+1 by omega, pow_succ]
        ring!

end UniformSmallPoints
