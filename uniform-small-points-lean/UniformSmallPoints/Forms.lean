import UniformSmallPoints.RationalMap

/-! # Homogeneous binary forms and coefficient estimates

`Form P n f` is a finite sum of degree n monomials with coefficients
satisfying P. For the local determinant argument P is a nonarchimedean
bound. In the algebraic arguments it is the always true predicate.
-/

noncomputable section
namespace UniformSmallPoints
open Finset Function

variable {K : Type} [Field K] {n m d : ℕ} {f g : Vec K → K}
  {P Q R : K → Prop}

inductive Form (P : K → Prop) (n : ℕ) : (Vec K → K) → Prop
  | zero : Form P n (fun _ ↦ 0)
  | term (i : Fin (n+1)) {c : K} (h : P c) : Form P n (fun z ↦ c * mon i z)
  | add {u v} (hu : Form P n u) (hv : Form P n v) : Form P n (fun z ↦ u z + v z)

abbrev Binary (n : ℕ) (f : Vec K → K) : Prop := Form (fun _ ↦ True) n f

theorem mon_mul (i : Fin (n+1)) (j : Fin (m+1)) :
    ∃ k : Fin (n+m+1), ∀ z : Vec K, mon i z * mon j z = mon k z := by
  refine ⟨⟨i.val+j.val, by omega⟩, fun z ↦ ?_⟩
  simp only [mon, Nat.add_sub_cancel]
  rw [show n+m-(i.val+j.val) = (n-i.val)+(m-j.val) by omega, pow_add, pow_add]
  ring

theorem mon_split {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : t+1 = r+s) (i : Fin t) :
    ∃ (j : Fin r) (k : Fin s), ∀ z : Vec K, mon i z = mon j z * mon k z := by
  let l := min (r-1) i.val
  refine ⟨⟨l, by unfold l; omega⟩,⟨i.val-l, by unfold l; omega⟩,fun z ↦ ?_⟩
  simp only [mon]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  congr 2 <;> unfold l <;> omega

namespace Form

theorem mono (h : Form P n f) (hp : ∀ x, P x → Q x) : Form Q n f := by
  induction h with
  | zero => exact .zero
  | term i hc => exact .term i (hp _ hc)
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem times (h : Form P n f) (h' : Form Q m g) (hp : ∀ x y, P x → Q y → R (x*y)) :
    Form R (n+m) (fun z ↦ f z * g z) := by
  induction h with
  | zero => simp only [zero_mul]; exact .zero
  | @term i c hc =>
    induction h' with
    | zero => simp only [mul_zero]; exact .zero
    | @term j e he =>
      obtain ⟨l,hl⟩ := mon_mul (K := K) i j
      simp_rw [mul_mul_mul_comm c _ e, hl]
      exact .term l (hp _ _ hc he)
    | add _ _ h₁ h₂ => simp only [mul_add]; exact h₁.add h₂
  | add _ _ h₁ h₂ => simp only [add_mul]; exact h₁.add h₂

theorem const (a : K) (ha : P a) : Form P 0 (fun _ ↦ a) := by
  simpa [mon] using (Form.term (n := 0) 0 ha)

theorem sum {I : Type*} (s : Finset I) {u : I → Vec K → K} (h : ∀ i, Form P n (u i)) :
    Form P n (fun z ↦ ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem repr (h : Form P n f) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y)) :
    ∃ c : Fin (n+1) → K, (∀ i, P (c i)) ∧ ∀ z, f z = ∑ i, c i * mon i z := by
  induction h with
  | zero => exact ⟨0,fun _ ↦ h0,by simp⟩
  | @term i a hp =>
    refine ⟨fun j ↦ if j=i then a else 0,fun j ↦ ?_,fun z ↦ ?_⟩
    · dsimp only; split <;> assumption
    · simp
  | add _ _ h₁ h₂ =>
    obtain ⟨a,ha',ea⟩ := h₁
    obtain ⟨b,hb',eb⟩ := h₂
    refine ⟨fun i ↦ a i + b i, fun i ↦ ha _ _ (ha' i) (hb' i), ?_⟩
    simp [ea,eb,add_mul,sum_add_distrib]

theorem component (F : Coeff K d) (i : Fin 2) (h : ∀ j, P (F (i,j))) :
    Form P d (fun z ↦ evaluate F z i) :=
  Form.sum univ (u := fun j z ↦ F (i,j) * mon j z) (fun j ↦ .term j (h j))

theorem single {i : Fin (n+1)} (hp : P 1) : Form P n (fun z : Vec K ↦ mon i z) := by
  simpa using (Form.term i hp)

theorem coord (i : Fin 2) (hp : P 1) : Form P 1 (fun z : Vec K ↦ z i) := by
  fin_cases i
  · simpa [mon] using Form.single (i := (1 : Fin 2)) hp
  · simpa [mon] using Form.single (i := (0 : Fin 2)) hp

end Form

namespace Binary

theorem repr (h : Binary n f) :
    ∃ c : Fin (n+1) → K, ∀ z, f z = ∑ i, c i * mon i z := by
  obtain ⟨c,_,hc⟩ := Form.repr h trivial (fun _ _ _ _ ↦ trivial)
  exact ⟨c,hc⟩

theorem mul (h : Binary n f) (h' : Binary m g) : Binary (n+m) (fun z ↦ f z * g z) :=
  h.times h' (fun _ _ _ _ ↦ trivial)

theorem scale (h : Binary n f) (a : K) : Binary n (fun z ↦ a * f z) := by
  simpa only [zero_add] using Binary.mul (Form.const a (P := fun _ ↦ True) trivial) h

theorem pow (h : Binary n f) (m : ℕ) : Binary (n*m) (fun z ↦ f z ^ m) := by
  induction m with
  | zero => simp only [mul_zero,pow_zero]; exact Form.const 1 trivial
  | succ m ih => simp only [Nat.mul_succ,pow_succ]; exact ih.mul h

theorem mon_comp {u : Vec K → Vec K} (hu : ∀ i, Binary d (fun z ↦ u z i)) (j : Fin n) :
    Binary (d*(n-1)) (fun z ↦ mon j (u z)) := by
  have h := ((hu 0).pow j.val).mul ((hu 1).pow (n-1-j.val))
  rw [← Nat.mul_add, Nat.add_sub_of_le (show j.val ≤ n-1 by omega)] at h
  exact h

theorem comp (h : Binary n f) {u : Vec K → Vec K} (hu : ∀ i, Binary d (fun z ↦ u z i)) :
    Binary (d*n) (fun z ↦ f (u z)) := by
  obtain ⟨c,hc⟩ := Binary.repr h
  simp_rw [hc]
  exact Form.sum univ (u := fun i z ↦ c i * mon i (u z)) (fun i ↦ (mon_comp hu i).scale _)

theorem coeff {u : Vec K → Vec K} (hu : ∀ i, Binary d (fun z ↦ u z i)) :
    ∃ F : Coeff K d, evaluate F = u := by
  choose c hc using fun i ↦ Binary.repr (hu i)
  exact ⟨fun p ↦ c p.1 p.2, funext fun z ↦ funext fun i ↦ (hc i z).symm⟩

end Binary
end UniformSmallPoints
