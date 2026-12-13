import UniformSmallPoints.Coordinates

/-! # Conjugation, degree and canonical height -/

noncomputable section
namespace UniformSmallPoints
open Function Matrix Finset Submodule Real
variable {K : Type} [Field K] {d n : ℕ}

theorem mon_binary (i : Fin n) : Binary (n-1) (fun z : Vec K ↦ mon i z) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact Form.single (i := i) trivial

theorem lin_binary_comp {f : Vec K → K} (h : Binary n f) (L : Change K) :
    Binary n (fun z ↦ f (L z)) := by
  simpa only [one_mul] using Binary.comp h (u := L) (linear_binary L)

theorem lin_times_eval (G : Coeff K d) (j : Fin 2) {f : Vec K → K} (hf : Binary (d-1) f)
    (hd : 0 < d) :
    (fun z ↦ f z * evaluate G z j) ∈ Submodule.span K (Set.range (sylForms G)) := by
  cases d with
  | zero => omega
  | succ d =>
    induction hf with
    | zero => simp only [zero_mul]; exact Submodule.zero_mem _
    | @term i c _ =>
      simp_rw [mul_assoc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(j,i),rfl⟩)
    | add _ _ h₁ h₂ =>
      simp only [add_mul]
      exact Submodule.add_mem _ h₁ h₂

theorem regular_conj [Infinite K] (F : RatMap K d) (L : Change K)
    {G : Coeff K d} (hG : evaluate G = fun z ↦ L (evaluate F.coeff (L.symm z))) :
    (sylvester G).det ≠ 0 := by
  apply spans_to_regular
  have hd := F.positive
  intro i
  have hh := lin_binary_comp (mon_binary (K := K) i) L
  have hn : 2*d = 2*d-1+1 := by omega
  have hspan : (fun z ↦ mon i (L z)) ∈ Submodule.span K (Set.range (sylForms F.coeff)) := by
    have he := F.syl_spans
    rw [hn] at he
    exact spans_all he hh
  have aux (p : Idx d) : (fun z ↦ (1 : K) * sylForms F.coeff p (L.symm z)) ∈
      Submodule.span K (Set.range (sylForms G)) := by
    obtain ⟨a,ha⟩ := linear_combo L.symm p.1
    have h (z : Vec K) : evaluate F.coeff (L.symm z) p.1 = ∑ j, a j * evaluate G z j := by
      rw [← ha, hG]
      simp
    simp only [one_mul,sylForms,h,mul_sum]
    rw [show (fun z ↦ ∑ j, mon p.2 (L.symm z) * (a j * evaluate G z j)) =
        ∑ j, fun z ↦ mon p.2 (L.symm z) * (a j * evaluate G z j) from
      by funext z; rw [Finset.sum_apply]]
    apply Submodule.sum_mem
    intro j _
    simp_rw [mul_left_comm _ (a j)]
    exact Submodule.smul_mem _ _ (lin_times_eval G j
      (lin_binary_comp (mon_binary p.2) L.symm) hd)
  simpa only [one_mul, LinearEquiv.apply_symm_apply] using
    (spans_push (k := L.symm) (w := fun _ ↦ 1) hspan aux)

theorem conjugate_exists [Infinite K] (F : RatMap K d) (L : Change K) :
    ∃ G : RatMap K d, evaluate G.coeff = fun z ↦ L (evaluate F.coeff (L.symm z)) := by
  have h₁ (i : Fin 2) : Binary d (fun z ↦ evaluate F.coeff (L.symm z) i) :=
    lin_binary_comp (Form.component F.coeff i (fun _ ↦ trivial)) _
  have h₂ (i : Fin 2) : Binary d (fun z ↦ L (evaluate F.coeff (L.symm z)) i) := by
    simpa only [mul_one] using Binary.comp (linear_binary L i)
      (u := fun z ↦ evaluate F.coeff (L.symm z)) h₁
  obtain ⟨c,hc⟩ := Binary.coeff (u := fun z ↦ L (evaluate F.coeff (L.symm z))) h₂
  exact ⟨⟨c,F.positive,regular_conj F L hc⟩,hc⟩

def Conjugate (F G : RatMap K d) : Prop := ∃ L : Change K, Semiconj (act L) F G

namespace Conjugate

theorem refl (F : RatMap K d) : Conjugate F F :=
  ⟨LinearEquiv.refl _ _, by intro x; simp [act]⟩

theorem trans {F G H : RatMap K d} (h : Conjugate F G) (h' : Conjugate G H) :
    Conjugate F H := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨M,hM⟩ := h'
  exact ⟨L.trans M, fun x ↦ by rw [act_trans,act_trans,hL x,hM]⟩

theorem symm {F G : RatMap K d} (h : Conjugate F G) : Conjugate G F := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L.symm, fun x ↦ ?_⟩
  apply (act_bij L).injective
  rw [inv_act, hL, inv_act]

end Conjugate

theorem conjugate_by [Infinite K] (F : RatMap K d) (L : Change K) :
    ∃ G : RatMap K d, Semiconj (act L) F G := by
  obtain ⟨G,hG⟩ := conjugate_exists F L
  refine ⟨G, fun x ↦ ?_⟩
  rw [act,act, G.apply_pt (L.map_ne_zero_iff.mpr (lift_ne_zero _)),hG]
  simp only [LinearEquiv.symm_apply_apply]
  exact act_pt L (F.evaluate_ne (lift_ne_zero x))

variable [NumberField K]

theorem act_upper (L : Change K) :
    ∃ C : ℝ, ∀ x, pointHeight (act L x) ≤ C + pointHeight x := by
  obtain ⟨c,hc⟩ := Binary.coeff (u := L) (linear_binary L)
  have h (x : PLine K) : evaluate c (liftPoint x) ≠ 0 := by
    rw [hc]
    exact L.map_ne_zero_iff.mpr (lift_ne_zero x)
  have hn : c ≠ 0 := by
    intro he
    apply h none
    simp [he,evaluate,funext_iff]
  refine ⟨log 2 + tupleHeight c, fun x ↦ ?_⟩
  rw [act,← show evaluate c (liftPoint x) = _ from congrFun hc _, ← tuple_pt (h x),
    pointHeight_lift]
  refine (Accounts.vector (h x)).le
    (((Accounts.archOnly K _).add (Accounts.vector hn)).add (Accounts.vector (lift_ne_zero x))) ?_
  intro v
  have hs := Real.log_le_log (mag_pos (av v) (h x)) (av_evaluate v c (liftPoint x))
  rw [pow_one, log_mul (archFactor_pos _ (by decide)).ne'
    (mul_pos (mag_pos _ hn) (mag_pos _ (lift_ne_zero x))).ne',
    log_mul (mag_pos _ hn).ne' (mag_pos _ (lift_ne_zero x)).ne',log_archFactor, ← add_assoc] at hs
  norm_num at hs
  exact hs

theorem act_error (L : Change K) : ∃ B : ℝ, ∀ x, |pointHeight (act L x) - pointHeight x| ≤ B := by
  obtain ⟨C,h⟩ := act_upper L
  obtain ⟨D,h'⟩ := act_upper L.symm
  refine ⟨max C D, fun x ↦ ?_⟩
  have he := h' (act L x)
  rw [act_inv] at he
  rw [abs_le]
  constructor <;> linarith [h x, le_max_left C D, le_max_right C D]

theorem hat_conjugate {F G : RatMap K d} (hd : 2 ≤ d) {L : Change K}
    (h : Semiconj (act L) F G) (x : PLine K) : G.hat (act L x) = F.hat x := by
  obtain ⟨_,he⟩ := act_error L
  exact F.heightError.transport hd _ h he x

end UniformSmallPoints
