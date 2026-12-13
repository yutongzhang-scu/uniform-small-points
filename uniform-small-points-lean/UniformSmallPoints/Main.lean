import UniformSmallPoints.Descent

/-! # Theorem 1.1 and Corollary 1.2, in the precise conditional form of the paper -/
noncomputable section
namespace UniformSmallPoints
open Function Finset Module
variable {d D M k : ℕ} {δ : ℝ}

/-- Select a size threshold after the abc coefficient and sample length have been fixed. -/
theorem finish_parameters (d k m₀ : ℕ) (A c : ℝ) (hk : 4*c*interpFactor d*A/k ≤ 1/6) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 2*d+1 ≤ m ∧ m₀ ≤ m ∧
      ∀ n ≥ m, 4*c*interpFactor d*A/k + 48*c*d*interpFactor d*δ +
        24*c*interpFactor d*detConstant d*remainder n ≤ 1/2 := by
  obtain ⟨δ,hδ,hδ',h⟩ := choose_delta (48*c*d*interpFactor d)
  have ht := remainder_tendsTo_zero.const_mul (24*c*interpFactor d*detConstant d)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6)))
  refine ⟨δ,max (2*d+1) (max m₀ N),hδ,hδ',by omega,by omega,fun n hn ↦ ?_⟩
  have := hN n (by omega)
  linarith

theorem RatMap.transfer {K : Type} [Field K] [NumberField K] (F : RatMap K d) (hd : 2 ≤ d)
    (h : ∀ G : RatMap K d, G.Minimal → G.scale = F.minimalScale →
      SmallBound G.hat G.scale δ M) :
    SmallBound F.hat F.minimalScale δ M := by
  obtain ⟨G,hc,hm⟩ := F.exists_minimal
  have he := F.minimalScale_eq hc hm
  obtain ⟨L,hL⟩ := hc
  refine AtMost.pullback (h G hm he.symm) (act_bij L).1 ?_
  intro x hx
  rw [hat_conjugate hd hL,← he]
  exact hx

def UniformBound (d D : ℕ) (δ : ℝ) (M : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ D →
    ∀ F : RatMap K d, SmallBound F.hat F.minimalScale δ M

/-- Theorem 1.1. The constants are chosen before the number field and the map. -/
theorem uniform_small_points (hd : 2 ≤ d) (abc : HigherABC D) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ 1 ≤ M ∧ UniformBound d D δ M := by
  obtain ⟨k,hk,ha⟩ := choose_length (4*2*interpFactor d*fieldFactor d D)
  obtain ⟨m₀,C,_,_,hu⟩ := configuration abc hk
  obtain ⟨δ,m,hδ,hδ',hm,hm₀,hparam⟩ := finish_parameters d k m₀ (fieldFactor d D) 2 ha
  obtain ⟨M,hM,hN⟩ := northcott_finish D m (1 + heightConstant d)
    (2 * (interpFactor d * C + interpError d)) (by linarith [heightConstant_nonneg d])
  refine ⟨δ,M,hδ,hM,?_⟩
  intro K _ _ hK F
  apply F.transfer hd
  intro G hmin _
  refine hN K hK _ G.scale (fun x hx ↦ G.small_ordinary hd hδ' hx) ?_
  intro S hs hS
  let T := G.combined S
  have ht : m ≤ T.card := hs ▸ G.combined_lower S
  obtain ⟨A,H,U,hA,he,hcard,hr,hcost,hsmall⟩ :=
    G.descend hd hK hδ' T (G.small_combined hd hδ hS)
  have hl := G.lower_configuration (S := S) (by omega)
  rw [G.minimalScale_eq (Conjugate.refl G) hmin,← hr] at hl
  have hup := hu A hA H.badPlaces U (by omega)
  have hdet := H.det_small hd (by omega) hsmall
  rw [he] at hdet
  exact absorb G.scale_pos.le (hparam U.card (by omega))
    (combine_estimates (c := 2) hk (interpFactor_nonneg _) (by norm_num) hl
      (by norm_num; exact hup) hcost hdet)

/-- Corollary 1.2. The same constants give both conclusions. -/
theorem UniformBound.consequences (hd : 2 ≤ d) (hδ : 0 < δ) (h : UniformBound d D δ M)
    (K : Type) [Field K] [NumberField K] (hK : finrank ℚ K ≤ D) (F : RatMap K d) :
    AtMost (Preperiodic F) M ∧
    ∀ x, Wandering F x → δ / (d:ℝ)^M * F.minimalScale < F.hat x :=
  ⟨mortonSilverman hd (F.scales hd) F.minimalScale_pos.le hδ (h K hK F),
   fun _ hw ↦ dynamicalLang hd (F.scales hd) F.minimalScale_pos.le hδ (h K hK F) hw⟩

end UniformSmallPoints
