module

public import Frontier.SharpExponent

@[expose] public section

/-! Quantitative locality of the two obstructions in Euclidean Drops, Theorem 1.2. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}


theorem shear_symmDiff_linear (hk : Model.body K) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : inner ℝ u v = 0) :
    ∃ D : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), volume.real (symmDiff (shearEquiv h t '' K) K) ≤ D*t := by
  obtain ⟨p,hp⟩ := hk.2.2
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨R,hR,hsub⟩ := hk.1.isBounded.subset_ball_lt 0 0
  have hK := hsub.trans Metric.ball_subset_closedBall
  refine ⟨2*n*(R/r)*volume.real K,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hr hR))] with t ht ht'
  change 0 < t at ht
  change t < r/R at ht'
  let a := 1 - t*R/r
  have ha : a ∈ Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hr).mpr ((lt_div_iff₀ hR).mp ht')), sub_lt_self _ (by positivity)⟩
  have hta : |-t| * R ≤ (1-a)*r := by
    unfold a
    rw [abs_neg,abs_of_pos ht,sub_sub_cancel,div_mul_cancel₀ _ hr.ne']
  have hs := shear_core hk hr hb hK hu hv h ha hta
  rw [neg_neg] at hs
  let F := shearEquiv h t '' K
  have he := (shear_body hk h t).1.measurableSet
  have hv' := shear_volume hu h t hk.1
  have hf : volume K ≠ ⊤ := hk.1.measure_ne_top
  rw [measureReal_symmDiff_eq he hk.1.measurableSet (hv'.trans_ne hf) hf]
  have h1 := measureReal_inter_add_sdiff hk.1.measurableSet (hv'.trans_ne hf)
  have h2 := measureReal_inter_add_sdiff he hf
  rw [inter_comm] at h2
  rw [show volume.real F = volume.real K from congrArg ENNReal.toReal hv'] at h1
  have hq : volume.real (K \ F) ≤ n * (1-a) * volume.real K :=
    (measureReal_mono (sdiff_subset_sdiff (Subset.refl _) (hs.trans inter_subset_right))
      (measure_ne_top_of_subset sdiff_subset hf)).trans (shear_shell_le hk hr hb ha)
  calc
    _ = 2 * volume.real (K \ F) := by unfold F; linarith
    _ ≤ 2 * (n * (1-a) * volume.real K) := by gcongr
    _ = _ := by unfold a; ring

/-- Uniformity in the competitor fails for every smaller positive exponent,
even if the Bregman term is discarded. -/
theorem local_lower_power_counterexample (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g V K)
    {p c : ℝ} (hp : 0 < p) (hp2 : p < 2) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ E, Model.body E ∧ Model.adm V E ∧ volume.real (symmDiff E K) < ε ∧ 0 < Model.asymmetry K E ∧
      Model.energy g E < Model.energy g K + ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) := by
  obtain ⟨u,v,hu,hv,h⟩ := shear_directions hn
  obtain ⟨d,hd,hl⟩ := shear_asymmetry_lower hk u v hu hv h
  obtain ⟨C,_,hC⟩ := shear_energy_upper hg hk hm hu hv h
  obtain ⟨D,hD⟩ := shear_symmDiff_linear hk hu hv h
  have hlim : Tendsto (fun t : ℝ => D*t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => D*t) := continuous_const.mul continuous_id
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,⟨⟨⟨h₁,h₂⟩,ht⟩,ht'⟩,h₃,h₄⟩ := ((((hC.and (power_two_obstruction hp2 hc hd C)).and
    self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))).and
    (hD.and (hlim.eventually (gt_mem_nhds hε)))).exists
  change 0 < t at ht
  change t < 1 at ht'
  have hx := hl t ((abs_of_pos ht).trans_le ht'.le) (shearEquiv h t)
    (shear_preserving hu h t) (shear_apply h t)
  rw [abs_of_pos ht] at hx
  refine ⟨_,shear_body hk h t,shear_admissible hk hm.1 hu h t,h₃.trans_lt h₄,
    lt_of_lt_of_le (mul_pos hd ht) hx,lt_of_le_of_lt h₁ ?_⟩
  rw [energy_eq_real_bounded hm.1.2.1 hk.1.isBounded hg,← EReal.coe_add,← EReal.coe_add,
    EReal.coe_lt_coe_iff,add_lt_add_iff_left]
  exact lt_of_lt_of_le h₂ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_pos hd ht).le hx hp.le) hc.le)

/-- For each fixed datum the exponent two cannot be reduced.
The same body witnesses the energy and correlation-gap obstructions. -/
theorem local_sharp_asymmetry_exponent (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g V K)
    {p c : ℝ} (hp : 0 < p) (hp2 : p < 2) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ E, Model.body E ∧ Model.adm V E ∧ volume.real (symmDiff E K) < ε ∧ IntegrableOn id E volume ∧
      Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧
      Model.energy g E < Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
      Model.gap g K E < c * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨E,hE,ha,hL,hd,ht⟩ := local_lower_power_counterexample hn hg hk hm hp hp2 hc hε
  have hf : Model.energy g E < ⊤ := by
    rw [energy_eq_real_bounded ha.2.1 hE.1.isBounded hg]
    exact EReal.coe_lt_top _
  have hb : Model.energy g K ≤ Model.energy g K + (Model.bregman g K E : EReal) :=
    le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  refine ⟨E,hE,ha,hL,continuous_id.continuousOn.integrableOn_compact hE.1,hf,hd,
    ht.trans_le (add_le_add hb le_rfl),?_⟩
  by_contra! he
  have hu := (add_le_add hb (EReal.coe_le_coe_iff.mpr he)).trans_eq
    (energy_gap_identity hg hk.1 hm.1.2.1 ha.2.1 (ha.2.2.trans hm.1.2.2.symm) hf)
  exact ht.not_ge hu

end Crossing.Contact
end
