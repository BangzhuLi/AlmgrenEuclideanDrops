module

public import Frontier.HorizontalPair
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! Select one finite displacement law, common to all interior tests. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {Ω : Set (Model.X n)}
  {μ : Measure (Model.X n × Model.X n)} [IsFiniteMeasure μ]

theorem exists_horizontal_marginal (μ : Measure (Model.X n × Model.X n))
    [IsFiniteMeasure μ] (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hn : Ω.Nonempty) :
    ∃ ξ : Measure (Model.X n), IsFiniteMeasure ξ ∧
      ∀ a : Model.X n → ℝ, Continuous a → HasCompactSupport a →
        HorizontalConstant μ a Ω →
        ∀ g : Model.X n → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ Ω →
          (∫ p, a p.2 * g p.1 ∂μ) = (∫ x, g x) * ∫ z, a z ∂ξ := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hiB := b.continuous.integrable_of_hasCompactSupport (μ := volume) b.hasCompactSupport
  have hb : 0 < ∫ z, b z := by
    rw [integral_pos_iff_support_of_nonneg b.nonneg' hiB, b.support_eq]
    exact measure_ball_pos volume x hr
  let χ := fun z => b z / ∫ t, b t
  have hsubχ : Function.support χ ⊆ Function.support b := by
    unfold χ
    rw [Function.support_div]
    exact Set.inter_subset_left
  have hd : ContDiff ℝ 1 χ := b.contDiff.div_const _
  have hs : HasCompactSupport χ := b.hasCompactSupport.mono hsubχ
  have hχ : tsupport χ ⊆ Ω := by
    apply Subset.trans (closure_mono hsubχ)
    rw [b.support_eq,closure_ball x b.rOut_pos.ne']
    exact hsub
  have hp (p : Model.X n × Model.X n) : 0 ≤ χ p.1 := div_nonneg b.nonneg hb.le
  let w := fun p : Model.X n × Model.X n => ENNReal.ofReal (χ p.1)
  have hmw : Measurable w := (hd.continuous.comp continuous_fst).measurable.ennreal_ofReal
  have hi : Integrable (fun p => χ p.1) μ := by
    obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hd.continuous
    exact (integrable_const M).mono' (hd.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hM p.1)
  have : IsFiniteMeasure (μ.withDensity w) := by
    apply isFiniteMeasure_withDensity
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ hp)]
    exact ENNReal.ofReal_ne_top
  refine ⟨(μ.withDensity w).map Prod.snd, inferInstance, ?_⟩
  intro a ha has hz g hg hgs hgo
  have h := hz.pair ha has hc hd hs hχ hg hgs hgo
  have hunit : (∫ x, χ x) = 1 := by
    unfold χ
    rw [integral_div,div_self hb.ne']
  rw [hunit,one_mul] at h
  rw [h,integral_map measurable_snd.aemeasurable ha.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hmw
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all μ fun p => ?_)
  change a p.2 * χ p.1 = (w p).toReal • a p.2
  rw [smul_eq_mul,show (w p).toReal = χ p.1 from ENNReal.toReal_ofReal (hp p),mul_comm]

end Crossing.Contact
end
