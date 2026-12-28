import Frontier.ReducedRadius
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The all-radii definition is Borel. Rational radii suffice precisely
because the closed-ball averages are right continuous on the support.
No disintegration or spherical null-set hypothesis is needed. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal MeasureTheory
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {μ : Measure (Model.X n)} [IsFiniteMeasure μ]
    {N : Model.X n → Model.X n} {x : Model.X n}

/-- Countable testing of a limit from the right. -/
theorem reduced_limit_rat_iff {Y : Type*} [MetricSpace Y] {g : ℝ → Y} {v : Y}
    (h : ∀ r : ℝ, 0 < r → Tendsto g (𝓝[>] r) (𝓝 (g r))) :
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝 v) ↔
      Tendsto (fun q : ℚ => g (q:ℝ)) (𝓝[>] 0) (𝓝 v) := by
  constructor
  · intro ht
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Metric.tendsto_nhds.mp ht ε hε)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (0:ℝ) < δ from hδ)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℚ) < q by exact_mod_cast hq)] with t ht
    exact hb (show (t:ℝ) ∈ Ioo 0 δ from
      ⟨by exact_mod_cast ht.1,lt_trans (by exact_mod_cast ht.2) hq'⟩)
  · intro ht
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨q,hq,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε))
    have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
    filter_upwards [Ioo_mem_nhdsGT hq'] with r hr
    obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Metric.tendsto_nhds.mp (h r hr.1) (ε/2) (half_pos hε))
    obtain ⟨t,hrt,htu⟩ := exists_rat_btwn (lt_min (show r < u from hu) hr.2)
    have htq : t ∈ Ioo (0:ℚ) q := by
      refine ⟨?_,?_⟩
      · exact_mod_cast hr.1.trans hrt
      · exact_mod_cast (lt_min_iff.mp htu).2
    have h₁ : dist (g (t:ℝ)) (g r) < ε/2 :=
      hu' (show (t:ℝ) ∈ Ioo r u from ⟨hrt,(lt_min_iff.mp htu).1⟩)
    have h₂ : dist (g (t:ℝ)) v < ε/2 := hb htq
    refine (dist_triangle (g r) (g (t:ℝ)) v).trans_lt ?_
    rw [dist_comm (g r)]
    linarith only [h₁,h₂]

theorem mem_reducedBoundaryOf_iff_rat (hi : Integrable N μ) :
    x ∈ reducedBoundaryOf μ N ↔ x ∈ μ.support ∧
      (∃ v : Model.X n, Tendsto (fun q : ℚ => ⨍ y in closedBall x (q:ℝ), N y ∂μ)
        (𝓝[>] 0) (𝓝 v)) ∧
      Tendsto (fun q : ℚ => ‖⨍ y in closedBall x (q:ℝ), N y ∂μ‖) (𝓝[>] 0) (𝓝 1) := by
  simp only [reducedBoundaryOf,mem_ofPred_eq,reduced_ball_support_iff]
  refine and_congr_right fun hx => ?_
  let g := fun r : ℝ => ⨍ y in closedBall x r, N y ∂μ
  have hh : ∀ r : ℝ, 0 < r → Tendsto g (𝓝[>] r) (𝓝 (g r)) :=
    fun _ hr => reduced_ball_mean_right hi hx hr
  constructor
  · rintro ⟨v,hv,ht⟩
    have ht' := (reduced_limit_rat_iff hh).mp ht
    exact ⟨⟨v,ht'⟩,hv ▸ ht'.norm⟩
  · rintro ⟨⟨v,ht⟩,hv⟩
    exact ⟨v,tendsto_nhds_unique ht.norm hv,(reduced_limit_rat_iff hh).mpr ht⟩

theorem measurableSet_reducedBoundaryOf_of_integrable (hN : Measurable N)
    (hi : Integrable N μ) : MeasurableSet (reducedBoundaryOf μ N) := by
  let A := fun (q : ℚ) (x : Model.X n) => ⨍ y in closedBall x (q:ℝ), N y ∂μ
  have hm (q) : Measurable (A q) := reduced_ball_mean_measurable hN _ μ
  have he := MeasureTheory.measurableSet_exists_tendsto (l := 𝓝[>] (0:ℚ)) hm
  have hn := MeasureTheory.measurableSet_tendsto_fun (l := 𝓝[>] (0:ℚ))
    (fun q => (hm q).norm) (show Measurable (fun _ : Model.X n => (1:ℝ)) from measurable_const)
  have eq : reducedBoundaryOf μ N =
      μ.support ∩ ({x | ∃ v, Tendsto (fun q => A q x) (𝓝[>] 0) (𝓝 v)} ∩
        {x | Tendsto (fun q => ‖A q x‖) (𝓝[>] 0) (𝓝 1)}) :=
    Set.ext fun _ => mem_reducedBoundaryOf_iff_rat hi
  rw [eq]
  exact μ.isClosed_support.measurableSet.inter (he.inter hn)

theorem measurableSet_reducedBoundaryOf (hN : Measurable N)
    (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1) : MeasurableSet (reducedBoundaryOf μ N) :=
  measurableSet_reducedBoundaryOf_of_integrable hN (reduced_normal_integrable hN hu)

/-- Conullness, hence restriction to this boundary does not change
the variational perimeter measure. -/
theorem restrict_reducedBoundaryOf (hN : Measurable N)
    (hu : ∀ᵐ x ∂μ, ‖N x‖ = 1) :
    μ.restrict (reducedBoundaryOf μ N) = μ :=
  Measure.restrict_eq_self_of_ae_mem ((reduced_ball_ae hN hu).mono fun _ h => h.1)

omit [IsFiniteMeasure μ] in
/-- Changes of representative on a null set leave the entire set of
reduced points unchanged, including points of the exceptional set. -/
theorem reducedBoundaryOf_congr {M : Model.X n → Model.X n} (h : N =ᵐ[μ] M) :
    reducedBoundaryOf μ N = reducedBoundaryOf μ M := by
  have he (x : Model.X n) (r : ℝ) :
      (⨍ y in closedBall x r, N y ∂μ) = ⨍ y in closedBall x r, M y ∂μ :=
    average_congr (ae_restrict_of_ae h)
  simp only [reducedBoundaryOf,he]

end Crossing.Contact
end
