import Frontier.HessianChartDensity
import Frontier.FiniteDirectional

/-! Absolute and singular parts of the distributional trace on a chart. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {ι : Type*} [Fintype ι] {H : Model.X n → Model.X n →L[ℝ] Model.X n}

theorem directional_trace_on (hc : ConvexOn ℝ S ψ)
    (ho : IsOpen V) (hi : V ⊆ interior S)
    (hh : ∀ᵐ y ∂volume.restrict V, HessianAt ψ (H y) y)
    (b : OrthonormalBasis ι ℝ (Model.X n))
    (ρ : ι → Measure (Model.X n)) [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (hm : ∀ i, DirectionalMeasureOn V (gradient ψ) (b i) (b i) (ρ i)) :
    let m₀ := ∑ i, ρ i
    let τ := m₀.singularPart volume
    τ ⟂ₘ volume ∧
    m₀.restrict V = τ.restrict V + (volume.restrict V).withDensity
      (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)) := by
  intro m₀ τ
  refine ⟨Measure.mutuallySingular_singularPart _ _,?_⟩
  have hs := congrArg (fun m : Measure (Model.X n) => m.restrict V)
    (finite_directional_split ρ Finset.univ)
  rw [Measure.restrict_add,restrict_withDensity ho.measurableSet] at hs
  refine hs.trans (congrArg (fun m => τ.restrict V + m) ?_)
  apply withDensity_congr_ae
  have ha i := (hm i).density_on_target ho hi hc hh
  have hb (i : ι) := ae_restrict_of_ae (s := V) (Measure.rnDeriv_lt_top (ρ i) volume)
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_all_iff.mpr ha,ae_all_iff.mpr hb]
    with y hy ha' hb'
  have ht : LinearMap.trace ℝ (Model.X n) (H y).toLinearMap =
      ∑ i, ((ρ i).rnDeriv volume y).toReal := by
    rw [← Crossing.MetricOT.sum_form_trace b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha' i hy,real_inner_comm]
    rfl
  change (∑ i, (ρ i).rnDeriv volume y) =
    ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)
  rw [ht, ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hb' i).ne).symm

end Crossing.Contact
end
