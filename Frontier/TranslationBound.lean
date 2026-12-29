module

public import Frontier.BregmanIntegral
public import Frontier.MaxCoupling
public import Frontier.SmoothGradient

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- The unnormalized linear cost is integrable for *every* coupling of the
bounded marginals. This prevents relying on the default integral at a bad plan. -/
theorem coupling_linear_integrable (hk : IsCompact K) (hb : Bornology.IsBounded E)
    (he : MeasurableSet E) (hg : ContDiff ℝ 2 g) (hπ : Model.coupling K E π) :
    Integrable (Model.linearCost g) π := by
  have hC : Continuous (Model.linearCost g) :=
    ((smooth_gradient_C1 hg).continuous.comp continuous_fst).inner
      (continuous_snd.sub continuous_fst)
  obtain ⟨C,hB⟩ := (hk.prod hb.isCompact_closure).exists_bound_of_continuousOn
    hC.continuousOn
  let _ : IsFiniteMeasure π := hπ.1
  apply (integrable_const C).mono' hC.aestronglyMeasurable
  filter_upwards [coupling_ae_product hk.measurableSet he hπ] with z hz
  exact hB z ⟨hz.1,subset_closure hz.2⟩

/-- On translated targets, testing the supporting plane at y − u gives a
uniform upper bound on every coupling, whether induced by a map or not. -/
theorem linearCost_shift_le (hc : ConvexOn ℝ univ g) (hπ : Model.coupling K E π)
    (hl : Integrable (Model.linearCost g) π) (hi : IntegrableOn g K)
    (u : Model.X n) (hu : IntegrableOn (fun x => inner ℝ (gradient g x) u) K)
    (ht : (volume.restrict K).map (fun x => x + u) = volume.restrict E) :
    (∫ z, Model.linearCost g z ∂π) ≤ ∫ x in K, inner ℝ (gradient g x) u := by
  have hm : π.map (fun z => z.2 - u) = volume.restrict K := by
    change π.map ((fun y => y - u) ∘ Prod.snd) = _
    have hsub : Measurable (fun y : Model.X n => y - u) := measurable_id.sub_const u
    have hadd : Measurable (fun y : Model.X n => y + u) := measurable_id.add_const u
    rw [← Measure.map_map hsub measurable_snd, hπ.2.2, ← ht,
      Measure.map_map hsub hadd]
    simp [Function.comp_def]
  obtain ⟨hj,hy⟩ := lift_marginal_integral (measurable_snd.sub_const u) hm hi
  obtain ⟨hk,hx⟩ := lift_marginal_integral measurable_fst hπ.2.1 hi
  obtain ⟨hv,hv'⟩ := lift_marginal_integral measurable_fst hπ.2.1 hu
  have hd : Integrable (fun z => g (z.2 - u) - g z.1) π := hj.sub hk
  calc
    _ ≤ ∫ z, g (z.2 - u) - g z.1 + inner ℝ (gradient g z.1) u ∂π := by
      apply integral_mono_ae hl (hd.add hv)
      filter_upwards [coupling_differentiable_ae hc hπ] with z hz
      have hs : g z.1 + inner ℝ (gradient g z.1) (z.2 - u - z.1) ≤ g (z.2 - u) :=
        OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hc hz.hasFDerivAt
          (z.2 - u) (mem_univ _)
      change inner ℝ (gradient g z.1) (z.2 - z.1) ≤
        g (z.2 - u) - g z.1 + inner ℝ (gradient g z.1) u
      rw [sub_right_comm,inner_sub_right] at hs
      linarith only [hs]
    _ = _ := by rw [integral_add hd hv,integral_sub hj hk, hy, hx, hv', sub_self, zero_add]

end Crossing.Contact
end
