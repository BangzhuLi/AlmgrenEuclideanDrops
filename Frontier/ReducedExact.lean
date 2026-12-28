import Frontier.CylinderTest
import Frontier.IdentifySurface
import Frontier.CylinderSandwich

/-! Exact perimeter density at each reduced point, including dimension one. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n}

set_option maxHeartbeats 600000 in
theorem perimeter_ball_limit (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) :
    Tendsto (fun r : ℝ => (perimeterMeasure E).real (closedBall x r) / r^(n-1))
      (𝓝[>] 0) (𝓝 (volume.real (closedBall (0 : Model.X (n-1)) 1))) := by
  let v := outerNormal E x
  have hu : ‖v‖ = 1 := (reduced_normal_limit hx).1
  let μ := perimeterMeasure E
  let : IsFiniteMeasure μ :=
    ⟨(isPerimeterNormal_outerNormal hn he hv).localMass.total.trans_lt he.2⟩
  let W := volume.real (closedBall (0 : Model.X (n-1)) 1)
  have hvol (s : ℝ) (hs : 0 ≤ s) :
      volume.real (closedBall (0 : tangentSpace v) s) = s^(n-1) * W := by
    rw [tangent_closedBall_volume hu,Measure.addHaar_real_closedBall' volume _ hs]
    simp [W,Model.X]
  have hF {f : tangentSpace v → ℝ} {ψ : ℝ → ℝ} (g : GoodCylinder hu f ψ)
      (r : ℝ) (hr : 0 < r) : Integrable (cylinderCutoff hu x r f ψ) μ :=
    (cylinderCutoff_contDiff hu x r g.hf g.hψ).continuous.integrable_of_hasCompactSupport
      (cylinderCutoff_compact hu x hr.ne' g.hfc g.hψc)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1/4 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds)
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi (r : ℝ) : Integrable ((closedBall x r).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator measurableSet_closedBall
  have hi' (r : ℝ) : (∫ y, (closedBall x r).indicator (fun _ => (1:ℝ)) y ∂μ) =
      μ.real (closedBall x r) := by rw [integral_indicator measurableSet_closedBall];simp
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hl : Tendsto (fun δ : ℝ => (1-2*δ)^(n-1)*W) (𝓝[>] 0) (𝓝 W) := by
      simpa using ((((hδ.const_mul 2).const_sub 1).pow (n-1)).mul_const W)
    obtain ⟨δ,⟨hd,hq⟩,hd'⟩ := (hsmall.and (hl.eventually_const_lt hb)).exists
    obtain ⟨f,ψ,g,hg,hcut⟩ := exists_lower_cylinder hu hd hq
    rw [hvol _ (by linarith)] at hg
    have ht := (reduced_cylinder_limit hn he hv hx g).eventually_const_lt (hd'.trans_le hg)
    filter_upwards [self_mem_nhdsWithin,ht] with r hr hs
    change 0 < r at hr
    apply hs.trans_le
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (integral_mono (hF g r hr) (hi r) (hcut x hr)).trans_eq (hi' r)
  · intro b hb
    have hl : Tendsto (fun δ : ℝ => (1+δ)^(n-1)*W) (𝓝[>] 0) (𝓝 W) := by
      simpa using (((hδ.const_add 1).pow (n-1)).mul_const W)
    obtain ⟨δ,⟨hd,hq⟩,hd'⟩ := (hsmall.and (hl.eventually_lt_const hb)).exists
    obtain ⟨f,ψ,g,hg,hcut⟩ := exists_upper_cylinder hu hd hq
    rw [hvol _ (by linarith)] at hg
    have ht := (reduced_cylinder_limit hn he hv hx g).eventually_lt_const (hg.trans_lt hd')
    filter_upwards [self_mem_nhdsWithin,ht] with r hr hs
    change 0 < r at hr
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (pow_pos hr _).le) hs
    exact (hi' r).symm.trans_le (integral_mono (hi r) (hF g r hr) (hcut x hr))

theorem reduced_exact (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    (indicatorGradient E).variation = reducedSurface E :=
  reduced_surface_of_ball_limit hn he hv fun _ hx => perimeter_ball_limit hn he hv hx

theorem perimeter_eq_reducedSurface (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    perimeterMeasure E = reducedSurface E :=
  (indicatorGradient_variation hn he hv).symm.trans (reduced_exact hn he hv)

end Crossing.Contact
end
