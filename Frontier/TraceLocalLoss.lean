import Frontier.SmoothLiminfMargin
import Frontier.TracePlateau
import Frontier.CompactAgreement
import Frontier.PotentialMollCompact
import Frontier.TubeMoll

/-! Local inverse loss on the exact open domain. The cutoff is one on
the entire prescribed set. Approximation and the limiting inequalities
are constructed here from first- and second-order data. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {E Ω V U : Set (Model.X n)} {ψ : Model.X n → ℝ}
  {H : Model.X n → Model.X n →L[ℝ] Model.X n} {B : ℝ}
  {m : Measure (Model.X n)}

theorem TraceMeasureOn.local_inverse_loss [SFinite m]
    (ht : TraceMeasureOn Ω ψ m) (ho : IsOpen Ω) (hc : ConvexOn ℝ Ω ψ)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hΩ : ∀ᵐ y ∂volume.restrict E, y ∈ Ω) (hH : Measurable H)
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    (hfinite : ∀ A, IsOpen A → IsCompact (closure A) → closure A ⊆ Ω → m A < ⊤)
    (hdec : m = m.singularPart volume + (volume.restrict Ω).withDensity
      (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)))
    (hV : IsOpen V) (hkV : IsCompact (closure V))
    (hU : IsOpen U) (hVU : closure V ⊆ U) (hUΩ : U ⊆ Ω)
    (hB : 0 ≤ B)
    (hb : ∀ x ∈ U, ∀ w, (∀ z ∈ Ω, ψ x + inner ℝ w (z-x) ≤ ψ z) → ‖w‖ ≤ B) :
    (∫⁻ y in E, ENNReal.ofReal (inverseCost (gradient ψ y) (H y))) +
      ENNReal.ofReal ((W B ^ 3)⁻¹) *
        (m.singularPart volume (V ∩ volumeDensityOne E) +
        (1/2 : ℝ≥0∞) * m.singularPart volume (V ∩ reducedBoundary E)) +
      ENNReal.ofReal (1 - B / W B) * perimeterMeasure E V ≤ Model.perimeter E := by
  obtain ⟨A,ζ,hA,hkA,hAU,hi,hζ,hcζ,hz,hsζ,h1⟩ := local_trace_plateau hkV hU hVU
  obtain ⟨L,Φ,hl,hcΦ,hagree⟩ := compact_convex_agreement ho hc
  obtain ⟨k,hk,hs,hp,hm,hev⟩ :=
    exists_even_smooth_unit_kernel (volume : Measure (Model.X n))
  have hk₂ : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  let r := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have hrt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hr⟩
  have hbound := potentialMoll_gradient_compact_agreement hkA hU hAU hUΩ ho hc
    hagree hB hb hl hcΦ hk₂ hs hp hm hrt
  have hu i := smooth_potential_moll (hl i) (hcΦ i) hk₂ hs hp hm (hr i)
  have hupper := smooth_liminf_margin hn he hv (fun i => (hu i).1) (fun i => (hu i).2.1)
    hV hB (hbound.mono fun i hi' x hx => hi' x (subset_closure (hi (subset_closure hx))))
  refine le_trans (add_le_add ?_ le_rfl) hupper
  let T : (Model.X n →L[ℝ] Model.X n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ (Model.X n)).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have ha := T.continuous.measurable.comp hH
  have hAc := hAU.trans hUΩ
  refine ht.inverseCost_liminf (a := fun y => T (H y)) hA (subset_closure.trans hAc)
    (hfinite A hA hkA hAc)
    ((hagree _ hkA hAc).mono fun i h => h.mono subset_closure)
    hl hcΦ hk₂ hev hs hp hm hζ hcζ hz hsζ hrt hn he hv hΩ ha hdec
    (fun x hx => h1 x (subset_closure hx)) hr
    (hbound.mono fun i h x hx => h x (subset_closure (hsζ hx))) ?_
  filter_upwards [hΩ,hh] with y hy hd
  obtain ⟨h₁,h₂⟩ := potentialMoll_varying_compact_limit ho hagree hy hd hl hcΦ hk₂ hs hp hm hrt
  exact ⟨h₁,h₂,rfl⟩

end Crossing.Contact
end
