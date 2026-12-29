module

public import Frontier.ConvexEuler
public import Frontier.UniformSupport

@[expose] public section

/-! Pull the ambient surface equation back to *every* graph chart, with
Lebesgue measure on its tangent space. The exceptional set need not be Borel. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {D A B : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {W V : Model.X n → Model.X n}
variable {σ : Measure (Model.X n)} {c : ℝ}
open scoped Pointwise

open MeasureTheory.Measure
variable {g : Model.X n → ℝ} {v m : ℝ}

/-- Reverse transfer using the Lipschitz left inverse, without a graph
Jacobian. Works for arbitrary predicates. -/
theorem rolling_chart_ae (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    {Q : Model.X n → Prop}
    (ha : ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K), Q x) :
    ∀ᵐ z ∂volume.restrict (ball (0 : tangentSpace u) (r/4)), Q (chartSurface K p u z) := by
  let S := {x | ¬ (x ∈ frontier K → Q x)}
  let d : ℝ := (n-1:ℕ)
  have hz : hausdorffMeasure d S = 0 :=
    ae_iff.mp ((ae_restrict_iff' isClosed_frontier.measurableSet).mp ha)
  let F := fun x => chartCoordinate hp.2.1 (x-p)
  have hF : LipschitzWith 1 F := chart_projection_nonexpansive p hp.2.1
  have hi := hF.hausdorffMeasure_image_le (d := d) (by unfold d; positivity) S
  rw [hz,mul_zero] at hi
  have hv : volume (F '' S) = 0 := by
    obtain ⟨a,_,he⟩ := tangent_measure n
    rw [he u hp.2.1,Measure.smul_apply,nonpos_iff_eq_zero.mp hi,smul_zero]
  have hb := (chartSurface_local hn hk hs hp hr).1
  apply (ae_restrict_iff' measurableSet_ball).mpr
  apply ae_iff.mpr
  refine measure_mono_null ?_ hv
  intro z hz'
  change ¬ (z ∈ ball (0 : tangentSpace u) (r/4) → Q (chartSurface K p u z)) at hz'
  obtain ⟨hz',hbad⟩ := not_imp.mp hz'
  exact ⟨_,fun h => hbad (h (hb z hz')),chartCoordinate_surface hp z⟩

theorem convex_min_euler_in_charts (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧
      ∀ p u, Outer K p u →
        ∀ᵐ z ∂volume.restrict (ball (0 : tangentSpace u) (r/4)),
          let x := chartSurface K p u z
          let N := gradient (signedSupport K)
          DifferentiableAt ℝ N x ∧ Outer K x (N x) ∧
            LinearMap.trace ℝ (Model.X n) ((fderiv ℝ N x).toLinearMap * P (N x)) +
              g x = surfacePressure K g := by
  obtain ⟨r,hr,hs,_⟩ := convex_min_regular hn hv hg hm
  refine ⟨r,hr,hs,?_⟩
  intro p u hp
  apply rolling_chart_ae hn hm.1 hr hs hp
    (Q := fun x => let N := gradient (signedSupport K)
                   DifferentiableAt ℝ N x ∧ Outer K x (N x) ∧
                    LinearMap.trace ℝ (Model.X n) ((fderiv ℝ N x).toLinearMap * P (N x)) +
                      g x = surfacePressure K g)
  filter_upwards [signedTrace_ae hn hm.1 hr hs,convex_min_prescribed_ae hn hv hg hm]
    with x hx he
  exact ⟨hx.1,hx.2.1,(congrArg (fun s => s + g x) hx.2.2.1).trans he⟩

end Crossing.Contact
end
