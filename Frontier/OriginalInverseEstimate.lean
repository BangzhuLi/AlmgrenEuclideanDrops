import Frontier.InverseNonnegative
import Frontier.SupportOpen
import Frontier.OriginalTrace

/-! Paper I, Lemma 4.2. This predicate records conclusions only.
The slope bound is taken over the whole effective dual domain.
All open test regions share the trace of the original inverse map. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian Crossing.Cycles
variable {n : ℕ} {K E : Set (Model.X n)} {φ : Model.X n → ℝ}
  {H U A : Model.X n → Model.X n →L[ℝ] Model.X n} {p : Model.X n → Model.X n}
  {m : Measure (Model.X n)}

def LocalInverseEstimate (E Ω : Set (Model.X n)) (φ : Model.X n → ℝ)
    (U : Model.X n → Model.X n →L[ℝ] Model.X n) (m : Measure (Model.X n)) : Prop :=
  IntegrableOn (fun y => inverseCost (gradient (dualValue φ) y) (U y)) E volume ∧
  0 ≤ inverseLoss E (dualValue φ) U ∧
  ∀ (V D : Set (Model.X n)) (B : ℝ),
    IsOpen V → IsCompact (closure V) → IsOpen D → closure V ⊆ D → D ⊆ Ω →
    0 ≤ B → (∀ x ∈ D, ∀ w, (∀ z ∈ dualDomain φ,
      dualValue φ x + inner ℝ w (z-x) ≤ dualValue φ z) → ‖w‖ ≤ B) →
    m.singularPart volume (V ∩ volumeDensityOne E) < ⊤ ∧
    m.singularPart volume (V ∩ reducedBoundary E) < ⊤ ∧
    perimeterMeasure E V < ⊤ ∧
    (1 - B / W B) * (perimeterMeasure E).real V +
      (W B ^ 3)⁻¹ * ((m.singularPart volume).real (V ∩ volumeDensityOne E) +
        1/2 * (m.singularPart volume).real (V ∩ reducedBoundary E)) ≤
          inverseLoss E (dualValue φ) U

theorem ZeroScalePair.local_inverse_estimate (h : ZeroScalePair K E p φ H U)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) [SFinite m]
    (hA : Measurable A) (heq : EqOn A U E) :
    let Ω := interior (convexHull ℝ (volume.restrict E).support)
    TraceMeasureOn Ω (dualValue φ) m →
    (∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ Ω → m W < ⊤) →
    m = m.singularPart volume + (volume.restrict Ω).withDensity
      (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (A y).toLinearMap)) →
    LocalInverseEstimate E Ω φ U m := by
  intro Ω ht hfin hdec
  obtain ⟨hΩ,hsub,hc⟩ := h.support_hull
  have ho : IsOpen Ω := isOpen_interior
  have hh : ∀ᵐ y ∂volume.restrict E, HessianAt (dualValue φ) (A y) y := by
    filter_upwards [h.inverse_hessian,ae_restrict_mem he.1] with y hy hy'
    rwa [heq hy']
  have heq' : EqOn (fun y => inverseCost (gradient (dualValue φ) y) (A y))
      (fun y => inverseCost (gradient (dualValue φ) y) (U y)) E :=
    fun y hy => congrArg _ (heq hy)
  have heq'' : inverseLoss E (dualValue φ) A = inverseLoss E (dualValue φ) U := by
    unfold inverseLoss
    rw [setIntegral_congr_fun he.1 heq']
  obtain ⟨hi,hnn⟩ := ht.inverse_integrable_nonneg ho hc hn he hv hΩ hA hh hfin hdec
  refine ⟨hi.congr_fun heq' he.1,heq'' ▸ hnn,?_⟩
  intro V D B hV hK hD hVD hDΩ hB hb
  rw [← heq'']
  exact (ht.local_inverse_loss_real ho hc hn he hv hΩ hA hh hfin hdec hV hK
    hD hVD hDΩ hB (fun x hx w hw => hb x hx w
      ((support_on_open_iff (dualValue_convex φ) ho (hsub.trans interior_subset)
        (hDΩ hx)).mp hw))).2

end Crossing.Contact
end
