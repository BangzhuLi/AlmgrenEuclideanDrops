import Frontier.TraceOn

/-! The trace is represented by a scalar distribution independent of the
choice of orthonormal basis. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

def TraceMeasureOn (V : Set (Model.X n)) (ψ : Model.X n → ℝ)
    (m : Measure (Model.X n)) : Prop :=
  ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ V →
    Integrable (fun y => inner ℝ (gradient f y) (gradient ψ y)) volume ∧
    (∫ y, f y ∂m) = -∫ y, inner ℝ (gradient f y) (gradient ψ y)

theorem trace_measure_frame {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Model.X n))
    (ρ : ι → Measure (Model.X n)) [∀ i, IsLocallyFiniteMeasure (ρ i)]
    (hm : ∀ i, DirectionalMeasureOn V (gradient ψ) (b i) (b i) (ρ i)) :
    TraceMeasureOn V ψ (∑ i, ρ i) := by
  intro f hf hc hs
  have h i := hm i f hf hc hs
  have he : (fun y => inner ℝ (gradient f y) (gradient ψ y)) =
    fun y => ∑ i, fderiv ℝ f y (b i) * inner ℝ (gradient ψ y) (b i) := by
    funext y
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_gradient_left,real_inner_comm (b i)]
  rw [he,integral_finsetSum_measure (fun i _ =>
    hf.continuous.integrable_of_hasCompactSupport hc),
    integral_finsetSum _ (fun i _ => (h i).1),← Finset.sum_neg_distrib]
  exact ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    Finset.sum_congr rfl fun i _ => (h i).2⟩

theorem convex_trace_split {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hc : ConvexOn ℝ S ψ) (ho : IsOpen V) (hk : IsCompact (closure V))
    (hi : closure V ⊆ interior S)
    (hh : ∀ᵐ y ∂volume.restrict V, HessianAt ψ (H y) y) :
    ∃ m : Measure (Model.X n), IsLocallyFiniteMeasure m ∧ TraceMeasureOn V ψ m ∧
      m.singularPart volume ⟂ₘ volume ∧
      m.restrict V = (m.singularPart volume).restrict V + (volume.restrict V).withDensity
        (fun y => ENNReal.ofReal (LinearMap.trace ℝ (Model.X n) (H y).toLinearMap)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose ρ hρ hm using fun i => convex_directional_on hc ho hk hi (b i)
  let inst (i : Fin n) : (ρ i).Regular := hρ i
  have hu : IsFiniteMeasureOnCompacts (∑ i, ρ i) := by
    constructor
    intro K hK
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => hK.measure_lt_top
  exact ⟨_,inferInstance,trace_measure_frame b ρ hm,
    directional_trace_on hc ho (subset_closure.trans hi) hh b ρ hm⟩

end Crossing.Contact
end
