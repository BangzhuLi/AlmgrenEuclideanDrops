module

public import Frontier.CollarShift
public import Frontier.LipschitzInverse
public import Frontier.UniformSlope

@[expose] public section

/-! Actual inverse and integral data in the coordinates of a single translation. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K E V S : Set (Model.X n)}
  {p u T : Model.X n → Model.X n} {d : Model.X n → ℝ}
  {δ b B C M r ε : ℝ}
  {φ Φ ψ : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R : ℝ≥0}

theorem roof_inverse_extension (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hε : ε ∈ Ioc (0:ℝ) 1)
    (heq : p = slope (envelope K) u ε) :
    ∃ T : Model.X n → Model.X n,
      LipschitzWith (lipschitzExtensionConstant (Model.X n) *
        Real.toNNReal (Real.sqrt (1 + r^2))) T ∧ LeftInvOn T p K := by
  have hc : 0 < (Real.sqrt (1 + r^2))⁻¹ := by positivity
  have h := exists_strong_monotone_inverse (p := p) (S := K) hc
    (fun x hx y hy => by
      rw [heq]
      exact envelope_slope_strong hk hr hu hε.1 hε.2 hx hy)
  simpa only [inv_inv] using h

theorem aligned_collar_data (hk : Model.body K) (he : MeasurableSet E)
    (ht : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hT : Measurable T) (hinv : LeftInvOn T p K)
    (hv : MeasurableSet V) (hvb : Bornology.IsBounded V)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (hbd : ∀ᵐ x ∂volume.restrict K, |d x| ≤ B)
    (hpos : ∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x)
    (hw : WeightedDisplacementTest K (gradient Φ ∘ p) d δ C) (t a : Model.X n)
    (hc : ∀ᵐ x ∂volume.restrict K, x ∈ S → gradient Φ (p x) + -t ∈ V)
    (hm : (∫ y in V ∩ ((fun z => z + -t) '' E),
      ‖y - T (gradient ψ (y+t)) - a‖ ^ 2) ≤ M * δ) :
    HasAlignedCollarData K (gradient Φ ∘ p) δ b B C M := by
  let X := fun y => T (gradient ψ (y+t))
  let Y := fun x => gradient Φ (p x) + -t
  let F := (fun z => z + -t) '' E
  have hy := (transport_backward_support hk.1.measurableSet ht).1
  have hp : (volume.restrict K).map Y = volume.restrict F := by
    have hq : Measurable (fun z => z + -t) := measurable_id.add_const _
    exact (AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hy).symm.trans
      (by rw [ht.push]; exact volume_restrict_translation he _)
  have hi : ∀ᵐ x ∂volume.restrict K, X (Y x) = x := by
    filter_upwards [ae_restrict_mem hk.1.measurableSet, ht.identities] with x hx hj
    unfold X Y
    rw [add_assoc,neg_add_cancel,add_zero,hj.1,hinv hx]
  have hX : Measurable X := hT.comp ((gradient_measurable ψ).comp (measurable_id.add_const t))
  have hY : AEMeasurable Y (volume.restrict K) := hy.add aemeasurable_const
  refine ⟨-t,a,X,F,V,S,d,hv,hp,hi,hc,hd,hbd,hpos,hw.translate (-t),?_,hm⟩
  exact collar_local_square_integrable hk.1 hv hvb hY hp hX hi a

end Crossing.Contact
end
