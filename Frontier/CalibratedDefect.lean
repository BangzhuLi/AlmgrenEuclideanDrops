module

public import Frontier.DefectPlan

@[expose] public section

/-! A graph chosen after the support Lipschitz constant is known.
The scale and its regularization cost can be made small simultaneously.
The weaker L29 realization forgets the two extra inequalities. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {g G H : Model.X n → ℝ}
  {R : ℝ≥0} {a d P ε τ : ℝ}

/-- The actual graph, with all constants and both sides of transport tied
to the same potentials. No bound is imposed on the target's diameter
across different realizations. -/
structure CalibratedGraph (K E : Set (Model.X n)) (d τ : ℝ) where
  L : ℝ≥0
  u : Model.X n → Model.X n
  δ : ℝ
  lip : LipschitzOnWith L u K
  supports : Supports (envelope K) u K
  positive : 0 < δ
  unit : δ ≤ 1
  scale : δ ≤ τ
  cost : (L : ℝ) * δ^2 ≤ τ
  C : ℝ≥0
  R : ℝ≥0
  φ : Model.X n → ℝ
  Φ : Model.X n → ℝ
  ψ : Model.X n → ℝ
  V : Model.X n → Model.X n →L[ℝ] Model.X n
  U : Model.X n → Model.X n →L[ℝ] Model.X n
  J : Model.X n → ℝ
  transport : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ V U C R
  defect : TransportDefect K E (slope (envelope K) u δ) Φ ψ V U
    (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J
  total : inverseLoss E ψ U + (∫ x in K, J x) = d

theorem CalibratedGraph.realized (w : CalibratedGraph K E d τ) :
    DefectRealized K E d :=
  ⟨w.L,w.u,w.δ,w.lip,w.supports,w.positive,w.unit,w.C,w.R,w.φ,w.Φ,w.ψ,w.V,w.U,w.J,
    w.transport,w.defect,w.total⟩

/-- Strengthen the single-scale choice in L29 defect_plan without altering
its perimeter or cost bound. -/
theorem calibrated_defect_plan (hτ : 0 < τ) (hn : 1 ≤ n) (he : Bornology.IsBounded E)
    (hf : Model.finitePerimeter E) (hm : volume E = volume K)
    (hs : Model.stationary (fun x => a - H x) K a) (hh : ContDiff ℝ 2 H)
    (hK : K ⊆ closedBall 0 R) (hE : E ⊆ closedBall 0 R)
    (hp : (Model.perimeter K).toReal ≤ P)
    (hε : 0 < ε) (hH : ∀ x ∈ frontier K, |H x + g x - a| ≤ ε)
    (hG : ContDiff ℝ 2 G) (hc : ConvexOn ℝ univ G)
    (hg : ∀ x ∈ closedBall (0 : Model.X n) R, |G x - g x| ≤ ε) :
    ∃ (π : FiniteMeasure (Model.X n × Model.X n)) (d : ℝ), Model.coupling K E π ∧
      Nonempty (CalibratedGraph K E d τ) ∧ (Model.perimeter K).toReal + d ≤
        (Model.perimeter E).toReal + (∫ z, Model.linearCost G z ∂π.toMeasure) +
          (1 + 8*P*(R:ℝ))*ε := by
  have hη : ∀ x ∈ frontier K, |H x + G x - a| ≤ 2*ε := by
    intro x hx
    have hx' := hs.1.1.isClosed.frontier_subset hx
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hH x hx)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hg x (hK hx'))
    exact abs_le.mpr ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄]⟩
  have hT : ∀ x ∈ K, ‖x‖ ≤ R := fun _ hx => mem_closedBall_zero_iff.mp (hK hx)
  have hR : ∀ x ∈ E, ‖x‖ ≤ R := fun _ hx => mem_closedBall_zero_iff.mp (hE hx)
  obtain ⟨D,L,u,hu,hf',ha⟩ := approx_stationary_defect hn hs hh hG
    (hc.subset (subset_univ _) hs.1.2.1) (by positivity) hη hT hR he hf hm
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl (c : ℝ) : Tendsto (fun t : ℝ => c * t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.pow 2).const_mul c
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 1 ∧ t ≤ τ ∧
      (L : ℝ) * t^2 ≤ τ ∧ D * t^2 < ε := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), hid.eventually (ge_mem_nhds hτ),
      (hl L).eventually (ge_mem_nhds hτ), (hl D).eventually (gt_mem_nhds hε)]
      with t ht h₁ h₂ h₃
    exact ⟨ht,h₁,h₂,h₃⟩
  obtain ⟨δ,hδ,hscale,hcost,hsmall⟩ := hgood.exists
  obtain ⟨C,φ,Φ,ψ,V,U,J,π,ht,hd,hπ,_,_,hle⟩ := ha δ hδ.1
  refine ⟨⟨π,hπ.1⟩,inverseLoss E ψ U + (∫ x in K, J x),hπ,
    ⟨⟨L,u,δ,hu,hf',hδ.1,hδ.2,hscale,hcost,C,R,φ,Φ,ψ,V,U,J,ht,hd,rfl⟩⟩,?_⟩
  change _ ≤ (Model.perimeter E).toReal + (∫ z, Model.linearCost G z ∂π) + _
  linarith only [hle,hsmall,mul_le_mul_of_nonneg_right hp (show 0 ≤ (R : ℝ)*ε by positivity)]

end Crossing.Contact
end
