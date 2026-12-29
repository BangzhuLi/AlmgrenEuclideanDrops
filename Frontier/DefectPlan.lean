module

public import Frontier.ApproxCoupling
public import Frontier.SmoothSequence
public import Frontier.MovingLimit

@[expose] public section

/-! Uniform error at equal volume for mollified data. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E : Set (Model.X n)} {G H : Model.X n → ℝ} {R : ℝ≥0} {P ε : ℝ}

open Crossing.Jacobian

/-- Only outputs from an actual transport at a single scale are recorded. -/
def DefectRealized (K E : Set (Model.X n)) (d : ℝ) : Prop :=
  ∃ (L : ℝ≥0) (u : Model.X n → Model.X n) (δ : ℝ),
    LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧ 0 < δ ∧ δ ≤ 1 ∧
    let p := slope (envelope K) u δ
    let β := fun x => (height (envelope K) δ x * W (p x))⁻¹
    ∃ (C R : ℝ≥0) (φ Φ ψ : Model.X n → ℝ)
      (V U : Model.X n → Model.X n →L[ℝ] Model.X n) (J : Model.X n → ℝ),
      TransportConclusion volume K E p φ Φ ψ V U C R ∧
      TransportDefect K E p Φ ψ V U β J ∧
      inverseLoss E ψ U + (∫ x in K, J x) = d

theorem defect_plan (hn : 1 ≤ n) (he : Bornology.IsBounded E)
    (hf : Model.finitePerimeter E) (hm : volume E = volume K)
    (hs : Model.stationary (fun x => a - H x) K a) (hh : ContDiff ℝ 2 H)
    (hK : K ⊆ closedBall 0 R) (hE : E ⊆ closedBall 0 R)
    (hp : (Model.perimeter K).toReal ≤ P)
    (hε : 0 < ε) (hH : ∀ x ∈ frontier K, |H x + g x - a| ≤ ε)
    (hG : ContDiff ℝ 2 G) (hc : ConvexOn ℝ univ G)
    (hg : ∀ x ∈ closedBall (0 : Model.X n) R, |G x - g x| ≤ ε) :
    ∃ (π : FiniteMeasure (Model.X n × Model.X n)) (d : ℝ), Model.coupling K E π ∧
      DefectRealized K E d ∧ (Model.perimeter K).toReal + d ≤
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
  have hl : Tendsto (fun t : ℝ => D * t^2) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.pow 2).const_mul D
  obtain ⟨δ,hδ,hsmall⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (hl.eventually (gt_mem_nhds hε))).exists
  obtain ⟨C,φ,Φ,ψ,V,U,J,π,ht,hd,hπ,_,_,hle⟩ := ha δ hδ.1
  refine ⟨⟨π,hπ.1⟩,inverseLoss E ψ U + (∫ x in K, J x),hπ,
    ⟨L,u,δ,hu,hf',hδ.1,hδ.2,C,R,φ,Φ,ψ,V,U,J,ht,hd,rfl⟩,?_⟩
  change _ ≤ (Model.perimeter E).toReal + (∫ z, Model.linearCost G z ∂π) + _
  change D * δ^2 < ε at hsmall
  linarith only [hle,hsmall,mul_le_mul_of_nonneg_right hp (show 0 ≤ (R : ℝ)*ε by positivity)]

end Crossing.Contact
end
