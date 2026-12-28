import Frontier.ConvexDensity
import Frontier.OpenBorelHessian
import OAI.Analysis.BiholderTransport.Contact.Subgradient

/-! Local representatives of the directional Hessian. Only the gradient in the
support of a test matters. No finite extension value outside the convex
domain is used in the statement. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ : Model.X n → ℝ} {S V : Set (Model.X n)}
    {μ : Measure (Model.X n)} {v : Model.X n}

theorem DirectionalMeasureOn.localize_gradient
    (h : DirectionalMeasureOn univ (gradient φ) v v μ)
    (ho : IsOpen V) (he : EqOn ψ φ V) :
    DirectionalMeasureOn V (gradient ψ) v v μ := by
  intro f hf hc hV
  have e : (fun y => fderiv ℝ f y v * inner ℝ (gradient ψ y) v) =
      (fun y => fderiv ℝ f y v * inner ℝ (gradient φ y) v) := by
    funext y
    by_cases hy : y ∈ tsupport f
    · have he' : ψ =ᶠ[𝓝 y] φ := by
        filter_upwards [ho.mem_nhds (hV hy)] with z hz
        exact he hz
      have hg : gradient ψ y = gradient φ y := by
        unfold gradient
        rw [he'.fderiv_eq]
      rw [hg]
    rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply, zero_mul, zero_mul]
  rw [e]
  exact h f hf hc (subset_univ _)

/-- Each interior point has one neighborhood valid for all directions.
The representing measures are used only inside that neighborhood. -/
theorem convex_directional_local (hc : ConvexOn ℝ S ψ)
    {x : Model.X n} (hx : x ∈ interior S) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ interior S ∧
      ∀ v : Model.X n, ∃ μ : Measure (Model.X n), μ.Regular ∧
        DirectionalMeasureOn (ball x r) (gradient ψ) v v μ := by
  obtain ⟨L,T,hT,hl⟩ := hc.locallyLipschitzOn_interior hx
  rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hx)] at hT
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hT (isOpen_interior.mem_nhds hx))
  have hi : ball x r ⊆ interior S := hs.trans inter_subset_right
  obtain ⟨φ,hφ,hd,he⟩ := convex_lipschitz_extension
    (hc.subset (hi.trans interior_subset) (convex_ball x r))
    (hl.mono (hs.trans inter_subset_left)) ⟨x,mem_ball_self hr⟩
  refine ⟨r,hr,hi,?_⟩
  intro v
  obtain ⟨μ,hμ,hm⟩ := convex_directional_measure hd hφ v
  exact ⟨μ,hμ,hm.localize_gradient isOpen_ball he⟩

end Crossing.Contact
end
