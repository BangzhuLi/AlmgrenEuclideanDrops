import Frontier.ZeroScalePair
import Frontier.MomentDeficit

/-! The true zero-scale inverse deficit for an arbitrary cyclic plan.
No potential, Hessian, differential matrix, or work inequality is input. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis
variable {n : ℕ} {a : ℝ} {N : Model.X n → Model.X n} {K E : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {g : Model.X n → ℝ}


theorem zero_scale_deficit_of_plan (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hE : IntegrableOn id E volume)
    {π : Measure (Model.X n × Model.X n)} {Γ : Set (Model.X n × Model.X n)}
    (h₁ : π.map Prod.fst = (volume.restrict K).map (slope (envelope K) u 0))
    (h₂ : π.map Prod.snd = volume.restrict E)
    (hcy : Crossing.Cycles.Cyclic Γ) (hπ : ∀ᵐ w ∂π, w ∈ Γ) :
    let p := slope (envelope K) u 0
    let b := fun x => (radius (envelope K) u x)⁻¹
    ∃ φ H U, ZeroScalePair K E p φ H U ∧
      (∀ᵐ w ∂π, gradient φ w.1 = w.2) ∧
      IntegrableOn (weightedInverseTrace p H b) K volume ∧
      0 ≤ inverseLoss E (dualValue φ) U ∧ 0 ≤ (∫ x in K, weightedInverseTrace p H b x) ∧
      0 ≤ reducedInverseDeficit K E p (dualValue φ) H U b ∧
      reducedInverseDeficit K E p (dualValue φ) H U b ≤ graphDeficit g K E (gradient φ ∘ p) := by
  intro p b
  obtain ⟨φ,H,U,h,_,hgraph⟩ := zero_scale_pair_of_plan hn hk hu hl hc he.1 h₁ h₂ hcy hπ
  exact ⟨φ,H,U,h,hgraph,zero_scale_paired_deficit_of_moment hn hk hu hl hc hN ho hlaw hg hg'
    he hv h.convex hE h.inverse_hessian h.forward_field h.forward_hessian h.push h.left⟩

end Crossing.Contact
end
