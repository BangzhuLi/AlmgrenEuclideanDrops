module

public import Frontier.SmoothGradient
public import Frontier.Model
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- A supporting plane at x lies strictly below a strictly convex function
at each other point. This uses no differentiability away from x. -/
theorem strict_support_remainder (hc : StrictConvexOn ℝ univ g)
    {x y : Model.X n} (hx : DifferentiableAt ℝ g x) (hne : x ≠ y) :
    0 < g y - g x - Model.linearCost g (x,y) := by
  let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have h₀ : g z < (1/2 : ℝ) * g x + (1/2 : ℝ) * g y :=
    hc.2 (mem_univ x) (mem_univ y) hne (by norm_num) (by norm_num) (by norm_num)
  have h₁ : g x + inner ℝ (gradient g x) (z-x) ≤ g z :=
    OAI.WeakMTWTransport.ConvexProximal.gradient_subgradient hc.convexOn hx.hasFDerivAt z (mem_univ _)
  have he : z - x = (1/2 : ℝ) • (y - x) := by
    unfold z
    module
  rw [he,real_inner_smul_right] at h₁
  change 0 < g y - g x - inner ℝ (gradient g x) (y - x)
  linarith only [h₀, h₁]

/-- Diagonal couplings identify their two marginal sets up to null sets. -/
theorem sets_ae_eq_of_diagonal (hk : MeasurableSet K) (he : MeasurableSet E)
    (hπ : Model.coupling K E π) (hd : ∀ᵐ z ∂π, z.1 = z.2) : E =ᵐ[volume] K := by
  have hm : volume.restrict K = volume.restrict E :=
    hπ.2.1.symm.trans ((Measure.map_congr (show Prod.fst =ᵐ[π] Prod.snd from hd)).trans hπ.2.2)
  have hn : ∀ᵐ x ∂volume.restrict E, x ∈ K := hm ▸ ae_restrict_mem hk
  have hn' : ∀ᵐ x ∂volume.restrict K, x ∈ E := hm.symm ▸ ae_restrict_mem he
  filter_upwards [(ae_restrict_iff' he).mp hn, (ae_restrict_iff' hk).mp hn'] with x hx hy
  exact propext ⟨hx,hy⟩

end Crossing.Contact
end
