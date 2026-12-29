module

public import Frontier.InverseMargin
public import Frontier.TransportBounds

@[expose] public section

/-! Fatou with a fixed local perturbation, before removing the target cut. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {E A D : Set (Model.X n)} {y : Model.X n} {ε d B τ : ℝ}
open Crossing.Jacobian Crossing.Alex

theorem inverse_loss_controls_test (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    {L : ℝ≥0} (hg : ConvexOn ℝ univ g) (hl : LipschitzWith L g)
    {U : Model.X n → Model.X n →L[ℝ] Model.X n} (hu : ∀ᵐ z ∂volume, HessianAt g (U z) z)
    (hd : 0 < d) (hb : ∀ z ∈ ball y d, ‖gradient g z‖ ≤ B)
    {c : ℝ} (hc : 0 < c) (hm : ∀ w : Model.X n, ‖w‖ ≤ B → ‖normal w‖ + c ≤ 1)
    {Z : Model.X n → Model.X n} (hz : Model.test Z (ball y (d/2))) :
    c * (∫ z in E, traceDiv Z z) ≤ inverseLoss E g U := by
  obtain ⟨u,hs,hsb⟩ := local_gradient_sequence hg hl hd hb
  have hq j := smooth_gradient_C1 (hs.1 j).1
  have hi j := inverse_test_integral he hf (hq j)
    (Eventually.of_forall fun z => by
      obtain ⟨hs',hp⟩ := smooth_gradient_psd (hs.1 j).1 (hs.1 j).2.1 z
      exact ⟨hs',fun v => by rw [real_inner_comm]; exact hp v⟩)
  unfold inverseLoss
  rw [le_sub_comm]
  refine (integral_limit_le_of_nonneg (fun j => (hi j).1) (fun j => (hi j).2.1)
    (fun j => le_sub_iff_add_le.mpr
      (smooth_inverse_test_margin he hf (hq j) hc (fun z hz' => hm _ (hsb j z hz')) hz)) ?_).2.2
  filter_upwards [ae_restrict_of_ae hu] with z hz'
  have h := hs.2 z (U z) hz'
  exact ((inverseCost_continuous _).tendsto _).comp (h.1.prodMk_nhds h.2)


end Crossing.Contact
end
