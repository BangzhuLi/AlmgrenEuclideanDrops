import Frontier.OriginalExteriorMoment
import Frontier.OriginalLayerSupply
import Frontier.BilateralBoundary

/-! A simultaneous bound at every translation, on each original graph.
The control is the displacement at that same translation plus the
reduced inverse deficit. Constants precede the choice of body and target. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {R : ℝ}

theorem original_outer_size (hn : 1 ≤ n) (hk : Model.body K)
    (hK : K ⊆ closedBall (0 : Model.X n) R) {p : Model.X n} (hp : p ∈ K)
    (x : Model.X n) (hx : signedSupport K x ≤ 1) : ‖x-p‖ ≤ 2*R+1 := by
  have h₁ (y) (hy : y ∈ K) : ‖y-p‖ ≤ 2*R := by
    have h := norm_sub_le y p
    linarith only [h,mem_closedBall_zero_iff.mp (hK hp),mem_closedBall_zero_iff.mp (hK hy)]
  rcases le_total (signedSupport K x) 0 with hi|he
  · linarith only [h₁ x ((signedSupport_nonpos_iff hn hk).mp hi)]
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  let y := x - signedSupport K x • u
  have hd : ‖x-y‖ ≤ 1 := by
    unfold y
    rw [sub_sub_cancel,norm_smul_of_nonneg he,hu.1,mul_one]
    exact hx
  exact (norm_sub_le_norm_sub_add_norm_sub x y p).trans
    (by linarith only [hd,h₁ y (signedMax_outer hk hu).1])

theorem original_outer_family (hn : 1 ≤ n) {r c : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hc : 0 < c) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {K E : Set (Model.X n)} {g φ : Model.X n → ℝ} {a : ℝ}
        {u : Model.X n → Model.X n} {L₀ : ℝ≥0} {x : Model.X n}
        {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {μ : Measure (Model.X n)},
        StationaryGeometry g K a → ConvexOn ℝ K g → (∀ y ∈ K, a - g y ≤ M) →
        Supports (envelope K) u K → LipschitzOnWith L₀ u K →
        closedBall x r ⊆ K → InnerSpheres K r → K ⊆ closedBall (0 : Model.X n) R →
        QuadraticSupport K c →
        Model.finitePerimeter E → volume E ≠ ⊤ →
        ZeroScalePair K E (slope (envelope K) u 0) φ H U →
        OriginalDeficit g K E u φ H U → IsPerimeterMeasure E μ →
        ∀ t : Model.X n,
          let p := slope (envelope K) u 0
          let Y := gradient φ ∘ p
          let d := reducedInverseDeficit K E p (dualValue φ) H U
            (fun z => (radius (envelope K) u z)⁻¹)
          let e := ∫ z in K, min 1 (‖Y z-z-t‖^2)
          e + (∫ y, (min 1 |signedSupport K (y-t)|)^2 ∂μ) +
            (∫ y in E, outerHeight K t y) ≤ L * (e + d) := by
  obtain ⟨A,B,hA,hB,hw⟩ := exists_layerCutoff hn hr
  let D := 8 * liftedScale (W (1/(2*c))) R r
  let F := originalLayerFactor (max A (16*D)) B M r c
  let G := 2 / (r/(2*R+1))^2
  let J := (2*(4*B+1))^2
  have hG : 0 ≤ G := by unfold G; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨2 + (1+G) * J * |F|,by positivity,?_⟩
  intro K E g φ a u L₀ x H U μ h hg hm hu hl hb hroll hK hch he hv ht hd hμ t p Y d e
  obtain ⟨P⟩ := hw K h.1 hroll t
  obtain ⟨w,hwτ⟩ := P.original_witness hn h.1 hr hroll hR hK hc hch hu hl
  have hp := original_layer_budget hn h hg hm hu hl hr hb hc hch he hv ht hd hμ
    (hA.le.trans (le_max_left _ _)) hB.le w
  change (∫ y, w.τ y ^ 2 ∂μ) ≤ F * (e+d) at hp
  rw [hwτ] at hp
  let : IsFiniteMeasure μ := ⟨hμ.total.trans_lt he.2⟩
  obtain ⟨h₁,h₂⟩ := P.boundary_sq hn h.1 hB.le μ
  have hs := signedSupport_inball hn h.1 hr hb
  have hcut := original_outer_size hn h.1 hK (hb (mem_closedBall_self hr.le))
  have h₃ := original_exterior_moment hn h.1 hs hr (by positivity : 0 < 2*R+1)
    hcut he hv t hμ
  have hpy := (interior_slope_geometry hn h.1 hu hl).2.1
  have hy : AEMeasurable Y (volume.restrict K) :=
    (gradient_measurable _).comp_aemeasurable hpy
  have h₄ := outerHeight_sq_le_trunc hn h.1 hv hy ht.push t
  have hd₀ : 0 ≤ d := hd.2.2.2.1
  have he₀ : 0 ≤ e := integral_nonneg fun z => le_min zero_le_one (sq_nonneg _)
  have h₅ := hp.trans (mul_le_mul_of_nonneg_right (le_abs_self F) (add_nonneg he₀ hd₀))
  have h₆ := h₂.trans (mul_le_mul_of_nonneg_left h₅ hJ)
  have h₇ := h₃.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hG) h₄)
  linarith only [h₇,mul_le_mul_of_nonneg_left h₆ (add_nonneg zero_le_one hG),hd₀]

end Crossing.Contact
end
