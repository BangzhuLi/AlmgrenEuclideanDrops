import Frontier.PairedFrame
import Frontier.McCannExistence

/-! Original paper maps, without an assumed cyclic plan or moments. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian
variable {n : ℕ} {K E : Set (Model.X n)} {u : Model.X n → Model.X n}
    {L : ℝ≥0} {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}

structure OriginalTransport (K E : Set (Model.X n)) (p T : Model.X n → Model.X n)
    (φ : Model.X n → ℝ) (H U : Model.X n → Model.X n →L[ℝ] Model.X n)
    : Prop extends ZeroScalePair K E p φ H U where
  ac : (volume.restrict K).map p ≪ volume
  full_support : ((volume.restrict K).map p).support = univ
  inverse_lipschitz : ∃ C : ℝ≥0, LipschitzWith C T
  inverse_range : ∀ y, T y ∈ interior K
  inverse_left : LeftInvOn T p (interior K)
  inverse_right : Function.RightInverse T p
  target_hull : ∀ᵐ y ∂volume.restrict E, y ∈ interior (convexHull ℝ (volume.restrict E).support)
  dual_domain : interior (convexHull ℝ (volume.restrict E).support) ⊆ interior (dualDomain φ)
  inverse_push : (volume.restrict E).map (T ∘ gradient (dualValue φ)) = volume.restrict K
  source_identity : ∀ᵐ x ∂volume.restrict K, T (gradient (dualValue φ) (gradient φ (p x))) = x
  target_identity : ∀ᵐ y ∂volume.restrict E, gradient φ (p (T (gradient (dualValue φ) y))) = y
  source_derivatives : ∀ᵐ x ∂volume.restrict K,
    PairedDerivativeAt p T φ H U x ∧ PairedFrameAt p T φ H U x
  target_derivatives : ∀ᵐ y ∂volume.restrict E,
    PairedDerivativeAt p T φ H U (T (gradient (dualValue φ) y)) ∧
    PairedFrameAt p T φ H U (T (gradient (dualValue φ) y))

theorem ZeroScalePair.original (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (h : ZeroScalePair K E (slope (envelope K) u 0) φ H U) :
    ∃ T, OriginalTransport K E (slope (envelope K) u 0) T φ H U := by
  let p := slope (envelope K) u 0
  obtain ⟨_,hp,ha,_,hg⟩ := interior_slope_geometry hn hk hu hl
  obtain ⟨T,C,ht,hrt,hi,hr⟩ := interior_slope_inverse hn hk hu hl hc
  obtain ⟨hX,hXY,hYX⟩ := h.inverse_maps hk hp ht hi hr
  obtain ⟨hh,hdom,_⟩ := h.support_hull
  have hd := h.original_derivatives hk hp ha ht hi (hg.mono fun _ h' => ⟨h'.1,h'.2.1⟩)
  have hH := ae_of_ae_map hp (h.forward_hessian.filter_mono ha.ae_le)
  have hdf : ∀ᵐ x ∂volume.restrict K,
      PairedDerivativeAt p T φ H U x ∧ PairedFrameAt p T φ H U x := by
    filter_upwards [hd,hg,hH,h.jacobians] with x hd' hg' hH' hj
    exact ⟨hd',paired_frame_at hd' hg'.2.2.1 hg'.2.1 hH' hj.2⟩
  refine ⟨T,h,ha,interior_slope_support_eq_univ hn hk hu hl hc,⟨C,ht⟩,hrt,hi,hr,
    hh,hdom,hX,hXY,hYX,hdf,?_⟩
  rw [← hX] at hdf
  exact ae_of_ae_map (ht.continuous.measurable.comp (gradient_measurable _)).aemeasurable hdf

theorem exists_original_transport (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (he : MeasurableSet E) (hv : volume E = volume K) :
    ∃ T φ H U, OriginalTransport K E (slope (envelope K) u 0) T φ H U := by
  obtain ⟨φ,H,U,h⟩ := exists_zero_scale_pair hn hk hu hl hc he hv
  obtain ⟨T,hT⟩ := h.original hn hk hu hl hc
  exact ⟨T,φ,H,U,hT⟩

end Crossing.Contact
end
