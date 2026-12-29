module

public import Frontier.WeakInverse

@[expose] public section

/-! Passage from a realized comparison deficit to weak inverse estimates.
The same displacement is used on every target ball. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {p T : Model.X n → Model.X n}
    {φ Φ ψ β J f : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {B C R : ℝ≥0} {Y : ℕ → Model.X n → Model.X n} {v w : Model.X n} {M L : ℝ}

variable {r d : ℝ}

theorem exists_weak_inverse (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hd : DefectRealized K E d) :
    ∃ D j h ψ, WeakInverse K E r d D j h ψ := by
  obtain ⟨L₀,u,δ,hl,hs,hδ,hδ',C,R,φ,Φ,ψ,H,U,J,ht,hd,hdef⟩ := hd
  let p := slope (envelope K) u δ
  let β := fun x => (height (envelope K) δ x * W (p x))⁻¹
  have hL : 0 < heightScale r := by unfold heightScale; positivity
  have hb z (hz : z ∈ K) : height (envelope K) δ z ≤ (heightScale r : ℝ) := by
    rw [heightScale,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact envelope_height_upper hk hr hδ hδ' hz
  obtain ⟨T,hT,hinv,hpush,hj,hj',ha⟩ := regularized_target_inverse hk.1 hk.2.1 hk.2.2
    hδ (envelope_le hk.1) hs hl hL hb ht hd
  let D := fun y => T (gradient ψ y) - y
  let j := fun y => J (T (gradient ψ y))
  let h := fun y => inverseCost (gradient ψ y) (U y)
  have hge : 0 ≤ ∫ x in K, J x := integral_nonneg_of_ae hd.nonneg
  have hle : inverseLoss E ψ U ≤ d := (le_add_of_nonneg_right hge).trans_eq hdef
  refine ⟨D,j,h,ψ,(hT.continuous.measurable.comp (gradient_measurable ψ)).sub measurable_id,
    ?_,hj,hd.inverse_integrable,?_,?_,?_,?_,⟨L₀,C,u,δ,hs,hl,hδ,ht.backward.1,ht.backward.2,
    ht.backward_push⟩,?_⟩
  · filter_upwards [ha] with y hy
    dsimp only [D]
    rw [show y + (T (gradient ψ y) - y) = T (gradient ψ y) by abel]
    exact interior_subset hy.1
  · exact ha.mono fun _ hy => hy.2.2.2.1
  · filter_upwards [ae_restrict_of_ae ht.inverse_hessian.2] with y hy
    exact inverse_cost_positive hy.2.2.2.1 (fun t => by rw [real_inner_comm]; exact hy.2.2.1 t)
  · exact hj'.trans_le ((le_add_of_nonneg_left hd.inverse_nonneg).trans_eq hdef)
  · exact sub_nonneg.mp hd.inverse_nonneg
  intro a s L hs' hq f hφ hsub hsub' M hM hm v w hv hw
  obtain ⟨g,hg,hg'⟩ := local_gradient_sequence ht.backward.1 ht.backward.2 hs' hq
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall a (s/2)) ((subset_tsupport f).trans (hsub.trans ball_subset_closedBall))
  have hmoll i y (hy : f y ≠ 0) := hg' i y (hsub (subset_tsupport f hy))
  refine ⟨fun y => f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v) - v) w, ?_, ?_⟩
  · filter_upwards [ha,differentiable_at_backward_ae ht hT,
      ae_restrict_of_ae ht.inverse_hessian.2] with y hy hyT hU
    obtain ⟨hx,hpx,_,hJ,hβ,D',hD,hD'⟩ := hy
    have hd' := hD' v
    rw [target_displacement_deriv_eq ht.backward.2 hU hyT hD] at hd'
    refine metric_root_control (D := (fderiv ℝ T (gradient ψ y)).comp (U y) -
      ContinuousLinearMap.id ℝ (Model.X n)) (b := β (T (gradient ψ y))) (q := gradient ψ y)
      (L := L) (a := slopeFactor r L) hU.2.2.2.1
      (fun t => by rw [real_inner_comm]; exact hU.2.2.1 t)
      hJ (heightScale r).2 (by unfold slopeFactor; positivity) hM hv hw (hm y) ?_ hd'
    intro hfy
    have hz := hq y (ball_subset_ball (half_le_self hs'.le) (hsub (subset_tsupport f hfy)))
    refine ⟨hz,?_⟩
    have hpx' : ‖p (T (gradient ψ y))‖ ≤ L := by rw [← show gradient ψ y = p (T (gradient ψ y)) from hpx]; exact hz
    have hw' := (envelope_weight_lower hk hr hδ hδ' (interior_subset hx) hpx').2
    simpa only [slopeFactor,β,p,inv_inv] using inv_anti₀
      (show 0 < (Real.sqrt (1 + r^2) * Real.sqrt (1 + L^2))⁻¹ by positivity) hw'
  · have htst := (displacement_test_defect he hf hd ht hT hg hφ hc hsub' hv hw hM hm hmoll).2
    exact htst.trans (mul_le_mul_of_nonneg_left hle
      (mul_nonneg (mul_nonneg hM (extensionScale n r).2) (pow_nonneg (W_pos _).le _)))

end Crossing.Contact
end
