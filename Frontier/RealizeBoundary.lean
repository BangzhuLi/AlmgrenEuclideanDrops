module

public import Frontier.InverseWeightedTrace
public import Frontier.InverseBoundaryTest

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

/-- Uniform local constant for all transport graphs with a fixed source
radius and a fixed bound on the slopes over the target ball. -/
def boundaryTestScale (n : ℕ) (r s L c : ℝ) : ℝ :=
  let B : ℝ := extensionScale n r
  (1 + |r| + B * (2 * |L| + 1) + s/2) / c + B * W L ^ 3

/-- All choices are shared, including the displacement for all target
balls, directions and scalar tests. The old weak estimate is retained. -/
structure BoundaryInverse (K E : Set (Model.X n)) (r d : ℝ)
    (D : Model.X n → Model.X n) (j h ψ : Model.X n → ℝ) : Prop where
  weak : WeakInverse K E r d D j h ψ
  push : (volume.restrict E).map (fun y => y + D y) = volume.restrict K
  paired : ∃ (L : ℝ≥0) (u : Model.X n → Model.X n) (δ : ℝ) (Φ : Model.X n → ℝ),
    Supports (envelope K) u K ∧ LipschitzOnWith L u K ∧ 0 < δ ∧ δ ≤ 1 ∧
    ConvexOn ℝ univ Φ ∧
    ∀ᵐ y ∂volume.restrict E, y + D y ∈ interior K ∧
      gradient ψ y = slope (envelope K) u δ (y + D y) ∧
      gradient Φ (gradient ψ y) = y
  weighted : ∀ A : Model.X n → ℝ, ContDiff ℝ 1 A → HasCompactSupport A →
    (∀ y, 0 ≤ A y) → IntegrableOn (fun y => A y * h y) E ∧
    (∫ y in E, A y * h y) ≤ ∫ y, ‖fderiv ℝ A y‖
  test : ∀ (a : Model.X n) (s L c : ℝ), 0 < s →
    (∀ z ∈ ball a s, ‖gradient ψ z‖ ≤ L) →
    0 < c → (∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1) →
    ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → tsupport f ⊆ ball a (s / 2) →
      ∀ M : ℝ, 0 < M → (∀ z, |f z| ≤ M) →
      ∀ v w : Model.X n, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ F : Model.X n → ℝ, IntegrableOn F E ∧
        (∀ᵐ y ∂volume.restrict E, |F y| ≤ |f y| * rootControl (heightScale r)
          (slopeFactor r L * j y) (W L ^ 3 * h y)) ∧
        |(∫ y in E, fderiv ℝ f y v * inner ℝ (D y + a) w) + (∫ y in E, F y)| ≤
          M * boundaryTestScale n r s L c * d

theorem exists_boundary_inverse (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hd : DefectRealized K E d) :
    ∃ D j h ψ, BoundaryInverse K E r d D j h ψ := by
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
  have hweak : WeakInverse K E r d D j h ψ := by
    refine ⟨(hT.continuous.measurable.comp (gradient_measurable ψ)).sub measurable_id,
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
  have hdy (y) : y + D y = T (gradient ψ y) := by unfold D; abel
  refine ⟨D,j,h,ψ,hweak,?_,?_,?_,?_⟩
  · simp only [hdy]
    exact hpush
  · refine ⟨L₀,u,δ,Φ,hs,hl,hδ,hδ',ht.forward.1,?_⟩
    filter_upwards [ha,ht.right] with y hy hr'
    rw [hdy]
    exact ⟨hy.1,hy.2.1,hr'⟩
  · exact fun A => inverse_weighted_trace E ht.backward.1 ht.backward.2
      ht.inverse_hessian.2 (f := A)
  intro a s L c hs' hq hc hmarg f hφ hsub M hM hm v w hv hw
  let B : ℝ := extensionScale n r
  let Q := 1 + |r| + B * (2 * |L| + 1)
  have hn : 0 ≤ B := (extensionScale n r).2
  have hQ : 0 < Q := by unfold Q; positivity
  have hscale : 0 ≤ M * boundaryTestScale n r s L c := by
    change 0 ≤ M * ((Q + s/2) / c + B * W L ^ 3)
    have hw' := W_pos L
    positivity
  by_cases hhit : ∃ t : Model.X n, ‖t‖ ≤ L ∧ T t ∈ K
  case neg =>
    have hzero : (fun y => fderiv ℝ f y v * inner ℝ (D y + a) w) =ᵐ[volume.restrict E]
        (fun _ => (0:ℝ)) := by
      filter_upwards [ha] with y hy
      have hno : y ∉ tsupport f := fun hy' => hhit
        ⟨gradient ψ y,hq y (ball_subset_ball (half_le_self hs'.le) (hsub hy')),interior_subset hy.1⟩
      rw [fderiv_of_notMem_tsupport ℝ hno,_root_.zero_apply,zero_mul]
    refine ⟨fun _ => 0,integrableOn_zero,Eventually.of_forall (fun y => ?_),?_⟩
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (rootControl_nonneg ..)
    · rw [integral_congr_ae hzero,integral_zero,add_zero,abs_zero]
      exact mul_nonneg hscale (hd.inverse_nonneg.trans hle)
  obtain ⟨t,htq,htk⟩ := hhit
  have hz (z) (hlz : ‖z‖ ≤ L) : ‖T z‖ + B ≤ Q := by
    have h : dist (T z) (T t) ≤ B * (2 * |L|) :=
      (hT.dist_le_mul z t).trans (mul_le_mul_of_nonneg_left (by
        rw [dist_eq_norm]
        exact (norm_sub_le z t).trans (by linarith only [hlz,htq,le_abs_self L])) hn)
    have hx : ‖T t‖ ≤ r := mem_closedBall_zero_iff.mp (hr htk)
    rw [dist_eq_norm] at h
    unfold Q
    linarith only [norm_le_insert' (T z) (T t),h,hx,le_abs_self r]
  have htest := displacement_boundary_test he hf hd ht hT hφ hsub hv hw hM hm
    hs' hq hc hmarg hQ hz
  refine ⟨fun y => f y * inner ℝ (fderiv ℝ T (gradient ψ y) (U y v) - v) w, htest.2.1, ?_, ?_⟩
  · filter_upwards [ha,differentiable_at_backward_ae ht hT,
      ae_restrict_of_ae ht.inverse_hessian.2] with y hy hyT hU
    obtain ⟨hx,hpx,_,hJ,hβ,D',hD,hD'⟩ := hy
    have hd' := hD' v
    rw [target_displacement_deriv_eq ht.backward.2 hU hyT hD] at hd'
    refine metric_root_control (D := (fderiv ℝ T (gradient ψ y)).comp (U y) -
      ContinuousLinearMap.id ℝ (Model.X n)) (b := β (T (gradient ψ y))) (q := gradient ψ y)
      (L := L) (a := slopeFactor r L) hU.2.2.2.1
      (fun t => by rw [real_inner_comm]; exact hU.2.2.1 t)
      hJ (heightScale r).2 (by unfold slopeFactor; positivity) (abs_nonneg (f y)) hv hw le_rfl ?_ hd'
    intro hfy
    have hz := hq y (ball_subset_ball (half_le_self hs'.le) (hsub (subset_tsupport f hfy)))
    refine ⟨hz,?_⟩
    have hpx' : ‖p (T (gradient ψ y))‖ ≤ L := by rw [← show gradient ψ y = p (T (gradient ψ y)) from hpx]; exact hz
    have hw' := (envelope_weight_lower hk hr hδ hδ' (interior_subset hx) hpx').2
    simpa only [slopeFactor,β,p,inv_inv] using inv_anti₀
      (show 0 < (Real.sqrt (1 + r^2) * Real.sqrt (1 + L^2))⁻¹ by positivity) hw'
  · have heq (y) : D y + a = T (gradient ψ y) - (y-a) := by unfold D; abel
    simp only [heq]
    exact htest.2.2.trans (mul_le_mul_of_nonneg_left hle hscale)

end Crossing.Contact
end
