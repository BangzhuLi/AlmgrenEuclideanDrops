module

public import Frontier.PrismFlux
public import Frontier.ProjectedArea
public import Frontier.FluxCover

@[expose] public section

/-! Identification of the measure from the divergence formula.
The scalar is chosen on the ambient model hyperplane before the body. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

open MeasureTheory.Measure
variable {σ : Measure (Model.X n)} [IsFiniteMeasure σ] {η : ℝ}

/-- Near each base point the normal flux measures the projected mass.
The comparison constants tend to one as the ball shrinks. -/
theorem projected_flux (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u)
    (hsup : ∀ᵐ x ∂σ, x ∈ frontier K)
    (hg : GaussLaw K (gradient (signedSupport K)) volume σ)
    (ht : 0 < t) (ht' : t < min (r/32) (η*r)) :
    let A := frontier K ∩ closedBall p t
    let C := (fun x => chartCoordinate hp.2.1 (x-p)) '' A
    (1-η) * σ.real (closedBall p t) ≤ volume.real C ∧
      volume.real C ≤ σ.real (closedBall p t) := by
  intro A C
  let N := gradient (signedSupport K)
  have hnrm (y) (hy : y ∈ skin K) : ‖N y‖ = 1 := by
    obtain ⟨v,hv⟩ := hy
    rw [show N y = v from signedSupport_gradient_outer hn hk hr hs hv,hv.2.1]
  have hc : IsCompact A := (isCompact_closedBall p t).inter_left isClosed_frontier
  have hsub : A ⊆ closedBall p (r/32) :=
    inter_subset_right.trans (closedBall_subset_closedBall (lt_min_iff.mp ht').1.le)
  have hm : σ.real A = σ.real (closedBall p t) := by
    apply measureReal_congr
    filter_upwards [hsup] with y hy
    exact propext (and_iff_right hy)
  have hpr := prism_flux hk hr hs hp hg hnrm hc inter_subset_left hsub
  have hi : IntegrableOn (fun y => inner ℝ (N y) u) A σ := by
    have hsub' : A ⊆ skin K := by
      rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
      exact inter_subset_left
    exact ((signed_normal_skin_lipschitz hn hk hr hs).continuousOn.mono
      hsub' |>.inner continuousOn_const).integrableOn_compact hc
  have hrad : t ∈ Ioo 0 (min (r/32) (η*r)) := ⟨ht,ht'⟩
  have hlow : (∫ _ in A, (1-η) ∂σ) ≤ ∫ y in A, inner ℝ (N y) u ∂σ := by
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    obtain ⟨v,hv⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hy.1
    have hd := mem_closedBall.mp hy.2
    rw [dist_comm,dist_eq_norm] at hd
    have hnu : ‖u-v‖ ≤ η := by
      apply le_of_mul_le_mul_left _ hr
      exact (inner_spheres_lipschitz hs hr hp hv).trans
        ((hd.trans (lt_min_iff.mp hrad.2).2.le).trans_eq (mul_comm η r))
    have hi' := real_inner_le_norm (u-v) u
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hp.2.1,one_pow,mul_one] at hi'
    change 1-η ≤ inner ℝ (N y) u
    rw [show N y = v from signedSupport_gradient_outer hn hk hr hs hv]
    linarith only [hi',hnu]
  have hupp : (∫ y in A, inner ℝ (N y) u ∂σ) ≤ ∫ _ in A, (1:ℝ) ∂σ := by
    refine integral_mono_ae hi (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    obtain ⟨v,hv⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hy.1
    change inner ℝ (N y) u ≤ 1
    exact (real_inner_le_norm _ _).trans_eq
      (by rw [hnrm y ⟨v,hv⟩,hp.2.1,one_mul])
  rw [setIntegral_const,smul_eq_mul,hm,mul_comm] at hlow
  rw [setIntegral_const,smul_eq_mul,hm,mul_one] at hupp
  exact ⟨hlow.trans_eq hpr,hpr.symm.trans_le hupp⟩

/-- Every finite measure concentrated on the supporting boundary and
realizing the Gauss formula for the signed normal is normalized area.
In particular the coefficient is independent of the body and its radius. -/
theorem signed_flux_unique_area (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Set (Model.X n)) (r : ℝ), Model.body K →
    0 < r → InnerSpheres K r → ∀ σ : Measure (Model.X n), IsFiniteMeasure σ →
    σ (frontier K)ᶜ = 0 → GaussLaw K (gradient (signedSupport K)) volume σ →
    σ = Real.toNNReal c • (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K) := by
  obtain ⟨c,hc,hvol⟩ := tangent_volume n
  refine ⟨c,hc,?_⟩
  intro K r hk hr hs σ hfin hzero hg
  let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
  have hfm : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact rolling_surface_finite hn hk hr hs⟩
  have hσ : ∀ᵐ y ∂σ, y ∈ frontier K := ae_iff.mpr hzero
  refine flux_eq_smul_of_closedBall (μ := μ) (d := n-1)
    (ae_restrict_mem isClosed_frontier.measurableSet) hσ hc ?_
  intro η he he'
  refine ⟨min (r/32) (η*r),by positivity,?_⟩
  intro p hpp t ht ht'
  obtain ⟨u,hp⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hpp
  obtain ⟨h1,h2⟩ := projected_area hn hk hr hs hp he he' ht ht'
  obtain ⟨h3,h4⟩ := projected_flux hn hk hr hs hp hσ hg ht ht'
  have hA := (isCompact_closedBall p t).inter_left (isClosed_frontier (s := K))
  have hC := hA.image (show Continuous (fun x => chartCoordinate hp.2.1 (x-p)) by fun_prop)
  rw [hvol u hp.2.1 _ hC] at h3 h4
  rw [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h1 hc.le).trans h4,
    h3.trans (mul_le_mul_of_nonneg_left h2 hc.le)⟩

end Crossing.Contact
end
