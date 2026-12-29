module

public import Frontier.FiniteSkin

@[expose] public section

/-! Projection onto the tangent plane is nearly isometric on small pieces
of a rolling convex boundary. Both bounds concern the actual Hausdorff
measures, including the zero-dimensional case. -/
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x y : Model.X n} {r t η : ℝ}

/-- The orthogonal projection contracts distances in the induced norm. -/
theorem chart_projection_nonexpansive (p : Model.X n) (hu : ‖u‖ = 1) :
    LipschitzWith 1 (fun x => chartCoordinate hu (x-p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub,sub_sub_sub_cancel_right]
  exact le_of_sq_le_sq (P_contract_sq hu _) (norm_nonneg _)

/-- Use the normal at the second endpoint to control the height
of the first endpoint over its tangent plane. -/
private theorem chart_height_one_side (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (ht : t ≤ η*r)
    (hx : x ∈ K) (hy : y ∈ frontier K ∩ closedBall p t) :
    inner ℝ u (x-y) ≤ η * ‖x-y‖ := by
  obtain ⟨v,hv⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hy.1
  have hdist := mem_closedBall.mp hy.2
  rw [dist_comm,dist_eq_norm] at hdist
  have hu : ‖u-v‖ ≤ η := by
    apply le_of_mul_le_mul_left _ hr
    exact (inner_spheres_lipschitz hs hr hp hv).trans
      ((hdist.trans ht).trans_eq (mul_comm η r))
  have h := (real_inner_le_norm (u-v) (x-y)).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  rw [inner_sub_left] at h
  linarith only [h,hv.2.2 _ hx]

/-- Normal variation bounds the loss of distance under projection.
This estimate does not require an inverse chart. -/
theorem chart_projection_lower (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (ht : t ≤ η*r)
    (hx : x ∈ frontier K ∩ closedBall p t) (hy : y ∈ frontier K ∩ closedBall p t) :
    (1-η) * dist x y ≤ dist (chartCoordinate hp.2.1 (x-p)) (chartCoordinate hp.2.1 (y-p)) := by
  have hxy := chart_height_one_side hk hr hs hp ht (hk.1.isClosed.frontier_subset hx.1) hy
  have hyx := chart_height_one_side hk hr hs hp ht (hk.1.isClosed.frontier_subset hy.1) hx
  rw [norm_sub_rev,← neg_sub x y,inner_neg_right] at hyx
  have ha : |inner ℝ u (x-y)| ≤ η * ‖x-y‖ := abs_le.mpr ⟨by linarith only [hyx],hxy⟩
  have hh := norm_sub_norm_le (x-y) (inner ℝ u (x-y) • u)
  rw [norm_smul,Real.norm_eq_abs,hp.2.1,mul_one] at hh
  rw [dist_eq_norm,dist_eq_norm,← map_sub,sub_sub_sub_cancel_right]
  change _ ≤ ‖P u (x-y)‖
  rw [P_apply]
  linarith only [ha,hh]

/-- The two Hausdorff measures squeeze the projected area uniformly in
the centre and tangent plane. In particular no area formula is needed. -/
theorem projected_area (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u)
    (he : 0 < η) (he' : η < 1) (ht : 0 < t) (ht' : t < min (r/32) (η*r)) :
    let A := frontier K ∩ closedBall p t
    let C := (fun x => chartCoordinate hp.2.1 (x-p)) '' A
    let μ := (hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K)
    (1-η)^(n-1) * μ.real (closedBall p t) ≤ (hausdorffMeasure ((n-1:ℕ):ℝ)).real C ∧
      (hausdorffMeasure ((n-1:ℕ):ℝ)).real C ≤ μ.real (closedBall p t) := by
  have hη : η ∈ Ioo (0:ℝ) 1 := ⟨he,he'⟩
  have hrad : t ∈ Ioo 0 (min (r/32) (η*r)) := ⟨ht,ht'⟩
  intro A C μ
  let d : ℝ := (n-1:ℕ)
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : μ.real (closedBall p t) = (hausdorffMeasure d).real A := by
    unfold μ
    rw [Measure.real_def,Measure.restrict_apply measurableSet_closedBall,inter_comm]
    rfl
  have hfin : hausdorffMeasure d A < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (rolling_surface_finite hn hk hr hs)
  have htop : hausdorffMeasure d C ≤ hausdorffMeasure d A := by
    have h := (chart_projection_nonexpansive p hp.2.1).hausdorffMeasure_image_le hd A
    rw [ENNReal.coe_one,ENNReal.one_rpow,one_mul] at h
    exact h
  rw [hm]
  refine ⟨?_,ENNReal.toReal_mono hfin.ne htop⟩
  have hnear (x : Model.X n) (hx : x ∈ A) :
      chartSurface K p u (chartCoordinate hp.2.1 (x-p)) = x :=
    (chartSurface_inverse hk hs hp hr hx.1 (mem_ball.mpr
      ((mem_closedBall.mp hx.2).trans_lt ((lt_min_iff.mp hrad.2).1.trans
        (by linarith only [hr]))))).2
  have hpos := sub_pos.mpr hη.2
  let L := Real.toNNReal (1-η)⁻¹
  have hl : LipschitzOnWith L (chartSurface K p u) C := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    unfold L
    rw [hnear x hx,hnear y hy,Real.coe_toNNReal _ (inv_pos.mpr hpos).le,
      le_inv_mul_iff₀ hpos]
    exact chart_projection_lower hk hr hs hp (lt_min_iff.mp hrad.2).2.le hx hy
  have hsub : A ⊆ chartSurface K p u '' C := by
    intro x hx
    exact ⟨_,⟨x,hx,rfl⟩,hnear x hx⟩
  have hb := (measure_mono hsub).trans (hl.hausdorffMeasure_image_le hd)
  unfold d at hb
  rw [ENNReal.rpow_natCast] at hb
  have hc := htop.trans_lt hfin
  have hb' := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hc).ne hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,
    show (L : ℝ) = (1-η)⁻¹ from Real.coe_toNNReal _ (inv_pos.mpr hpos).le,
    inv_pow,le_inv_mul_iff₀ (pow_pos hpos _)] at hb'
  exact hb'

end Crossing.Contact
end
