import Frontier.GraphPressure
import Frontier.FrameSquares

/-! Pressure read off at the origin of a tangent graph. The constants
below are uniform when the volume, rolling radius and potential bounds
are fixed. No continuity of the principal directions is needed. -/
open Set Metric Filter MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {p u : Model.X n} {r v B : ℝ}

theorem pressure_at_graph_origin (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) :
    LinearMap.trace ℝ (tangentSpace u)
      (fderiv ℝ (gradient (tangentHeight K p u)) 0).toLinearMap + g p =
      surfacePressure K g := by
  have h0 : (0 : tangentSpace u) ∈ ball 0 (r/4) := mem_ball_self (by positivity)
  obtain ⟨_,_,hz,hg0,_⟩ := tangentHeight_regular hm.1 hr hi hp
  have hx : chartSurface K p u 0 = p := by
    change p + ((0 : tangentSpace u) : Model.X n) - tangentHeight K p u 0 • u = _
    rw [hz]
    simp
  have hflux : fderiv ℝ graphSlopeFlux (0 : tangentSpace u) =
      ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro z
    simp [graphSlopeFlux_fderiv]
  have he := ((convex_min_graph_classical_of_radius hn hv hg hm hr hi hp).2 _ h0).2
  rw [hg0,hflux,hx] at he
  exact he

theorem pressure_origin_bound (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) :
    |surfacePressure K g - g p| ≤ ((n-1:ℕ):ℝ) * (18/r) := by
  let H := fderiv ℝ (gradient (tangentHeight K p u)) 0
  let b := stdOrthonormalBasis ℝ (tangentSpace u)
  have h0 : (0 : tangentSpace u) ∈ ball 0 (r/4) := mem_ball_self (by positivity)
  have h := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds h0)
    (tangentHeight_regular hm.1 hr hi hp).2.2.2.2
  rw [Real.coe_toNNReal _ (by positivity)] at h
  rw [← pressure_at_graph_origin hn hv hg hm hr hi hp,add_sub_cancel_right,
    ← Crossing.MetricOT.sum_form_trace b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (i) : |inner ℝ (H (b i)) (b i)| ≤ 18/r := by
    have h' := (abs_real_inner_le_norm (H (b i)) (b i)).trans
      (mul_le_mul_of_nonneg_right (H.le_of_opNorm_le h (b i)) (norm_nonneg _))
    simpa only [b.orthonormal.1,mul_one] using h'
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    tangentSpace_dim hp.2.1]

end Crossing.Contact
end
