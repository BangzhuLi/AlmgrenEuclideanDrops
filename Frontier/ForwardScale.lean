import Frontier.SlopeJetLimit
import Frontier.InteriorStress

/-! Positive scales appear only as auxiliary tests. Their error is
controlled for every Lipschitz field, independently of its derivative. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {u N p Z : Model.X n → Model.X n} {L : ℝ≥0}
    {g f : Model.X n → ℝ} {a s r : ℝ}

def ForwardScale (K : Set (Model.X n)) (p Z : Model.X n → Model.X n)
    (f g : Model.X n → ℝ) (s r : ℝ) : Prop :=
  (∃ M : ℝ≥0, LipschitzOnWith M p K) ∧
  (∀ᵐ x ∂volume.restrict K, ∀ Q : Model.X n →L[ℝ] Model.X n, Q.toLinearMap.IsSymmetric →
      (∀ w, 0 ≤ inner ℝ w (Q w)) → 0 ≤ forwardWork Z f s x (Q.comp (fderiv ℝ p x))) ∧
  ∀ (ξ : Model.X n → Model.X n) (T : ℝ) (J : ℝ≥0), LipschitzOnWith J ξ K →
    (∀ x ∈ K, ‖ξ x‖ ≤ T) → IntegrableOn (pairing Z ξ f s) K volume ∧
    |(∫ x in K, pairing Z ξ f s x) - ∫ x in K, inner ℝ (gradient g x) (ξ x)| ≤ r * T

/-- The positive-scale estimates are obtained from the original geometry.
An auxiliary bounded comparison with K itself supplies positivity against
all positive semidefinite test matrices, without restricting any target. -/
theorem forward_scale_family (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g) :
    ∃ δ t e : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ j, let p := slope (envelope K) u (δ j)
           ForwardScale K p (normal ∘ p) (fun x => a - g x) g (t j) (e j) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,hx⟩ := hk.2.2
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨v,hv⟩ := exists_norm_eq (Model.X n) (half_pos hε).le
  have hv' : x+v ∈ K := hball (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,hv]
    exact half_lt_self hε)
  let m := dist (x+v) x / 2
  have hm : 0 < m := by
    unfold m
    rw [dist_eq_norm,add_sub_cancel_left,hv]
    exact half_pos (half_pos hε)
  have hne : x+v ≠ x := (dist_pos.mp (by unfold m at hm; linarith))
  let C := 1 / m^2
  let D := (1+(L:ℝ)) / m^3
  let A := (L:ℝ) / m^3
  let f := fun x => a - g x
  have hf : ConcaveOn ℝ K f := (concaveOn_const a hk.2.1).sub hg'
  have hcont : Continuous f := continuous_const.sub hg.continuous
  obtain ⟨M,hM⟩ := hk.1.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨σ,hfin,_,_,hG,_⟩ := geometric_gauss hk (hN.of_le (by decide)) ho
  have hσ : σ (skin K) < ⊤ := measure_lt_top _ _
  have hD := normal_data_of_law hlaw ho
  have hM' (y) (hy : y ∈ skin K) : |a - g y| ≤ M := hM _ (hD.outer hy).1
  let δ := fun j : ℕ => 1 / ((j:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (j) : 0 < δ j := by unfold δ; positivity
  let B := (σ (skin K)).toReal * (D + C*M + A)
  refine ⟨δ,fun j => A * δ j ^ 2,fun j => B * δ j ^ 2,hd,ht,?_,?_,?_⟩
  · simpa using (ht.pow 2).const_mul A
  · simpa using (ht.pow 2).const_mul B
  intro j p
  obtain ⟨R,hR⟩ := hk.1.isBounded.exists_norm_le
  have hb (z) (hz : z ∈ K) : ‖z‖ ≤ (Real.toNNReal R : ℝ) :=
    (hR z hz).trans (Real.le_coe_toNNReal _)
  have hn' : 1 ≤ Module.finrank ℝ (Model.X n) := by
    simpa only [Model.X,finrank_euclideanSpace_fin] using hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hcomp⟩ := comparison_of_boundary (μ := volume)
    hk.1 hk.2.1 hk.2.2 hk.1.measurableSet hb rfl (hd j) (envelope_le hk.1) hu hl
    hn' hv' (interior_subset hx) hne hf (fun _ h => envelope_attained hk.1 (interior_subset h)) hlaw
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := coordinate_bounds hk.1 (hd j) (envelope_le hk.1) hu hl
  refine ⟨⟨_,hp⟩,?_,?_⟩
  · filter_upwards [hcomp] with y hy
    intro Q hQ hpos
    exact hy.2.2.2.2 Q.toLinearMap hQ hpos
  intro ξ T J hξ hT
  have htc := trace_control hk.1 hk.2.1 hk.2.2 hc hD hu hl hv' (interior_subset hx) hne (hd j)
  have hs : |A * δ j ^ 2| ≤ A * δ j ^ 2 := (abs_of_nonneg (by unfold A; positivity)).le
  have hC0 : 0 ≤ C := by unfold C; positivity
  have hD0 : 0 ≤ D := by unfold D; positivity
  obtain ⟨hi,hbound⟩ := stress_integral_lipschitz_test hk.1 hk.2.1 hk.2.2 hD hN htc hC0 hD0
    hσ hG hs hM' (fun _ hy => hT _ (hD.outer hy).1) hξ hg (extension_lipschitz hk.1 hu hl (hd j))
  refine ⟨hi,hbound.trans_eq ?_⟩
  change (σ (skin K)).toReal * ((D+C*M+A) * δ j ^ 2 * T) = B * δ j ^ 2 * T
  unfold B
  ring

end Crossing.Contact
end
