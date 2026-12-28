import Frontier.ClosedContact
import Frontier.GeometricGauss
import Frontier.StressLimit

/-! The unit boundary trace of the non-regularized normal.
Within the body one may compute using normal ∘ slope at scale zero.
On the frontier one must use the Lipschitz representative. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {u N : Model.X n → Model.X n} {L : ℝ≥0}
    {x : Model.X n} {g f : Model.X n → ℝ} {a : ℝ}

theorem closed_contact_data (hn : 1 ≤ n) (hk : Model.body K) (hc : StrictConvex ℝ K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ho : ∀ y v, Outer K y v → N y = v) :
    let Z := closedContactNormal (envelope K) u
    (∃ J : ℝ≥0, LipschitzOnWith J Z K) ∧
    TraceControl K N Z (fun _ => 1) 0 0 0 ∧
    (∀ᵐ x ∂volume.restrict K, fderiv ℝ Z x =
      fderiv ℝ (normal ∘ slope (envelope K) u 0) x) := by
  intro Z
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
  have hr (z) (hz : z ∈ K) : m ≤ radius (envelope K) u z :=
    chord_bound (envelope_le hk.1) (hu z hz) hz hv' (interior_subset hx)
  refine ⟨⟨_,closed_contact_normal_lip hu (envelope_le hk.1) hl hm hr⟩,?_,?_⟩
  · refine ⟨?_,by simp,by simp⟩
    rintro y ⟨v,hv⟩
    have he := envelope_on_frontier hk.1 hc (outer_on_frontier hv)
    have hz : slack (envelope K) u y y = 0 := by
      rw [slack,sub_self,inner_zero_right,he,obstacle]
      ring
    rw [one_smul]
    exact (ho _ _ (radial_outer hu (envelope_le hk.1) hv.1 hv.1 hz (hm.trans_le (hr y hv.1)))).symm
  · rw [← interior_body_volume_eq hk]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
    have he : Z =ᶠ[𝓝 y] (normal ∘ slope (envelope K) u 0) := by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz
      exact (interior_radius_normal hn hk hu hl hz).2.2.symm
    exact he.fderiv_eq

/-- Divergence normalization and exact stress pairing for all Lipschitz tests.
The latter uses the closed representative only in the proof. -/
theorem closed_contact_stress (hn : 1 ≤ n) (hk : Model.body K) (hc : StrictConvex ℝ K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) :
    let Z := normal ∘ slope (envelope K) u 0
    let f := fun x => a - g x
    IntegrableOn (traceDiv Z) K volume ∧
    (∫ x in K, traceDiv Z x) = (Model.perimeter K).toReal ∧
    ∀ (ξ : Model.X n → Model.X n) (J : ℝ≥0), LipschitzOnWith J ξ K →
      IntegrableOn (pairing Z ξ f 0) K volume ∧
      (∫ x in K, pairing Z ξ f 0 x) = ∫ x in K, inner ℝ (gradient g x) (ξ x) := by
  intro Z f
  let W := closedContactNormal (envelope K) u
  obtain ⟨hz,ht,he⟩ := closed_contact_data hn hk hc hu hl ho
  obtain ⟨σ,hfin,_,_,hG,hp⟩ := geometric_gauss hk (hN.of_le (by decide)) ho
  have hs : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    exact isClosed_frontier.measurableSet
  have hσ : σ (skin K) < ⊤ := measure_lt_top _ _
  have hD := normal_data_of_law hlaw ho
  have hm := trace_mass hD ht hs hσ hG hz
  have he' : traceDiv W =ᵐ[volume.restrict K] traceDiv Z := by
    filter_upwards [he] with x hx
    unfold traceDiv W Z
    rw [hx]
  refine ⟨(hG _ hz).1.congr he',?_,?_⟩
  · rw [← integral_congr_ae he',hp]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [zero_mul,mul_zero] using hm))
  intro ξ J hξ
  have hcont : Continuous f := continuous_const.sub hg.continuous
  obtain ⟨M,hM⟩ := hk.1.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨Q,hQ⟩ := hk.1.exists_bound_of_continuousOn hξ.continuousOn
  have hM' (y) (hy : y ∈ skin K) : |a - g y| ≤ M := hM _ (hD.outer hy).1
  obtain ⟨hi,hb⟩ := stress_integral_lipschitz_test hk.1 hk.2.1 hk.2.2 hD hN ht le_rfl le_rfl
    hσ hG (s := 0) (A := 0) (by simp) hM' (fun _ hy => hQ _ (hD.outer hy).1) hξ hg hz
  have heq : pairing W ξ f 0 =ᵐ[volume.restrict K] pairing Z ξ f 0 := by
    filter_upwards [he] with x hx
    unfold pairing stressTensor traceDiv W Z
    rw [hx]
  refine ⟨hi.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb))

end Crossing.Contact
end
