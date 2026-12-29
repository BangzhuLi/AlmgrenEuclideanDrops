module

public import Frontier.GraphShape
public import Frontier.GraphHolder
public import Frontier.ForwardTest

@[expose] public section

/-! Pointwise pressure gap and boundary charts of a convex-class
minimizer of any positive volume. -/
open Set Metric LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r c : ℝ} {p u : Model.X n}

private theorem trace_lower_from_form {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {H : T →L[ℝ] T} {d : ℝ} (h : ∀ z, d*‖z‖^2 ≤ inner ℝ (H z) z) :
    d * Module.finrank ℝ T ≤ LinearMap.trace ℝ T H.toLinearMap := by
  have h₁ : (1 : Module.End ℝ T).IsSymmetric := fun _ _ => rfl
  have h₂ (z : T) : 0 ≤ inner ℝ ((1 : Module.End ℝ T) z) z := by
    rw [Module.End.one_apply,real_inner_self_eq_norm_sq]
    positivity
  let A := H.toLinearMap - d • (1 : Module.End ℝ T)
  have h₃ (z : T) : 0 ≤ inner ℝ (A z) z := by
    change 0 ≤ inner ℝ (H z - d • z) z
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (h z)
  have ht := Crossing.MetricOT.trace_test_nonneg A _ h₃ h₁ h₂
  unfold A at ht
  rw [mul_one,map_sub,map_smul,LinearMap.trace_one,smul_eq_mul,sub_nonneg] at ht
  exact ht

theorem convex_min_pressure_gap (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u)
    (hc : 0 < c) (hq : QuadraticSupport K c) :
    2*c*((n-1:ℕ):ℝ) ≤ surfacePressure K g - g p := by
  let U := tangentHeight K p u
  let H := fderiv ℝ (gradient U) 0
  have h0 : (0 : tangentSpace u) ∈ ball 0 (r/4) := mem_ball_self (by positivity)
  have h : 2*c*Module.finrank ℝ (tangentSpace u) ≤
      LinearMap.trace ℝ (tangentSpace u) H.toLinearMap :=
    trace_lower_from_form (convex_min_graph_hessian_lower hn hv hg hm hr hi hp hc hq h0)
  rw [tangentSpace_dim hp.2.1] at h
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
  have he' : LinearMap.trace ℝ (tangentSpace u) H.toLinearMap + g p = surfacePressure K g := he
  exact h.trans_eq (eq_sub_of_add_eq he')

/-- Every boundary point is covered by a genuine tangent graph.
Both lower bounds use one positive constant chosen for the whole body. -/
theorem convex_min_boundary_classical (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧ InnerSpheres K r ∧ ∀ p ∈ frontier K,
      ∃ u, Outer K p u ∧
      let D := ball (0 : tangentSpace u) (r/4)
      let U := tangentHeight K p u
      let H := fderiv ℝ (gradient U)
      ContDiffOn ℝ 2 U D ∧
      (∀ s : ℝ, s < r/4 → ∀ β : ℝ, 0 < β → β < 1 → ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ ball (0 : tangentSpace u) s, ∀ y ∈ ball (0 : tangentSpace u) s,
          ‖H x - H y‖ ≤ M * ‖x-y‖ ^ β) ∧
      (∀ y ∈ ball p (r/4), y ∈ frontier K → ∃ w ∈ D, chartSurface K p u w = y) ∧
      ∀ w ∈ D, chartSurface K p u w ∈ frontier K ∧
        (∀ z, d*‖z‖^2 ≤ inner ℝ (H w z) z) ∧
        d*((n-1:ℕ):ℝ) ≤ traceDiv (graphSlopeFlux ∘ gradient U) w ∧
        traceDiv (graphSlopeFlux ∘ gradient U) w + g (chartSurface K p u w) =
          surfacePressure K g := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  obtain ⟨r,hr,hi,hall⟩ := convex_min_charts hn' hv hg hm
  refine ⟨r,2*c,hr,by positivity,hi,?_⟩
  intro p hp
  obtain ⟨u,ho,_⟩ := hall p hp
  obtain ⟨h₂,he⟩ := convex_min_graph_classical_of_radius hn' hv hg hm hr hi ho
  refine ⟨u,ho,h₂,?_,?_,?_⟩
  · exact fun _ hs _ hβ hβ' => convex_min_graph_hessian_holder hn' hv hg hm hr hi ho hs hβ hβ'
  · intro y hy hy'
    exact ⟨_,chartSurface_inverse hm.1 hi ho hr hy' hy⟩
  intro w hw
  have hf := (chartSurface_local hn' hm.1 hi ho hr).1 w hw
  obtain ⟨_,how,_⟩ := hall _ hf
  have hgap := convex_min_pressure_gap hn' hv hg hm hr hi how hc hq
  refine ⟨hf,convex_min_graph_hessian_lower hn' hv hg hm hr hi ho hc hq hw,?_,(he w hw).1⟩
  exact hgap.trans_eq (eq_sub_of_add_eq (he w hw).1).symm

end Crossing.Contact
end
