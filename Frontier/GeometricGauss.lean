module

public import Frontier.FluxFunctional
public import Frontier.GeometricTrace
public import Frontier.AtlasComparison

@[expose] public section

/-! From the local stationarity equation to a positive flux measure and
finite variational perimeter. No finiteness assumption on the reference
body is used in this module. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
    {a : ℝ} {V : Model.X n → Model.X n}

/-- For any smooth extension of the unit normal, the positive flux measure
realizes the perimeter and the Lipschitz form of Gauss' law. -/
theorem geometric_gauss (hk : Model.body K) (hv : ContDiff ℝ 1 V)
    (ho : ∀ y v, Outer K y v → V y = v) :
    ∃ σ : Measure (Model.X n), IsFiniteMeasure σ ∧ σ (skin K)ᶜ = 0 ∧
      SmoothGaussLaw K V volume σ ∧ GaussLaw K V volume σ ∧
      Model.perimeter K = σ (skin K) := by
  obtain ⟨σ,hf,hs,hG⟩ := smooth_gauss_of_normal volume hk.1 hk.2.1 hk.2.2 hv ho
  have hb : σ (skin K) < ⊤ := measure_lt_top _ _
  have hl := gauss_of_smooth hk.1 hk.2.1 hk.2.2 hv.continuous hb hG
  exact ⟨σ,hf,hs,hG,hl,perimeter_eq_surface_of_gauss hk.1 hk.2.1 hk.2.2 hv ho hb hl⟩

theorem geometric_finite_perimeter (h : StationaryGeometry g K a) :
    Model.finitePerimeter K := by
  obtain ⟨V,hv,ho⟩ := geometric_normal h
  obtain ⟨σ,hf,_,_,_,he⟩ := geometric_gauss h.1 (hv.of_le (by decide)) ho
  exact ⟨h.1.1.measurableSet,he.trans_lt (measure_lt_top _ _)⟩

/-- The explicit finite-perimeter conjunct of the legacy predicate is redundant. -/
theorem stationary_iff_geometry : Model.stationary g K a ↔ StationaryGeometry g K a :=
  ⟨stationary_geometry,fun h => ⟨h.1,geometric_finite_perimeter h,h.2⟩⟩

/-- The remaining uniform bounds concern the quadratic support and
the tangent graphs. All differential data come from local stationarity. -/
theorem geometry_atlas (h : StationaryGeometry g K a)
    (hv : ContDiff ℝ 2 V) (ho : ∀ y v, Outer K y v → V y = v)
    {c ρ B : ℝ} (hp : 0 < c) (hr : 0 < ρ)
    (hu : ∀ p v, Outer K p v → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ v (p-y))
    (ht : ∀ y v, Outer K y v → TangentGraph K V y ρ B) :
    ∃ M, BoundaryAtlas K (fun y => a-g y) c M ρ := by
  obtain ⟨D,hD⟩ := h.1.1.exists_bound_of_continuousOn
    (hv.continuous_fderiv (by decide)).continuousOn
  let M := max 0 (max B D)
  have hb : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨M,hp,le_max_left _ _,hr,hu,V,fun y v hy =>
    ⟨ho _ _ hy,?_,geometric_level h ho hy,fderiv ℝ V y,
      (hv.differentiable (by decide) y).hasFDerivAt.hasFDerivWithinAt,
      (hD y hy.1).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (geometric_trace h hv ho hy).1⟩⟩
  obtain ⟨q,hq,he,ha⟩ := ht y v hy
  refine ⟨q,hq,he,fun e hte he => ?_⟩
  obtain ⟨W,A,J,L,h0,hh⟩ := ha e hte he
  refine ⟨W,A,J,L,h0,fun t ht => ?_⟩
  obtain ⟨hs,hw,ha,hj,hl,bw,bj,bl⟩ := hh t ht
  exact ⟨hs,hw,ha,hj,hl,bw.trans hb,bj.trans hb,bl.trans hb⟩

end Crossing.Contact
end
