module

public import Frontier.RayArc
public import Frontier.GraphChord
public import Frontier.ClosedGradient

@[expose] public section

/-! A geometric input independent of the envelope. The curvature equation
is used only in the boundary law. The graph bounds have a common radius. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {f : X → ℝ} {c B ρ : ℝ}

/-- Local defining functions, uniform tangent graphs, quadratic support
separation and an actual derivative of the unique normal with prescribed trace. -/
def BoundaryAtlas (K : Set X) (f : X → ℝ) (c B ρ : ℝ) : Prop :=
  0 < c ∧ 0 ≤ B ∧ 0 < ρ ∧
  (∀ p n, Outer K p n → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ n (p-y)) ∧
  ∃ N : X → X, ∀ y n, Outer K y n →
    N y = n ∧ TangentGraph K N y ρ B ∧
    (∃ F : X → ℝ, ContDiffAt ℝ 2 F y ∧ F y = 0 ∧ HasGradientAt F n y ∧
      ∀ᶠ p in 𝓝 y, F p = 0 → Outer K p (N p)) ∧
    ∃ D : X →L[ℝ] X, HasFDerivWithinAt N D (skin K) y ∧ ‖D‖ ≤ B ∧
      LinearMap.trace ℝ X (D.toLinearMap * P n) = f y

theorem atlas_to_charts (h : BoundaryAtlas K f c B ρ) :
    ChartData K c B ρ ∧ BoundaryLaw K f := by
  obtain ⟨hc,hB,hρ,hu,N,hN⟩ := h
  have hNouter (z : X) (hz : z ∈ skin K) : Outer K z (N z) := by
    obtain ⟨n,hn⟩ := hz
    rw [(hN z n hn).1]
    exact hn
  have hray (y : X) (hy : Outer K y (N y)) (z : X)
      (hz : inner ℝ (N y) (z-y) < 0) : RayChart K N y z := by
    obtain ⟨_,_,⟨F,hf,h0,hg,hl⟩,_⟩ := hN _ _ hy
    exact ray_chart_of_level hf h0 hg hl hz
  have harc (y n : X) (hn : Outer K y n) (v : X) (hv : inner ℝ n v = 0) :
      Arc K N y v := by
    have he := (hN _ _ hn).1
    have ht : inner ℝ (N y) ((y-N y)-y) < 0 := by
      rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq,
        he,hn.2.1]
      norm_num
    exact arc_of_ray (hray y (hNouter y ⟨_,hn⟩) _ ht) ht (by rwa [he])
  constructor
  · refine ⟨hc,hB,hρ,hu,N,?_⟩
    intro y n hn
    obtain ⟨he,hg,_,D,hD,hDb,_⟩ := hN _ _ hn
    have ho := hNouter y ⟨_,hn⟩
    refine ⟨he,⟨D,hD,hDb⟩,harc _ _ hn,?_,?_⟩
    · intro z hz hne
      exact hray y ho z (transverse_of_support hc (hu _ _ ho z (hNouter z hz).1) hne)
    · exact fun z hz => chordPath_of_graph hg ho.2.1 (hNouter z hz) hρ
  · refine ⟨N,?_⟩
    intro y n hn
    obtain ⟨he,_,_,D,hD,_,htr⟩ := hN _ _ hn
    exact ⟨he,D,hD,htr,harc _ _ hn⟩

open MeasureTheory MeasureTheory.Measure Crossing.Jacobian Crossing.MetricOT
open scoped ENNReal
open Crossing.OT Crossing.Alex
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {E : Set X} {a b : X} {R : ℝ≥0}

/-- Pointwise comparison under explicit surface data. The bound and support
are outputs, common to all positive regularization parameters. -/
theorem comparison_of_atlas
    (hk : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R) (hmass : μ K = μ E)
    (hn : 1 ≤ Module.finrank ℝ X) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hf : ConcaveOn ℝ K f)
    (hatlas : BoundaryAtlas K f c B ρ) :
    let L := 2 * chartCost X c B ρ
    ∃ u : X → X, LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧
    (∀ x ∈ K, HasGradientWithinAt (envelope K) (u x) K x) ∧
    (∀ x ∈ interior K, HasGradientAt (envelope K) (u x) x) ∧
    ∀ δ : ℝ, 0 < δ →
    ∃ (C : ℝ≥0) (φ Φ ψ : X → ℝ) (H U : X → X →L[ℝ] X),
      let F := envelope K
      let p := slope F u δ
      let ν := (μ.restrict K).map p
      let σ := μ.restrict E
      UniqueQuadratic ν σ (graphPlan ν (gradient Φ)) ∧
      UniqueQuadratic σ ν (graphPlan σ (gradient ψ)) ∧
      TransportConclusion μ K E p φ Φ ψ H U C R ∧
      (∀ x ∈ interior K, HasGradientAt (fun y => -height F δ y) (p x) x) ∧
      ∀ᵐ x ∂μ.restrict K,
        let G := (fderiv ℝ p x).toLinearMap
        let Hx := (H (p x)).toLinearMap
        let Ux := (U (gradient Φ (p x))).toLinearMap
        let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
        let D := (fderiv ℝ normal (p x)).toLinearMap
        let β := (height F δ x * W (p x))⁻¹
        SpectralPair G Hx Ux ∧ Pointwise G Hx Ux Lx D β ∧
        Applied G Hx Ux Lx D β (f x) (((L : ℝ)/(dist a b/2)^3)*δ^2) := by
  let _ : Nontrivial X := ⟨⟨a,b,hab⟩⟩
  obtain ⟨hgeo,hlaw⟩ := atlas_to_charts hatlas
  obtain ⟨u,hl,hs,hout⟩ := comparison_of_envelope hk hc hint he hR hmass (slope_of_charts hk hc hgeo)
    hn ha hb hab hf hlaw
  exact ⟨u,hl,hs,fun _ hx => gradient_within_of_support hs hl.continuousOn hx,
    fun _ hx => gradient_of_support_field hs hl.continuousOn hx,hout⟩

end Crossing.Contact
end
