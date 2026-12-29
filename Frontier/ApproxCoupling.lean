module

public import Frontier.EuclideanComparison
public import Frontier.ApproxBoundary
public import Frontier.ApproxStress
public import Frontier.ApproxDefect

@[expose] public section

/-! Quantitative comparison for a positively curved body with a uniform
Euler residual on the frontier. The reference geometry uses its true
curvature. The comparison cost uses the gradient of the original potential. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis

variable {n : ℕ} {K E : Set (Model.X n)} {H g : Model.X n → ℝ}
    {a η T : ℝ} {R : ℝ≥0}

/-- One support field works for every regularization parameter. The coefficient
of the scale-dependent term may depend on the geometry. The remaining error
depends on the Euler residual and is independent of all chart constants. -/
theorem approx_stationary_defect (hn : 1 ≤ n)
    (hk : Model.stationary (fun x => a - H x) K a) (hH : ContDiff ℝ 2 H)
    (hg : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ K g)
    (hη : 0 ≤ η) (herr : ∀ x ∈ frontier K, |H x + g x - a| ≤ η)
    (hT : ∀ x ∈ K, ‖x‖ ≤ T) (hR : ∀ y ∈ E, ‖y‖ ≤ R)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hm : volume E = volume K) :
    ∃ (d : ℝ) (L : ℝ≥0) (u : Model.X n → Model.X n),
      LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧
      ∀ δ : ℝ, 0 < δ →
        let p := slope (envelope K) u δ
        let β := fun x => (height (envelope K) δ x * W (p x))⁻¹
        ∃ (C : ℝ≥0) (φ Φ ψ : Model.X n → ℝ)
          (V U : Model.X n → Model.X n →L[ℝ] Model.X n) (J : Model.X n → ℝ)
          (π : Measure (Model.X n × Model.X n)),
          TransportConclusion volume K E p φ Φ ψ V U C R ∧
          TransportDefect K E p Φ ψ V U β J ∧
          Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
          (∫ z, Model.linearCost g z ∂π) =
            (∫ x in K, inner ℝ (gradient g x) (gradient Φ (p x) - x)) ∧
          inverseLoss E ψ U + (∫ x in K, J x) ≤
            (Model.perimeter E).toReal - (Model.perimeter K).toReal +
              (∫ z, Model.linearCost g z ∂π) + d * δ^2 +
              2*η*(Model.perimeter K).toReal*((R:ℝ)+T) := by
  have hstat := stationary_geometry hk
  obtain ⟨hK,hc,hi⟩ := hk.1
  have hd : 1 ≤ Module.finrank ℝ (Model.X n) := by
    simpa only [Model.X,finrank_euclideanSpace_fin] using hn
  let _ : Nontrivial (Model.X n) := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  obtain ⟨y,hy⟩ := hi
  have hy' : K ∈ 𝓝[≠] y :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨x,hx,hxy⟩ := Filter.nonempty_of_mem (inter_mem hy' self_mem_nhdsWithin)
  have hne : x ≠ y := hxy
  have hint : (interior K).Nonempty := ⟨y,hy⟩
  obtain ⟨N,hN,ho⟩ := geometric_normal hstat
  obtain ⟨σ,hσ,_,_,hG,hP⟩ := geometric_gauss hk.1 (hN.of_le (by decide)) ho
  have hσ' : σ (skin K) < ∞ := measure_lt_top _ _
  obtain ⟨c,hp,hu⟩ := geometric_support_gap_of_stationary hstat
  obtain ⟨ρ,B,hr,ht⟩ := geometric_tangent_graphs hstat ho
  obtain ⟨B',hatlas⟩ := geometry_atlas hstat hN ho hp hr hu ht
  have hcurv : (fun z => a - (a - H z)) = H := funext fun z => sub_sub_cancel _ _
  rw [hcurv] at hatlas
  obtain ⟨hchart,hlaw⟩ := atlas_to_charts hatlas
  have hdata := normal_data_of_law hlaw ho
  have hsc := strict_of_support_gap hK.isClosed hc hint hp hu
  let f := fun z => a + η - g z
  have hconc : ConcaveOn ℝ K f := (concaveOn_const (a+η) hc).sub hconv
  have hle : ∀ z ∈ frontier K, H z ≤ f z := by
    intro z hz
    unfold f
    linarith only [(abs_le.mp (herr z hz)).2]
  obtain ⟨F,hF,hFlaw,hFe⟩ := approx_boundary_law (μ := volume) hsc hconc hlaw hle
  have hε : ∀ z ∈ skin K, |a + η - g z - H z| ≤ 2*η := by
    intro z hz
    have hz' := (skin_eq_frontier hK.isClosed hc hint).subset hz
    obtain ⟨h₁,h₂⟩ := abs_le.mp (herr z hz')
    exact abs_le.mpr ⟨by linarith only [hη,h₂],by linarith only [h₁]⟩
  obtain ⟨u,hl,hs⟩ := field_of_slope_bound hK hc hint (slope_of_charts hK hc hchart)
  let L := 2 * chartCost (Model.X n) c B' ρ
  let m := dist x y / 2
  let C₀ := 1 / m^2
  let D₀ := (1 + (L:ℝ)) / m^3
  let A := (L:ℝ) / m^3
  let P := (Model.perimeter K).toReal
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  have hm' : 0 < m := half_pos (dist_pos.mpr hne)
  have hC : 0 ≤ C₀ := by unfold C₀; positivity
  have hD : 0 ≤ D₀ := by unfold D₀; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hS : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hK.isClosed hc hint]
    exact isClosed_frontier.measurableSet
  let d := P * (C₀ + (D₀+C₀*M+A)*((R:ℝ)+T))
  refine ⟨d,L,u,hl,hs,?_⟩
  intro δ hδ p β
  let Z := normal ∘ p
  let s := A * δ^2
  have htr := trace_control hK hc hint hsc hdata hs hl hx (interior_subset hy) hne hδ
  have hz := extension_lipschitz hK hs hl hδ
  have hmass := trace_mass hdata htr hS hσ' hG hz
  rw [← hP] at hmass
  have hshift : |s| ≤ A * δ^2 := (abs_of_nonneg (mul_nonneg hA (sq_nonneg δ))).le
  have hstress (ξ : Model.X n → Model.X n) (Q : ℝ) (J : ℝ≥0)
      (hξ : LipschitzOnWith J ξ K) (hq : ∀ z ∈ K, ‖ξ z‖ ≤ Q) :
      IntegrableOn (pairing Z ξ f s) K volume ∧
      |(∫ z in K, pairing Z ξ f s z) - ∫ z in K, inner ℝ (gradient g z) (ξ z)| ≤
        P * (((D₀+C₀*M+A) * δ^2 + 2*η) * Q) := by
    have hbound (z) (hz' : z ∈ skin K) : |H z| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact hM _ (hdata.outer hz').1
    have h := approx_stress_integral hK hc hint hdata hN htr hC hD hσ' hG hshift
      hbound (fun z hz' => hq z (hdata.outer hz').1) hξ hg hz hH (by positivity) hε
    rw [← hP] at h
    exact h
  obtain ⟨C,φ,Φ,ψ,V,U,_,_,htrans,_,hap⟩ := comparison_of_boundary hK hc hint hf.1
    hR hm.symm hδ (envelope_le hK) hs hl hd hx (interior_subset hy) hne hF
    (fun _ hz' => envelope_attained hK (interior_subset hz')) hFlaw
  obtain ⟨_,_,_,_,_,J',_,_,_,hp'⟩ := coordinate_bounds hK hδ (envelope_le hK) hs hl
  have hdiv := (hG _ hz).1
  have happ : ∀ᵐ z ∂volume.restrict K,
      Applied (fderiv ℝ p z).toLinearMap (V (p z)).toLinearMap
        (U (gradient Φ (p z))).toLinearMap (fderiv ℝ Z z).toLinearMap
        (fderiv ℝ normal (p z)).toLinearMap (β z) (f z) s := by
    filter_upwards [hap,hFe] with z hz' heq
    rw [← heq]
    exact hz'.2.2
  obtain ⟨J,π,hdef,hπ,hlin,hcost,hb⟩ := fixed_transport_defect hK hc hg hT he hf
    hp' htrans happ hdiv hmass hstress
  refine ⟨C,φ,Φ,ψ,V,U,J,π,htrans,hdef,hπ,hlin,hcost,hb.trans_eq ?_⟩
  unfold d P
  ring

/-- Select an actual plan by maximizing the linear term once, then let
the transport regularization tend to zero. No limiting map is required. -/
theorem approx_stationary_coupling (hn : 1 ≤ n)
    (hk : Model.stationary (fun x => a - H x) K a) (hH : ContDiff ℝ 2 H)
    (hg : ContDiff ℝ 2 g) (hconv : ConvexOn ℝ K g)
    (hη : 0 ≤ η) (herr : ∀ x ∈ frontier K, |H x + g x - a| ≤ η)
    (hT : ∀ x ∈ K, ‖x‖ ≤ T) (hR : ∀ y ∈ E, ‖y‖ ≤ R)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E) (hm : volume E = volume K) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      -(2*η*(Model.perimeter K).toReal*((R:ℝ)+T)) ≤
        (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          ∫ z, Model.linearCost g z ∂π := by
  obtain ⟨d,L,u,_,_,h⟩ := approx_stationary_defect hn hk hH hg hconv hη herr hT hR he hf hm
  obtain ⟨π,hπ,hcost,hmax⟩ := maximize_coupling_of_mass hk.1.1 he hf.1 hg hm
  let e := 2*η*(Model.perimeter K).toReal*((R:ℝ)+T)
  let P := (Model.perimeter E).toReal - (Model.perimeter K).toReal
  have hlim : 0 ≤ P + ((∫ z, Model.linearCost g z ∂π) + e) := by
    apply coupling_of_quadratic_error (d := d)
    intro δ hδ
    obtain ⟨C,φ,Φ,ψ,V,U,J,ν,_,hdef,hν,_,_,hb⟩ := h δ hδ
    have hJ : 0 ≤ ∫ x in K, J x := integral_nonneg_of_ae hdef.nonneg
    unfold P e
    linarith only [hb,hdef.inverse_nonneg,hJ,hmax ν hν]
  refine ⟨π,hπ,hcost,?_⟩
  unfold P e at hlim
  linarith only [hlim]

end Crossing.Contact
end
