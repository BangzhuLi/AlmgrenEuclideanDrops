module

public import Frontier.Flux
public import Frontier.TangentLip
public import Frontier.RadiusTrace
public import LiMath.Analysis.StressDiv

@[expose] public section

/-! Geometry for the boundary part of R22 §4. A single normal field serves
both the trace of Z and the curvature equation. -/
open Filter Set
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {K : Set X} {N Z u : X → X} {f β : X → ℝ} {δ c B ρ : ℝ} {a b : X} {L : ℝ≥0}

/-- A witness for the old existential boundary law, retaining the field. -/
def NormalData (K : Set X) (f : X → ℝ) (N : X → X) : Prop :=
  ∀ y n, Outer K y n → N y = n ∧ ∃ D : X →L[ℝ] X,
    HasFDerivWithinAt N D (skin K) y ∧
    LinearMap.trace ℝ X (D.toLinearMap * P n) = f y ∧
    ∀ v, inner ℝ n v = 0 → Arc K N y v

omit [FiniteDimensional ℝ X] in
theorem NormalData.outer (h : NormalData K f N) {x : X} (hx : x ∈ skin K) :
    Outer K x (N x) := by
  obtain ⟨n,hn⟩ := hx
  rw [(h _ _ hn).1]
  exact hn

/-- Uniform zeroth and first order control of the scalar factor.
This condition has no stress derivatives or integrals. -/
def TraceControl (K : Set X) (N Z : X → X) (β : X → ℝ) (δ C D : ℝ) : Prop :=
  (∀ y ∈ skin K, Z y = β y • N y) ∧
  (∀ y ∈ skin K, |1-β y| ≤ C * δ^2) ∧
  (∀ y ∈ skin K, ∀ z ∈ skin K, |β y - β z| ≤ D * δ^2 * dist y z)

theorem trace_control (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hsc : StrictConvex ℝ K) (hn : NormalData K f N)
    (hs : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (hδ : 0 < δ) :
    let m := dist a b / 2
    TraceControl K N (normal ∘ slope (envelope K) u δ) (boundaryFactor (envelope K) u δ)
      δ (1 / m^2) ((1 + (L:ℝ))/m^3) := by
  intro m
  obtain ⟨hZ,hβ,hlip⟩ := boundary_factor_bounds hk hsc hs hl
    (N := N) (fun _ _ h => (hn _ _ h).1) ha hb hab hδ
  unfold TraceControl
  rw [skin_eq_frontier hk.isClosed hc hi]
  refine ⟨hZ,fun y hy => (hβ y hy).trans_eq ?_,fun y hy z hz => (hlip y hy z hz).trans_eq ?_⟩
  · unfold m; ring
  · unfold m; ring

variable {C D : ℝ}
/-- The flux representation is independent of the extension off the skin. -/
theorem flux_from_trace (hn : NormalData K f N) (ht : TraceControl K N Z β δ C D)
    (hd : 0 ≤ D) {T : X → X →L[ℝ] X}
    (hT : ∀ x ∈ skin K, HasFDerivWithinAt Z (T x) (skin K) x) (s : ℝ) :
    ∃ η : X → X, (∀ y ∈ skin K, ‖η y‖ ≤ D * δ^2) ∧
      ∀ y ∈ skin K, ∀ ξ : X,
        inner ℝ (N y) (T y ξ) +
          (f y - LinearMap.trace ℝ X (T y).toLinearMap + s) * inner ℝ (N y) ξ =
        inner ℝ (η y) ξ + ((1-β y)*f y + s) * inner ℝ (N y) ξ := by
  classical
  have h (y : X) (hy : y ∈ skin K) : ∃ z : X, ‖z‖ ≤ D * δ^2 ∧
      ∀ ξ : X, inner ℝ (N y) (T y ξ) +
        (f y - LinearMap.trace ℝ X (T y).toLinearMap + s) * inner ℝ (N y) ξ =
        inner ℝ z ξ + ((1-β y)*f y + s) * inner ℝ (N y) ξ := by
    have ho := hn.outer hy
    obtain ⟨_,A,hA,htr,harc⟩ := hn _ _ ho
    obtain ⟨b,hb⟩ := gradient_of_scaled_normal (β := β) ho hA (hT y hy)
      (by filter_upwards [self_mem_nhdsWithin] with z hz; exact ht.1 z hz)
    exact ⟨P (N y) b,tangent_gradient_bound ho harc hb
      (mul_nonneg hd (sq_nonneg _)) ht.2.2,boundary_flux ho harc hA htr (hT y hy) hb ht.1 s⟩
  choose! η hη he using h
  exact ⟨η,hη,he⟩

theorem atlas_trace_control (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hatlas : BoundaryAtlas K f c B ρ)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    let m := dist a b / 2
    let L := 2 * chartCost X c B ρ
    ∃ u N : X → X, NormalData K f N ∧ LipschitzOnWith L u K ∧ Supports (envelope K) u K ∧
      ∀ δ : ℝ, 0 < δ →
        TraceControl K N (normal ∘ slope (envelope K) u δ) (boundaryFactor (envelope K) u δ)
          δ (1/m^2) ((1+(L:ℝ))/m^3) := by
  let _ : Nontrivial X := ⟨⟨a,b,hab⟩⟩
  obtain ⟨hchart,⟨N,hN⟩⟩ := atlas_to_charts hatlas
  have hsc := strict_of_support_gap hk.isClosed hc hi hatlas.1 hatlas.2.2.2.1
  obtain ⟨u,hl,hs⟩ := field_of_slope_bound hk hc hi (slope_of_charts hk hc hchart)
  exact ⟨u,N,hN,hl,hs,fun _ hδ => trace_control hk hc hi hsc (f := f) hN hs hl ha hb hab hδ⟩

end Crossing.Contact
end
