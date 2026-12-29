module

public import Frontier.BoundaryEnvelope
public import Mathlib.Topology.ExtendFrom

@[expose] public section

/-! Extend supporting vectors from the interior. The slope, not the value
of the envelope, is extended first. Projecting a compact sublevel set
then supplies support at boundary points without continuity assumptions. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact

theorem extend_lipschitz {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] {S : Set X} {u : X → Y} {L : ℝ≥0} (hu : LipschitzOnWith L u S) :
    LipschitzOnWith L (extendFrom S u) (closure S) := by
  have hcont : ContinuousOn (extendFrom S u) (closure S) := by
    apply continuousOn_extendFrom (Subset.refl _)
    intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hc : Cauchy (𝓝[S] x) := cauchy_nhds.mono nhdsWithin_le_nhds
    exact cauchy_iff_exists_le_nhds.mp
      (hc.map_of_le hu.uniformContinuousOn inf_le_right)
  apply LipschitzOnWith.closure hcont
  intro x hx y hy
  rw [extendFrom_extends hu.continuousOn x hx, extendFrom_extends hu.continuousOn y hy]
  exact hu hx hy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {u : X → X} {L : ℝ≥0}

/-- A continuous extension of interior supports supports the envelope on all of K. -/
theorem support_closed (hk : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hu : ContinuousOn u K)
    (hs : ∀ x ∈ interior K, ∀ y ∈ K, envelope K x + inner ℝ (u x) (y-x) ≤ envelope K y) :
    Supports (envelope K) u K := by
  intro x hx y hy
  let H := convexHull ℝ ((fun z => (z,obstacle z)) '' K)
  have hH : IsCompact H := LiMath.Geometry.compact_graph_hull hk (obstacle_continuous K)
  let G := H ∩ Prod.fst ⁻¹' K
  have hG : IsCompact G := hH.inter_right (hk.isClosed.preimage continuous_fst)
  let A := fun p : X × ℝ => p.2 + inner ℝ (u p.1) (y-p.1)
  have hA : ContinuousOn A G := by
    have hU : ContinuousOn (fun p : X × ℝ => u p.1) G :=
      hu.comp continuousOn_fst (fun _ hp => hp.2)
    exact continuousOn_snd.add (hU.inner (continuousOn_const.sub continuousOn_fst))
  let S := {p | p ∈ G ∧ A p ≤ envelope K y}
  have hS : IsCompact S :=
    hG.of_isClosed_subset (hG.isClosed.isClosed_le hA continuousOn_const) (fun _ h => h.1)
  have hsub : interior K ⊆ Prod.fst '' S := by
    intro z hz
    have hzK := interior_subset hz
    exact ⟨(z,envelope K z), ⟨⟨(bottom_spec hk (obstacle_continuous K) hzK).1,hzK⟩,
      hs z hz y hy⟩, rfl⟩
  have hcl := closure_minimal hsub (hS.image continuous_fst).isClosed
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hint,hk.isClosed.closure_eq] at hcl
  obtain ⟨⟨z,t⟩,⟨⟨ht,_⟩,hAt⟩,he⟩ := hcl hx
  change z = x at he
  subst z
  exact (add_le_add_left ((bottom_spec hk (obstacle_continuous K) hx).2 ht) _).trans hAt

/-- The constant L is unchanged. Values of u outside the interior are immaterial. -/
theorem extend_support (hk : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hu : LipschitzOnWith L u (interior K))
    (hs : ∀ x ∈ interior K, ∀ y ∈ K, envelope K x + inner ℝ (u x) (y-x) ≤ envelope K y) :
    LipschitzOnWith L (extendFrom (interior K) u) K ∧
    Supports (envelope K) (extendFrom (interior K) u) K := by
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hl := extend_lipschitz hu
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hint,hk.isClosed.closure_eq] at hl
  refine ⟨hl, support_closed hk hc hint hl.continuousOn ?_⟩
  intro x hx y hy
  rw [extendFrom_extends hu.continuousOn x hx]
  exact hs x hx y hy

/-- The remaining analytic estimate is strictly local to the interior.
It quantifies over supporting vectors, with no choice of a global field. -/
def SlopeBound (K : Set X) (L : ℝ≥0) : Prop :=
  ∀ x ∈ interior K, ∀ y ∈ interior K, ∀ v w : X,
    (∀ z ∈ K, envelope K x + inner ℝ v (z-x) ≤ envelope K z) →
    (∀ z ∈ K, envelope K y + inner ℝ w (z-y) ≤ envelope K z) →
    dist v w ≤ L * dist x y

theorem field_of_slope_bound (hk : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hb : SlopeBound K L) :
    ∃ u : X → X, LipschitzOnWith L u K ∧ Supports (envelope K) u K := by
  classical
  let u : X → X := fun x => if h : x ∈ interior K then
    Classical.choose (envelope_support hk hc h) else 0
  have hs (x : X) (hx : x ∈ interior K) :
      ∀ z ∈ K, envelope K x + inner ℝ (u x) (z-x) ≤ envelope K z := by
    simp only [u, dite_eq_left hx]
    exact Classical.choose_spec (envelope_support hk hc hx)
  have hl : LipschitzOnWith L u (interior K) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hb x hx y hy _ _ (hs x hx) (hs y hy)
  exact ⟨_,extend_support hk hc hint hl hs⟩

/-- Under unique outer normals the interior formulation loses no generality. -/
theorem slope_bound_iff_field [Nontrivial X] (hk : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (N : X → X) (hN : ∀ y n, Outer K y n → N y = n) :
    SlopeBound K L ↔ ∃ u : X → X, LipschitzOnWith L u K ∧ Supports (envelope K) u K := by
  refine ⟨field_of_slope_bound hk hc hint, ?_⟩
  rintro ⟨u,hl,hs⟩ x hx y hy v w hv hw
  have hxK := interior_subset hx
  have hyK := interior_subset hy
  have hv' : v = u x := (envelope_support_unique hk hc hx N hN).unique hv (hs x hxK)
  have hw' : w = u y := (envelope_support_unique hk hc hy N hN).unique hw (hs y hyK)
  rw [hv',hw']
  exact hl.dist_le_mul _ hxK _ hyK

end Crossing.Contact
end
