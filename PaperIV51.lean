module

public import PaperIV5

@[expose] public section

/-! Paper I v5.1. Geometric specification audit.

The definitions below use the ambient Euclidean space X n, the perimeter P
(unfolded in PaperIV5.perimeter_test), and the elementary body predicate of
PaperIV5. The local geometry and pressure are written out here independently
of the Frontier names. Equivalence is checked before either endpoint is used.
-/
open Set Filter Metric MeasureTheory MeasureTheory.Measure PaperIV5
open scoped ENNReal ContDiff Topology
noncomputable section
namespace PaperIV51
variable {n : ℕ} {v a : ℝ} {g : X n → ℝ} {K E : Set (X n)}

/-- Ambient divergence in the coordinate basis. -/
def divAmbient (Z : X n → X n) (x : X n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ Z x (EuclideanSpace.single i 1)) i

/-- The interior is on the nonpositive side. -/
def unitNormal (φ : X n → ℝ) (x : X n) : X n :=
  ‖gradient φ x‖⁻¹ • gradient φ x

/-- Smooth local levels with positive curvature on every nonzero tangent.
There is no perimeter or coercivity hypothesis in this predicate. -/
def smoothLevels (g : X n → ℝ) (K : Set (X n)) (a : ℝ) : Prop :=
  ∀ x ∈ frontier K, ∃ V : Set (X n), ∃ φ : X n → ℝ,
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ φ x = 0 ∧
    (∀ y ∈ V, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
    (∀ w : X n, w ≠ 0 → inner ℝ (unitNormal φ x) w = 0 →
      0 < inner ℝ (fderiv ℝ (unitNormal φ) x w) w) ∧
    divAmbient (unitNormal φ) x + g x = a

theorem stationary_geometry_iff :
    Crossing.Contact.StationaryGeometry g K a ↔ body K ∧ smoothLevels g K a :=
  Iff.rfl

/-- The smooth conclusion of the drop theorem also records finite perimeter. -/
theorem stationary_iff :
    Crossing.Model.stationary g K a ↔
      body K ∧ (MeasurableSet K ∧ P K < ⊤) ∧ smoothLevels g K a :=
  Iff.rfl

/-- The signed support function is the supremum of unit supporting offsets. -/
def supportOffset (K : Set (X n)) (x : X n) : ℝ :=
  sSup ((fun u => inner ℝ u x - sSup ((fun y => inner ℝ u y) '' K)) ''
    Metric.sphere (0 : X n) 1)

/-- Hausdorff surface average, with the sum convention for curvature. -/
def pressure (K : Set (X n)) (g : X n → ℝ) : ℝ :=
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  ⨍ x, divAmbient (gradient (supportOffset K)) x + g x ∂μ

theorem pressure_eq :
    Crossing.Contact.surfacePressure K g = pressure K g :=
  rfl

def supporting (K : Set (X n)) (p u : X n) : Prop :=
  p ∈ K ∧ ‖u‖ = 1 ∧ ∀ y ∈ K, inner ℝ u (y-p) ≤ 0

def rolling (K : Set (X n)) (r : ℝ) : Prop :=
  ∀ p u, supporting K p u → closedBall (p - r • u) r ⊆ K

def plane (u : X n) : Submodule ℝ (X n) :=
  LinearMap.ker (innerSL ℝ u).toLinearMap

/-- Depth measured along the inward ray, with the signed fibre parameter. -/
def depth (K : Set (X n)) (p u : X n) (z : plane u) : ℝ :=
  sInf {t : ℝ | p + (z : X n) - t • u ∈ K}

def graphPoint (K : Set (X n)) (p u : X n) (z : plane u) : X n :=
  p + (z : X n) - depth K p u z • u

/-- Trace on the tangent plane of the derivative of the normalized slope. -/
def graphCurvature {u : X n} (U : plane u → ℝ) (z : plane u) : ℝ :=
  let flux := fun w : plane u => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w
  LinearMap.trace ℝ (plane u) (fderiv ℝ (flux ∘ gradient U) z).toLinearMap

/-- A uniform rolling radius, two-sided graph coverage, interior Hölder
bounds for the Hessian, strict convexity and the full graph equation. -/
def graphRegularity (g : X n → ℝ) (K : Set (X n)) : Prop :=
  ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ rolling K r ∧ ∀ p ∈ frontier K,
    ∃ u, supporting K p u ∧
    let D := ball (0 : plane u) (r/4)
    let U := depth K p u
    let Hess := fderiv ℝ (gradient U)
    ContDiffOn ℝ 2 U D ∧
    (∀ s : ℝ, s < r/4 → ∀ β : ℝ, 0 < β → β < 1 → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ ball (0 : plane u) s, ∀ y ∈ ball (0 : plane u) s,
        ‖Hess x - Hess y‖ ≤ M * ‖x-y‖ ^ β) ∧
    (∀ y ∈ ball p (r/4), y ∈ frontier K → ∃ w ∈ D, graphPoint K p u w = y) ∧
    ∀ w ∈ D, graphPoint K p u w ∈ frontier K ∧
      (∀ z, κ*‖z‖^2 ≤ inner ℝ (Hess w z) z) ∧
      κ*((n-1:ℕ):ℝ) ≤ graphCurvature U w ∧
      graphCurvature U w + g (graphPoint K p u w) = pressure K g

/-- The two uniform constants here are quantified independently of those
in graphRegularity. The same pressure appears in the two representations. -/
def levelRegularity (g : X n → ℝ) (K : Set (X n)) : Prop :=
  ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ rolling K r ∧
  ∀ x ∈ frontier K, ∃ φ : X n → ℝ,
    ContDiffOn ℝ 2 φ (ball x (r/4)) ∧ φ x = 0 ∧
    (∀ y ∈ ball x (r/4), (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
    (∀ w : X n, inner ℝ (unitNormal φ x) w = 0 →
      κ*‖w‖^2 ≤ inner ℝ (fderiv ℝ (unitNormal φ) x w) w) ∧
    divAmbient (unitNormal φ) x + g x = pressure K g

theorem drop_boundary_iff :
    Crossing.Contact.dropBoundary g K ↔
      graphRegularity g K ∧ levelRegularity g K ∧
      (ContDiff ℝ ∞ g → body K ∧ (MeasurableSet K ∧ P K < ⊤) ∧ smoothLevels g K (pressure K g)) :=
  Iff.rfl


theorem drops_expanded (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) :
    ∃ K : Set (X n), body K ∧ volume K = ENNReal.ofReal v ∧ energy g K = profile g v ∧
      graphRegularity g K ∧ levelRegularity g K ∧
      (ContDiff ℝ ∞ g → body K ∧ (MeasurableSet K ∧ P K < ⊤) ∧ smoothLevels g K (pressure K g)) ∧ IsCompact (shifts g K) ∧ Convex ℝ (shifts g K) ∧
      ∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        energy g K + (breg g K E : EReal) ≤ energy g E ∧
        (energy g E < ⊤ → (energy g K + (breg g K E : EReal) = energy g E ↔
          ∃ u, E =ᵐ[volume] ((fun x => x+u) '' K))) ∧
        (energy g E = profile g v ↔ ∃ u ∈ shifts g K, E =ᵐ[volume] ((fun x => x+u) '' K)) ∧
        (StrictConvexOn ℝ univ g → energy g E = profile g v → E =ᵐ[volume] K) := by
  obtain ⟨A,hA,hvA,eq,hb,rest⟩ := PaperIV5.drops_check hn hv hg
  obtain ⟨hgraph,hlevel,hsmooth⟩ := drop_boundary_iff.mp hb
  exact ⟨A,hA,hvA,eq,hgraph,hlevel,hsmooth,rest⟩

theorem stationary_expanded (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : body K ∧ smoothLevels g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, NullMeasurableSet E volume → P E < ⊤ →
      volume E = volume K → moment E →
      ∃ B : Set (X n), MeasurableSet B ∧ B =ᵐ[volume] E ∧
      ∃ T S : X n → X n, Measurable T ∧ Measurable S ∧ MapsTo T K B ∧ MapsTo S B K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      IntegrableOn (fun x => inner ℝ (gradient g x) (T x - x)) K ∧
      (let D := (P E).toReal - (P K).toReal +
         (∫ x in K, inner ℝ (gradient g x) (T x - x))
       C * (alpha K E)^2 ≤ D ∧ D ≤ gamma g K E) := PaperIV5.stationary_check hn hg hc (stationary_geometry_iff.mpr h)

theorem bounded_target_expanded (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : body K ∧ smoothLevels g K a)
    (he : NullMeasurableSet E volume) (hbd : Bornology.IsBounded E)
    (hp : P E < ⊤) (hv : volume E = volume K) :
    ∃ π, plan K E π ∧ Integrable (fun z => inner ℝ (gradient g z.1) (z.2-z.1)) π ∧
        0 ≤ (P E).toReal - (P K).toReal +
          ∫ z, inner ℝ (gradient g z.1) (z.2-z.1) ∂π :=
  PaperIV5.bounded_target_check hn hg hc (stationary_geometry_iff.mpr h) he hbd hp hv

#print axioms stationary_geometry_iff
#print axioms stationary_iff
#print axioms pressure_eq
#print axioms drop_boundary_iff
#print axioms drops_expanded
#print axioms stationary_expanded
#print axioms bounded_target_expanded
end PaperIV51
end
