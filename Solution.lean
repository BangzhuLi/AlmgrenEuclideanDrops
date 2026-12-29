module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import PaperIV51

/-!
# Euclidean drops with convex confinement

At fixed positive volume, minimize Euclidean perimeter plus potential energy.
The first two results describe all minimizers and quantify stability modulo
translations. The next two give the optimal quadratic transport bound and its
sharpness. The last two treat the stationary comparison with no coercivity
assumption. All six statements use unnormalized Lebesgue measure.
-/

@[expose] public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal ContDiff Topology
noncomputable section
namespace AlmgrenDrops

/-- Euclidean n-space with its usual norm, inner product and volume. -/
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {v m a : ℝ} {g : X n → ℝ} {K E : Set (X n)}

/-- A compact convex set with nonempty interior. -/
def body (K : Set (X n)) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- An everywhere finite convex potential tending to infinity at infinity. -/
def pot (f : X n → ℝ) :=
  ConvexOn ℝ univ f ∧ ∀ c : ℝ, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → c ≤ f x

/-- Ambient divergence in the coordinate basis. -/
def divAmbient (Z : X n → X n) (x : X n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ Z x (EuclideanSpace.single i 1)) i

/-- Euclidean perimeter via compactly supported unit-bounded C¹ fields on all of X. -/
def P (E : Set (X n)) : ENNReal :=
  ⨆ Z : X n → X n, ⨆ _ : ContDiff ℝ 1 Z ∧ HasCompactSupport Z ∧
    tsupport Z ⊆ univ ∧ ∀ x, ‖Z x‖ ≤ 1, ENNReal.ofReal (∫ x in E, divAmbient Z x)

/-- Perimeter plus the integral of f, shifting f by its infimum before integration. -/
def energy (f : X n → ℝ) (E : Set (X n)) : EReal :=
  let c := sInf (Set.range f)
  (P E : EReal) + ((∫⁻ x in E, ENNReal.ofReal (f x - c)) : EReal) +
    ((c * (volume E).toReal : ℝ) : EReal)

/-- Infimum of the energy over all Lebesgue null-measurable sets of volume v. -/
def profile (f : X n → ℝ) (v : ℝ) : EReal :=
  ⨅ E : Set (X n), ⨅ _ : NullMeasurableSet E volume,
    ⨅ _ : volume E = ENNReal.ofReal v, energy f E

/-- A finite transport plan from volume on K to volume on E. -/
def plan (K E : Set (X n)) (π : Measure (X n × X n)) :=
  IsFiniteMeasure π ∧ π.map Prod.fst = volume.restrict K ∧ π.map Prod.snd = volume.restrict E

/-- Least Bregman cost in the infimum sense, linearizing f at the source point. -/
def breg (f : X n → ℝ) (K E : Set (X n)) : ENNReal :=
  ⨅ π, ⨅ _ : plan K E π, ∫⁻ z, ENNReal.ofReal
    (f z.2 - f z.1 - inner ℝ (gradient f z.1) (z.2-z.1)) ∂π

/-- Infimum of the integral of squared displacement over all transport plans. -/
def t2 (K E : Set (X n)) : ENNReal :=
  ⨅ π, ⨅ _ : plan K E π, ∫⁻ z, ENNReal.ofReal (‖z.2-z.1‖ ^ 2) ∂π

/-- Translations along which f is constant on every swept segment from K. -/
def shifts (f : X n → ℝ) (K : Set (X n)) :=
  {u | ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, f (x + t • u) = f x}

/-- Infimum of the symmetric difference volume over all translates of K. -/
def alpha (K E : Set (X n)) : ℝ :=
  ⨅ u : X n, (volume (symmDiff E ((fun x => x + u) '' K))).toReal

/-- Perimeter differences plus integrated linearized work for all transport plans. -/
def workSet (f : X n → ℝ) (K E : Set (X n)) : Set ℝ :=
  {d | ∃ π, plan K E π ∧ d = (P E).toReal - (P K).toReal +
    ∫ z, inner ℝ (gradient f z.1) (z.2-z.1) ∂π}

/-- Supremum of the perimeter difference plus linearized work over all plans. -/
def gamma (f : X n → ℝ) (K E : Set (X n)) : ℝ := sSup (workSet f K E)

/-- Finiteness of the first absolute moment of volume on E. -/
def moment (E : Set (X n)) : Prop := IntegrableOn (fun x => ‖x‖) E volume

/-- Remove from g the quadratic of curvature m centered at the barycenter of K. -/
def residual (g : X n → ℝ) (m : ℝ) (K : Set (X n)) (x : X n) :=
  g x - m/2 * ‖x - (volume K).toReal⁻¹ • (∫ y in K, y)‖^2

/-- Normalized gradient of the local defining function, pointing out of its sublevel set. -/
def unitNormal (φ : X n → ℝ) (x : X n) : X n :=
  ‖gradient φ x‖⁻¹ • gradient φ x

/-- Smooth local defining functions with positive tangent curvatures and
sum of curvatures plus g equal to the same constant a at every boundary point. -/
def smoothLevels (g : X n → ℝ) (K : Set (X n)) (a : ℝ) : Prop :=
  ∀ x ∈ frontier K, ∃ V : Set (X n), ∃ φ : X n → ℝ,
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ φ x = 0 ∧
    (∀ y ∈ V, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
    (∀ w : X n, w ≠ 0 → inner ℝ (unitNormal φ x) w = 0 →
      0 < inner ℝ (fderiv ℝ (unitNormal φ) x w) w) ∧
    divAmbient (unitNormal φ) x + g x = a

/-- The signed support function is the supremum of unit supporting offsets. -/
def supportOffset (K : Set (X n)) (x : X n) : ℝ :=
  sSup ((fun u => inner ℝ u x - sSup ((fun y => inner ℝ u y) '' K)) ''
    Metric.sphere (0 : X n) 1)

/-- Hausdorff surface average, with the sum convention for curvature. -/
def pressure (K : Set (X n)) (g : X n → ℝ) : ℝ :=
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  ⨍ x, divAmbient (gradient (supportOffset K)) x + g x ∂μ

/-- The unit vector u is an outward supporting normal to K at p. -/
def supporting (K : Set (X n)) (p u : X n) : Prop :=
  p ∈ K ∧ ‖u‖ = 1 ∧ ∀ y ∈ K, inner ℝ u (y-p) ≤ 0

/-- An interior ball of radius r fits at each supporting point and normal. -/
def rolling (K : Set (X n)) (r : ℝ) : Prop :=
  ∀ p u, supporting K p u → closedBall (p - r • u) r ⊆ K

/-- The linear hyperplane perpendicular to u. -/
def plane (u : X n) : Submodule ℝ (X n) :=
  LinearMap.ker (innerSL ℝ u).toLinearMap

/-- Depth measured along the inward ray, with the signed fibre parameter. -/
def depth (K : Set (X n)) (p u : X n) (z : plane u) : ℝ :=
  sInf {t : ℝ | p + (z : X n) - t • u ∈ K}

/-- Boundary point at the first signed depth on the fibre of z in the graph chart. -/
def graphPoint (K : Set (X n)) (p u : X n) (z : plane u) : X n :=
  p + (z : X n) - depth K p u z • u

/-- Trace on the tangent plane of the derivative of the normalized slope. -/
def graphCurvature {u : X n} (U : plane u → ℝ) (z : plane u) : ℝ :=
  let flux := fun w : plane u => (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w
  LinearMap.trace ℝ (plane u) (fderiv ℝ (flux ∘ gradient U) z).toLinearMap

/-- A uniform rolling radius, two-sided graph coverage, interior Hölder
bounds for the Hessian, uniform convexity and the prescribed curvature equation. -/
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

/-- Local regular level sets with positive uniform curvature bound and the same
pressure as in the graph equation. The rolling and curvature constants may differ. -/
def levelRegularity (g : X n → ℝ) (K : Set (X n)) : Prop :=
  ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ rolling K r ∧
  ∀ x ∈ frontier K, ∃ φ : X n → ℝ,
    ContDiffOn ℝ 2 φ (ball x (r/4)) ∧ φ x = 0 ∧
    (∀ y ∈ ball x (r/4), (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
    (∀ w : X n, inner ℝ (unitNormal φ x) w = 0 →
      κ*‖w‖^2 ≤ inner ℝ (fderiv ℝ (unitNormal φ) x w) w) ∧
    divAmbient (unitNormal φ) x + g x = pressure K g

/-- Theorem 1.1. Existence, boundary regularity, Bregman comparison and all equality cases. -/
theorem drops_expanded (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) :
    ∃ K : Set (X n), body K ∧ volume K = ENNReal.ofReal v ∧ energy g K = profile g v ∧
      graphRegularity g K ∧ levelRegularity g K ∧
      (ContDiff ℝ ∞ g → body K ∧ (MeasurableSet K ∧ P K < ⊤) ∧ smoothLevels g K (pressure K g)) ∧
      IsCompact (shifts g K) ∧ Convex ℝ (shifts g K) ∧
      ∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        energy g K + (breg g K E : EReal) ≤ energy g E ∧
        (energy g E < ⊤ → (energy g K + (breg g K E : EReal) = energy g E ↔
          ∃ u, E =ᵐ[volume] ((fun x => x+u) '' K))) ∧
        (energy g E = profile g v ↔ ∃ u ∈ shifts g K, E =ᵐ[volume] ((fun x => x+u) '' K)) ∧
        (StrictConvexOn ℝ univ g → energy g E = profile g v → E =ᵐ[volume] K) :=
  PaperIV51.drops_expanded hn hv hg

/-- Theorem 1.2. Quadratic shape stability for every minimizing body, with sharp exponent. -/
theorem shape_check (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) (hk : body K)
    (hvol : volume K = ENNReal.ofReal v) (heq : energy g K = profile g v) :
    ∃ C : ℝ, 0 < C ∧
      (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        P E < ⊤ → moment E → C * (alpha K E)^2 ≤ gamma g K E) ∧
      (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        energy g K + (breg g K E : EReal) + ((C * (alpha K E)^2 : ℝ) : EReal) ≤ energy g E) ∧
      ∀ p b ε : ℝ, 0 < p → p < 2 → 0 < b → 0 < ε →
        ∃ E, body E ∧ volume E = ENNReal.ofReal v ∧ energy g E < ⊤ ∧
          0 < alpha K E ∧ alpha K E ≤ volume.real (symmDiff E K) ∧ volume.real (symmDiff E K) < ε ∧
          gamma g K E < b * Real.rpow (alpha K E) p :=
  PaperIV5.shape_check hn hv hg hk hvol heq

/-- Theorem 1.3. Quadratic transport bound and equality for uniformly convex potentials. -/
theorem quadratic_check (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) (hk : body K)
    (hvol : volume K = ENNReal.ofReal v) (heq : energy g K = profile g v)
    (hm : 0 < m) (hc : ConvexOn ℝ univ (residual g m K)) :
    ∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
      ((ENNReal.ofReal (m/2) * t2 K E : ENNReal) : EReal) ≤ energy g E - profile g v ∧
      (energy g E < ⊤ → (energy g E - profile g v =
        ((ENNReal.ofReal (m/2) * t2 K E : ENNReal) : EReal) ↔
          ∃ u ∈ shifts (residual g m K) K, E =ᵐ[volume] ((fun x => x+u) '' K))) :=
  PaperIV5.quadratic_check hn hv hg hk hvol heq hm hc

/-- Theorem 1.3. Every larger coefficient fails even for a smooth potential. -/
theorem sharp_check (hn : 2 ≤ n) (hv : 0 < v) (hm : 0 < m) (b : ℝ) (hb : m/2 < b) :
    ∃ (f : X n → ℝ) (A F : Set (X n)), pot f ∧ ContDiff ℝ ∞ f ∧
      (∀ x h : X n, m * ‖h‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x h) h) ∧
      body A ∧ volume A = ENNReal.ofReal v ∧ energy f A = profile f v ∧
      NullMeasurableSet F volume ∧ volume F = ENNReal.ofReal v ∧
      energy f F - profile f v < ((ENNReal.ofReal b * t2 A F : ENNReal) : EReal) :=
  PaperIV5.sharp_check hn hv hm b hb

/-- Theorem 1.4. A pair of inverse maps almost everywhere realizes a quantitative
comparison for a stationary body and targets of finite perimeter and first moment. -/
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
       C * (alpha K E)^2 ≤ D ∧ D ≤ gamma g K E) :=
  PaperIV51.stationary_expanded hn hg hc h

/-- Theorem 1.4. Bounded targets admit a plan with nonnegative comparison deficit. -/
theorem bounded_target_expanded (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : body K ∧ smoothLevels g K a)
    (he : NullMeasurableSet E volume) (hbd : Bornology.IsBounded E)
    (hp : P E < ⊤) (hv : volume E = volume K) :
    ∃ π, plan K E π ∧ Integrable (fun z => inner ℝ (gradient g z.1) (z.2-z.1)) π ∧
        0 ≤ (P E).toReal - (P K).toReal +
          ∫ z, inner ℝ (gradient g z.1) (z.2-z.1) ∂π :=
  PaperIV51.bounded_target_expanded hn hg hc h he hbd hp hv

end AlmgrenDrops
end
