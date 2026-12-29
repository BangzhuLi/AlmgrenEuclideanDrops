module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Statement design for the Euclidean comparison. These are predicates, not
theorems. Regularity is expressed by local defining functions. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Crossing.Model
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def divField (Z : X n → X n) (x : X n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ Z x (EuclideanSpace.single i 1)) i

def test (Z : X n → X n) (V : Set (X n)) : Prop :=
  ContDiff ℝ 1 Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ V ∧ ∀ x, ‖Z x‖ ≤ 1

def perimeterIn (E V : Set (X n)) : ENNReal :=
  ⨆ Z : X n → X n, ⨆ _ : test Z V, ENNReal.ofReal (∫ x in E, divField Z x)

def perimeter (E : Set (X n)) := perimeterIn E univ
def finitePerimeter (E : Set (X n)) : Prop := MeasurableSet E ∧ perimeter E < ⊤
def body (K : Set (X n)) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def adm (v : ℝ) (E : Set (X n)) : Prop :=
  0 < v ∧ finitePerimeter E ∧ volume E = ENNReal.ofReal v

def potential (g : X n → ℝ) : Prop :=
  ConvexOn ℝ univ g ∧ ∀ C : ℝ, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → C ≤ g x

/-- For a finite convex coercive potential use its infimum as the lower bound.
The last term is a real number on every admissible set. -/
def energy (g : X n → ℝ) (E : Set (X n)) : EReal :=
  let c := sInf (Set.range g)
  (perimeter E : EReal) +
    ((∫⁻ x in E, ENNReal.ofReal (g x - c)) : EReal) + ((c * (volume E).toReal : ℝ) : EReal)

def minimizer (g : X n → ℝ) (v : ℝ) (K : Set (X n)) : Prop :=
  adm v K ∧ energy g K < ⊤ ∧ ⊥ < energy g K ∧
    ∀ E : Set (X n), adm v E → energy g K ≤ energy g E

def coupling (K E : Set (X n)) (π : Measure (X n × X n)) : Prop :=
  IsFiniteMeasure π ∧ π.map Prod.fst = volume.restrict K ∧ π.map Prod.snd = volume.restrict E

def normal (φ : X n → ℝ) (x : X n) : X n := ‖gradient φ x‖⁻¹ • gradient φ x

/-- A defining function negative on the inner side. Its unit normal has
zero normal-normal derivative component, so the ambient trace gives H. -/
def stationary (g : X n → ℝ) (K : Set (X n)) (c : ℝ) : Prop :=
  body K ∧ finitePerimeter K ∧ ∀ x ∈ frontier K, ∃ V : Set (X n), ∃ φ : X n → ℝ,
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ φ x = 0 ∧
    (∀ y ∈ V, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
    (∀ w : X n, w ≠ 0 → inner ℝ (normal φ x) w = 0 →
      0 < inner ℝ (fderiv ℝ (normal φ) x w) w) ∧
    divField (normal φ) x + g x = c

def linearCost (g : X n → ℝ) (z : X n × X n) : ℝ :=
  inner ℝ (gradient g z.1) (z.2 - z.1)

def comparison (n : ℕ) : Prop :=
  2 ≤ n → ∀ (g : X n → ℝ) (K : Set (X n)) (c : ℝ),
    ContDiff ℝ ∞ g → ConvexOn ℝ univ g → stationary g K c →
    ∀ E : Set (X n), Bornology.IsBounded E → finitePerimeter E → volume E = volume K →
      ∃ π : Measure (X n × X n), coupling K E π ∧ Integrable (linearCost g) π ∧
        0 ≤ (perimeter E).toReal - (perimeter K).toReal + ∫ z, linearCost g z ∂π

def bregman (g : X n → ℝ) (K E : Set (X n)) : ENNReal :=
  ⨅ π : Measure (X n × X n), ⨅ _ : coupling K E π,
    ∫⁻ z, ENNReal.ofReal (g z.2 - g z.1 - linearCost g z) ∂π

def translate (K E : Set (X n)) : Prop :=
  ∃ a : X n, E =ᵐ[volume] ((fun x => x + a) '' K)

/-- The general-potential part of T1. The uniform convexity estimates
and optimality statements are separate obligations in the registry. -/
def generalDrops (n : ℕ) : Prop :=
  2 ≤ n → ∀ (g : X n → ℝ) (v : ℝ), potential g → 0 < v →
  ∃ K : Set (X n), body K ∧ minimizer g v K ∧
    (∀ E, adm v E → energy g K + (bregman g K E : EReal) ≤ energy g E ∧
      (energy g E < ⊤ → (energy g K + (bregman g K E : EReal) = energy g E ↔ translate K E))) ∧
    (∀ E, minimizer g v E → translate K E ∧
      (StrictConvexOn ℝ univ g → E =ᵐ[volume] K))

/-- Infimum at fixed volume. Real powers and distances use unnormalized mass. -/
def profile (g : X n → ℝ) (v : ℝ) : EReal :=
  ⨅ E : Set (X n), ⨅ _ : adm v E, energy g E

def uniform (g : X n → ℝ) (m : ℝ) : Prop :=
  0 < m ∧ ContDiff ℝ ∞ g ∧ ∀ x h : X n,
    m * ‖h‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient g) x h) h

def convexMin (g : X n → ℝ) (v : ℝ) (K : Set (X n)) : Prop :=
  body K ∧ volume K = ENNReal.ofReal v ∧
    ∀ E : Set (X n), body E → volume E = ENNReal.ofReal v → energy g K ≤ energy g E

/-- P3 includes every optimal body. The minimization class in convexMin
does not assume that the bodies have finite perimeter. -/
def candidate (n : ℕ) : Prop :=
  2 ≤ n → ∀ (g : X n → ℝ) (m v : ℝ), uniform g m → 0 < v →
    (∃ K, convexMin g v K) ∧ (∀ K, convexMin g v K → ∃ c, stationary g K c)

def squareCost (K E : Set (X n)) : ENNReal :=
  ⨅ π : Measure (X n × X n), ⨅ _ : coupling K E π,
    ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π

def asymmetry (K E : Set (X n)) : ℝ :=
  ⨅ a : X n, (volume (symmDiff E ((fun x => x + a) '' K))).toReal

def center (E : Set (X n)) : X n :=
  (volume E).toReal⁻¹ • ∫ y in E, y

def centeredCost (K E : Set (X n)) : ENNReal :=
  ⨅ π : Measure (X n × X n), ⨅ _ : coupling K E π,
    ∫⁻ z, ENNReal.ofReal ‖z.2 - center E - z.1‖ ∂π

def correlation (g : X n → ℝ) (K E : Set (X n)) : ℝ :=
  sSup {r | ∃ π : Measure (X n × X n), coupling K E π ∧
    r = ∫ z, inner ℝ (gradient g z.1) z.2 ∂π}

def gap (g : X n → ℝ) (K E : Set (X n)) : ℝ :=
  (perimeter E).toReal - (perimeter K).toReal +
    correlation g K E - correlation g K K

/-- T8. All competitors have finite first moment. Their potential integral
need not be finite. -/
def stability (n : ℕ) : Prop :=
  2 ≤ n → ∀ (g : X n → ℝ) (m v : ℝ) (K : Set (X n)),
    uniform g m → 0 < v → convexMin g v K → center K = 0 →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ E, adm v E → IntegrableOn id E volume →
        c * (asymmetry K E)^2 ≤ gap g K E ∧
        centeredCost K E ≤ ENNReal.ofReal (C * (Real.sqrt (gap g K E) + gap g K E))) ∧
      (∀ a c : ℝ, 0 < a → a < 2 → 0 < c →
        ∃ E, adm v E ∧ IntegrableOn id E volume ∧
          gap g K E < c * Real.rpow (asymmetry K E) a)

/-- Smooth quantitative part of T1. Sharpness of the mass-transport
constant is the separate uniform assertion below. -/
def quantitativeDrops (n : ℕ) : Prop :=
  2 ≤ n → ∀ (g : X n → ℝ) (m v : ℝ) (K : Set (X n)), uniform g m → 0 < v →
    body K → minimizer g v K → (∃ t, stationary g K t) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ E, adm v E →
      profile g v + ((ENNReal.ofReal (m / 2) * squareCost K E : ENNReal) : EReal) ≤ energy g E ∧
      energy g K + (bregman g K E : EReal) +
        ((c * (asymmetry K E)^2 : ℝ) : EReal) ≤ energy g E

def sharpCoefficient (n : ℕ) : Prop :=
  2 ≤ n → ∀ m v a : ℝ, 0 < m → 0 < v → m / 2 < a →
    ∃ (g : X n → ℝ) (K E : Set (X n)), uniform g m ∧ body K ∧ minimizer g v K ∧
      adm v E ∧ energy g E <
        profile g v + ((ENNReal.ofReal a * squareCost K E : ENNReal) : EReal)

end Crossing.Model

