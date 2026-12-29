module

public import OrderedProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
The circular crossing-path question. This module defines a proposition.
It neither assumes the conjecture nor proves the existence of either limit.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace CrossingQuestion

abbrev Family (N : ℕ) := Finset (Finset (Fin N))

/-- The clockwise list is v₁,w₁,...,vₖ₋₁,wₖ₋₁,vₖ,...,vᵣ.
At time t the first t original vertices have been replaced. In zero-based
slot i the original position is i + min i (k-1), the replacement 2*i+1. -/
def pathEdge {N : ℕ} (k r t : ℕ) (a : Fin N) (x : ℕ → Fin N) : Finset (Fin N) :=
  (Finset.range r).image fun i =>
    a + x (if i < t then 2 * i + 1 else i + min i (k - 1))

/-- The first r+k-1 entries are strictly increasing before a common cyclic
shift (addition in Fin N). Only membership of the k specified edges matters.
The tail of x is unused. -/
def ContainsPath {N : ℕ} (k r : ℕ) (H : Family N) : Prop :=
  ∃ (a : Fin N) (x : ℕ → Fin N), StrictMonoOn x (Set.Iio (r + k - 1)) ∧
    ∀ t : ℕ, t < k → pathEdge k r t a x ∈ H

/-- The empty family is admissible for 2 ≤ k ≤ r, so the finite supremum
is the maximum number of edges of a path-free r-uniform family. -/
def ex (k r N : ℕ) : ℕ :=
  (Finset.univ.filter fun H : Family N =>
    (∀ e ∈ H, e.card = r) ∧ ¬ ContainsPath k r H).sup Finset.card

/-- Cₖ = c, including existence of each inner limit for r ≥ k.
The values of d below k do not affect the outer limit. -/
def HasConstant (k : ℕ) (c : ℝ) : Prop :=
  2 ≤ k ∧ ∃ d : ℕ → ℝ,
    (∀ r : ℕ, k ≤ r →
      Tendsto (fun N : ℕ => (ex k r N : ℝ) / (Nat.choose N (r - 1) : ℝ))
        atTop (𝓝 (d r))) ∧
    Tendsto (fun r : ℕ => d r * Real.log (r : ℝ)) atTop (𝓝 c)

/-- Open question: is Cₙ₊₁ the ordered projection infimum D(n)? -/
def ProjectionConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → HasConstant (n + 1) (OrderedProjection.D n)

#check ProjectionConjecture
#print axioms ProjectionConjecture

end CrossingQuestion
