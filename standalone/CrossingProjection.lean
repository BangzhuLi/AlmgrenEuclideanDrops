import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
Bangzhu Li · Paper I v5.2 · Crossing-path conjecture
Lean 4.34.0 with Mathlib 5ed2965256430c3649e86755f9576b54eca72435.
This file stands alone. It imports only Mathlib. It combines the two
introductory modules, so use it separately from the main proof package.

Is C_(n+1) = D_n for every n ≥ 1? A proof or a counterexample would be
welcome, in particular for n = 4. The six lemmas below concern the grid
calculation only. The question at the end is a proposition, with neither
a proof nor an axiom. The formalization was generated with AI assistance.
-/

noncomputable section
open Finset
open scoped Classical
namespace OrderedProjection
variable {n T : ℕ}

/-- Entries 0,...,T-1 encode 1,...,T by shifting every coordinate by one. -/
abbrev Tuple (n T : ℕ) := {x : Fin n → Fin T // StrictMono x}

def erase (i : Fin n) (x : Tuple n T) (j : {j : Fin n // j ≠ i}) : Fin T :=
  x.val j.val

def projection (A : Finset (Tuple n T)) (i : Fin n) := A.image (erase i)

def cost (A : Finset (Tuple n T)) : ℕ := ∑ i : Fin n, (projection A i).card

def ratio (A : Finset (Tuple n T)) : ℝ := (T : ℝ) * cost A / A.card

/-- One infimum over all pairs, with no empty inner family. -/
def D (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (T : ℕ) (_ : n ≤ T) (A : Finset (Tuple n T)), A.Nonempty ∧ r = ratio A}

theorem grid_ratio (A : Finset (Tuple n T)) (hn : 0 < n) (hT : n ≤ T) (ha : A.Nonempty) :
    ((cost A : ℝ) / (T : ℝ) ^ (n-1)) / ((A.card : ℝ) / (T : ℝ) ^ n) = ratio A := by
  have h : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hn hT))
  have h' : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (card_pos.mpr ha))
  unfold ratio
  rw [show (T : ℝ)^n = (T : ℝ)^(n-1) * T by
    rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp

def fiber (A : Finset (Tuple n T)) (i : Fin n) (y : {j : Fin n // j ≠ i} → Fin T) :
    Finset ℤ :=
  (A.filter (fun x => erase i x = y)).image (fun x => ((x.val i).val : ℤ))

theorem fiber_nonempty (A : Finset (Tuple n T)) (i : Fin n) {y} (hy : y ∈ projection A i) :
    (fiber A i y).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact ⟨_, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩

def boundary (I : Finset ℤ) : ℕ :=
  (I.filter (fun z => z-1 ∉ I)).card + (I.filter (fun z => z+1 ∉ I)).card

def consecutive (I : Finset ℤ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ c : ℤ, a ≤ c → c ≤ b → c ∈ I

theorem two_faces {I : Finset ℤ} (hi : I.Nonempty) : 2 ≤ boundary I := by
  have hl : I.min' hi - 1 ∉ I := by
    intro h
    have := I.min'_le _ h
    omega
  have hr : I.max' hi + 1 ∉ I := by
    intro h
    have := I.le_max' _ h
    omega
  exact Nat.add_le_add (card_pos.mpr ⟨_,mem_filter.mpr ⟨I.min'_mem hi,hl⟩⟩)
    (card_pos.mpr ⟨_,mem_filter.mpr ⟨I.max'_mem hi,hr⟩⟩)


theorem consecutive_faces {I : Finset ℤ} (hi : I.Nonempty) (hc : consecutive I) :
    boundary I = 2 := by
  have hl : I.filter (fun z => z-1 ∉ I) = {I.min' hi} := by
    ext z
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz,hn⟩
      have le : I.min' hi ≤ z := I.min'_le _ hz
      by_contra h
      exact hn (hc _ (I.min'_mem hi) _ hz _ (by omega) (by omega))
    · rintro rfl
      refine ⟨I.min'_mem hi, ?_⟩
      intro hm
      have := I.min'_le _ hm
      omega
  have hr : I.filter (fun z => z+1 ∉ I) = {I.max' hi} := by
    ext z
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hz,hn⟩
      have le : z ≤ I.max' hi := I.le_max' _ hz
      by_contra h
      exact hn (hc _ hz _ (I.max'_mem hi) _ (by omega) (by omega))
    · rintro rfl
      refine ⟨I.max'_mem hi, ?_⟩
      intro hm
      have := I.le_max' _ hm
      omega
  unfold boundary
  rw [hl,hr,card_singleton,card_singleton]

def faces (A : Finset (Tuple n T)) : ℕ :=
  ∑ i : Fin n, ∑ y ∈ projection A i, boundary (fiber A i y)

theorem faces_lower (A : Finset (Tuple n T)) : 2 * cost A ≤ faces A := by
  unfold cost faces
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ = ∑ _y ∈ projection A i, (2 : ℕ) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun _ hy => two_faces (fiber_nonempty A i hy)

theorem faces_equal (A : Finset (Tuple n T))
    (h : ∀ (i : Fin n) (y), y ∈ projection A i → consecutive (fiber A i y)) :
    faces A = 2 * cost A := by
  unfold cost faces
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _y ∈ projection A i, (2 : ℕ) := Finset.sum_congr rfl fun y hy =>
      consecutive_faces (fiber_nonempty A i hy) (h i y hy)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

#print axioms grid_ratio
#print axioms fiber_nonempty
#print axioms two_faces
#print axioms consecutive_faces
#print axioms faces_lower
#print axioms faces_equal

end OrderedProjection
end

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
