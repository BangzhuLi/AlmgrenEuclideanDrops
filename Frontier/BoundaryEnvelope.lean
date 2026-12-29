module

public import Frontier.Envelope
public import Frontier.Short
public import Frontier.Plane
public import Frontier.UniquePlane
public import Mathlib.Analysis.Convex.StrictCombination

@[expose] public section

/-! Extremal boundary values and compression onto an exposed contact set. -/
open Set
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} {x : X}

/-- At a boundary point of a strictly convex body the optimal
representation is concentrated at the point itself. -/
theorem envelope_on_frontier (hk : IsCompact K) (hc : StrictConvex ℝ K)
    (hx : x ∈ frontier K) : envelope K x = obstacle x := by
  obtain ⟨k,w,p,hw,hm,hp,hbar,he⟩ :=
    LiMath.Geometry.positive_graph_combination
      (bottom_spec hk (obstacle_continuous K) (hk.isClosed.frontier_subset hx)).1
  have hs (i : Fin (k+1)) : p i = p 0 := by
    by_contra h
    have hi := hc.sum_mem_interior (w := w) (z := p) (fun j _ => (hw j).le) hm
      (Finset.mem_univ i) (Finset.mem_univ 0) h (hw i).ne' (hw 0).ne' (fun j _ => hp j)
    exact hx.2 (hbar ▸ hi)
  have hx0 : p 0 = x := by
    simpa only [hs, ← Finset.sum_smul, hm, one_smul] using hbar
  have heq (i : Fin (k+1)) : p i = x := (hs i).trans hx0
  change (∑ i, w i * obstacle (p i)) = envelope K x at he
  simpa only [heq, ← Finset.sum_mul, hm, one_mul] using he.symm

theorem envelope_support (hk : IsCompact K) (hc : Convex ℝ K) (hx : x ∈ interior K) :
    ∃ v : X, ∀ y ∈ K, envelope K x + inner ℝ v (y-x) ≤ envelope K y :=
  supporting_plane (envelope_convex hk hc)
    (fun y hy => (envelope_le hk _ hy).trans (by linarith only [sq_nonneg ‖y‖])) hx

theorem envelope_support_unique [Nontrivial X] (hk : IsCompact K) (hc : Convex ℝ K)
    (hx : x ∈ interior K) (N : X → X) (hN : ∀ y n, Outer K y n → N y = n) :
    ∃! v : X, ∀ y ∈ K, envelope K x + inner ℝ v (y-x) ≤ envelope K y := by
  obtain ⟨v,hv⟩ := envelope_support hk hc hx
  have h := interior_subset hx
  exact ⟨v,hv,fun v' hv' => unique_slope_of_outer (envelope_le hk) h
    (envelope_attained hk h) (envelope_strict hk hc hx) N hN hv' hv⟩

/-- Use the exposed set in the original space, saving one point over
a direct application of Carathéodory in the graph space. -/
theorem short_boundary_minimum [Nontrivial X] (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : x ∈ interior K) :
    ∃ (k : ℕ) (w : Fin (k+1) → ℝ) (p : Fin (k+1) → X),
      k ≤ Module.finrank ℝ X ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, p i ∈ frontier K) ∧ (∑ i, w i • p i) = x ∧
      (∑ i, w i * obstacle (p i)) = envelope K x ∧ AffineIndependent ℝ p := by
  have hx := interior_subset hi
  obtain ⟨v,hs⟩ := envelope_support hk hc hi
  let u : X → X := fun _ => v
  let A : X → ℝ := fun y => envelope K x + inner ℝ v (y-x)
  have hA : A x = envelope K x := by simp [A]
  have hsup : Supports A u K := by
    intro y _ z _
    simp only [A,u,inner_sub_right]
    exact le_of_eq (by ring)
  have hobs : ∀ y ∈ K, A y ≤ -(‖y‖^2)/2 :=
    fun y hy => (hs y hy).trans (envelope_le hk y hy)
  let S := {y | y ∈ frontier K ∧ slack A u x y = 0}
  obtain ⟨k,w,p,hw,hm,hp,hbar,hval⟩ := envelope_attained hk hx
  have he : ∑ i, w i * obstacle (p i) = envelope K x := by
    simp only [obstacle, neg_div, mul_neg, Finset.sum_neg_distrib]
    linarith only [hval]
  have hz (i : Fin (k+1)) : p i ∈ S :=
    ⟨optimal_frontier hk hc w p hw hm hp hbar he i,
      contacts_equal hsup hobs hx w p hw hm hp hbar (by rwa [hA]) i⟩
  have hmem : x ∈ convexHull ℝ S := by
    rw [← hbar]
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => (hw i).le) hm
      (fun i _ => subset_convexHull ℝ S (hz i))
  obtain ⟨l,a,q,hsize,ha,h1,hq,hxq,hind⟩ := short_combination hmem
  refine ⟨l,a,q,hsize,ha,h1,fun i => (hq i).1,hxq,?_,hind⟩
  have h0 := weighted_slack A u a q h1 hxq
  simp only [fun i => (hq i).2, mul_zero, Finset.sum_const_zero, hA] at h0
  simp only [obstacle, neg_div, mul_neg, Finset.sum_neg_distrib]
  linarith only [h0]

end Crossing.Contact
end
