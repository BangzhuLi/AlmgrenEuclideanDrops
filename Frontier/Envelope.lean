module

public import Frontier.BoundaryMotion
public import LiMath.Geometry.PositiveGraph
public import LiMath.Geometry.CompactHull

@[expose] public section

/-! R22 §3. The bottom of each vertical fiber of the graph hull.
No supporting planes or boundary regularity enter the construction. -/
open Set
noncomputable section
namespace Crossing.Contact
open LiMath.Geometry

section Graph
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def levels (K : Set X) (g : X → ℝ) (x : X) : Set ℝ :=
  {t | (x,t) ∈ convexHull ℝ ((fun y => (y, g y)) '' K)}

def bottom (K : Set X) (g : X → ℝ) (x : X) : ℝ := sInf (levels K g x)

variable [FiniteDimensional ℝ X] {K : Set X} {g : X → ℝ} {x : X}

theorem bottom_spec (hk : IsCompact K) (hg : ContinuousOn g K) (hx : x ∈ K) :
    IsLeast (levels K g x) (bottom K g x) := by
  let H := convexHull ℝ ((fun y => (y, g y)) '' K)
  have hH : IsCompact H := compact_graph_hull hk hg
  have he : levels K g x = Prod.snd '' (H ∩ {p : X × ℝ | p.1 = x}) := by
    ext t
    constructor
    · intro ht
      exact ⟨(x,t), ⟨ht, rfl⟩, rfl⟩
    · rintro ⟨⟨z,y⟩, ⟨hp, he⟩, rfl⟩
      change z = x at he
      subst z
      exact hp
  have hcomp : IsCompact (levels K g x) := by
    rw [he]
    exact (hH.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  exact hcomp.isLeast_sInf ⟨g x, subset_convexHull ℝ _ ⟨x,hx,rfl⟩⟩

theorem bottom_le (hk : IsCompact K) (hg : ContinuousOn g K) (hx : x ∈ K) :
    bottom K g x ≤ g x :=
  (bottom_spec hk hg hx).2 (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)

theorem bottom_convex (hk : IsCompact K) (hc : Convex ℝ K) (hg : ContinuousOn g K) :
    ConvexOn ℝ K (bottom K g) := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  apply (bottom_spec hk hg (hc hx hy ha hb hab)).2
  exact (convex_convexHull ℝ ((fun z => (z,g z)) '' K))
    (bottom_spec hk hg hx).1 (bottom_spec hk hg hy).1 ha hb hab

theorem bottom_maximal (hk : IsCompact K) (hg : ContinuousOn g K)
    {F : X → ℝ} (hF : ConvexOn ℝ K F) (hl : ∀ y ∈ K, F y ≤ g y) (hx : x ∈ K) :
    F x ≤ bottom K g x := by
  have hs : ((fun y => (y,g y)) '' K) ⊆ {p : X × ℝ | p.1 ∈ K ∧ F p.1 ≤ p.2} := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hy, hl y hy⟩
  exact (convexHull_min hs hF.convex_epigraph (bottom_spec hk hg hx).1).2

end Graph

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {x : X}

def obstacle (x : X) : ℝ := -(‖x‖^2) / 2

def envelope (K : Set X) : X → ℝ := bottom K obstacle

omit [InnerProductSpace ℝ X] in
theorem obstacle_continuous (K : Set X) : ContinuousOn obstacle K := by
  unfold obstacle
  fun_prop

variable [FiniteDimensional ℝ X]

theorem envelope_le (hk : IsCompact K) (x : X) (hx : x ∈ K) :
    envelope K x ≤ -(‖x‖^2)/2 := bottom_le hk (obstacle_continuous K) hx

theorem envelope_convex (hk : IsCompact K) (hc : Convex ℝ K) :
    ConvexOn ℝ K (envelope K) := bottom_convex hk hc (obstacle_continuous K)

theorem envelope_greatest (hk : IsCompact K) {F : X → ℝ} (hF : ConvexOn ℝ K F)
    (hl : ∀ y ∈ K, F y ≤ -(‖y‖^2)/2) (hx : x ∈ K) : F x ≤ envelope K x :=
  bottom_maximal hk (obstacle_continuous K) hF hl hx

/-- Produces the existing L06 data at every point, including boundary points. -/
theorem envelope_attained (hk : IsCompact K) (hx : x ∈ K) :
    Attained K (envelope K) x := by
  obtain ⟨k,w,p,hw,hm,hp,hbar,he⟩ :=
    positive_graph_combination (bottom_spec hk (obstacle_continuous K) hx).1
  refine ⟨k,w,p,hw,hm,hp,hbar,?_⟩
  change (∑ i, w i * obstacle (p i)) = envelope K x at he
  rw [← he]
  simp only [obstacle, neg_div, mul_neg, Finset.sum_neg_distrib, neg_add_cancel]

omit [FiniteDimensional ℝ X] in
/-- Quantitative exclusion of interior contacts from any convex minorant. -/
theorem minorant_gap {F : X → ℝ} (hc : ConvexOn ℝ K F)
    (hl : ∀ y ∈ K, F y ≤ -(‖y‖^2)/2) {v : X}
    (hp : x + v ∈ K) (hm : x - v ∈ K) : F x + ‖v‖^2/2 ≤ -(‖x‖^2)/2 := by
  have mid : (1/2 : ℝ) • (x+v) + (1/2 : ℝ) • (x-v) = x := by
    rw [← smul_add, show x+v+(x-v) = (2:ℝ) • x by rw [two_smul]; abel,
      smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]
  have h := hc.2 hp hm (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [mid,smul_eq_mul,smul_eq_mul] at h
  linarith only [h,hl _ hp,hl _ hm,parallelogram_law_with_norm ℝ x v]

theorem envelope_strict [Nontrivial X] (hk : IsCompact K) (hc : Convex ℝ K)
    (hx : x ∈ interior K) : envelope K x < obstacle x := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨v,hv⟩ := exists_norm_eq X (half_pos hε).le
  have hp : x + v ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
    exact half_lt_self hε)
  have hm : x - v ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, hv]
    exact half_lt_self hε)
  have h := minorant_gap (envelope_convex hk hc) (envelope_le hk) hp hm
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by rw [hv]; positivity)) h

/-- Any strictly positive optimal representation uses only frontier points. -/
theorem optimal_frontier [Nontrivial X] (hk : IsCompact K) (hc : Convex ℝ K)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (p : ι → X)
    (hw : ∀ i, 0 < w i) (hm : ∑ i, w i = 1) (hp : ∀ i, p i ∈ K)
    (hb : ∑ i, w i • p i = x) (hv : ∑ i, w i * obstacle (p i) = envelope K x)
    (i : ι) : p i ∈ frontier K := by
  refine ⟨subset_closure (hp i), ?_⟩
  intro hi
  have hj := (envelope_convex hk hc).map_sum_le (w := w) (p := p)
    (fun j _ => (hw j).le) hm (fun j _ => hp j)
  simp only [hb,smul_eq_mul] at hj
  have ht : ∑ j, w j * envelope K (p j) < ∑ j, w j * obstacle (p j) :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (envelope_le hk _ (hp j)) (hw j).le)
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (envelope_strict hk hc hi) (hw i)⟩
  exact (not_lt_of_ge hj) (ht.trans_eq hv)

/-- The competitor set includes zero weights and arbitrary finite lengths. -/
def boundaryValues (K : Set X) (x : X) : Set ℝ :=
  {t | ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ frontier K) ∧
    (∑ i, w i • p i) = x ∧ -(∑ i, w i * ‖p i‖^2)/2 = t}

/-- R22 §3, formula (envelope). The minimum is attained on the boundary. -/
theorem boundary_minimum [Nontrivial X] (hk : IsCompact K) (hc : Convex ℝ K)
    (hx : x ∈ K) : IsLeast (boundaryValues K x) (envelope K x) := by
  constructor
  · obtain ⟨k,w,p,hw,hm,hp,hbar,he⟩ :=
      positive_graph_combination (bottom_spec hk (obstacle_continuous K) hx).1
    refine ⟨k+1,w,p,fun i => (hw i).le,hm,
      optimal_frontier hk hc w p hw hm hp hbar he,hbar,?_⟩
    change (∑ i, w i * obstacle (p i)) = envelope K x at he
    simpa only [obstacle, neg_div, mul_neg, ← mul_div_assoc, Finset.sum_neg_distrib,
      ← Finset.sum_div] using he
  · rintro _ ⟨n,w,p,hw,hm,hp,hbar,rfl⟩
    have hmK (j : Fin n) : p j ∈ K := hk.isClosed.frontier_subset (hp j)
    have hj := (envelope_convex hk hc).map_sum_le (w := w) (p := p)
      (fun i _ => hw i) hm (fun i _ => hmK i)
    simp only [hbar,smul_eq_mul] at hj
    have he : ∑ i, w i * envelope K (p i) ≤ ∑ i, w i * obstacle (p i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (envelope_le hk _ (hmK i)) (hw i)
    simpa only [obstacle, neg_div, mul_neg, ← mul_div_assoc, Finset.sum_neg_distrib,
      ← Finset.sum_div] using hj.trans he

end Crossing.Contact
end
