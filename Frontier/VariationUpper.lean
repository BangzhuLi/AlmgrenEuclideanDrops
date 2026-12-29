module

public import Frontier.VariationSupport

@[expose] public section
/-! A quadratic enclosure of the convex hull of a displaced boundary.
Only the original body needs a rolling radius. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open scoped Pointwise
variable {φ : Model.X n → ℝ} {M A : ℝ}

/-- Use a bound on the double unit neighbourhood for movable base points. -/
theorem concave_collar_bounds (hk : Model.body K) (hφ : Continuous φ)
    (hf : ConcaveOn ℝ univ φ) :
    ∃ M : ℝ, 0 < M ∧ (∀ p ∈ frontier K, |φ p| ≤ M) ∧
      ∀ p ∈ K + closedBall (0 : Model.X n) 1, ∀ x, φ x - φ p ≤ (2*M) * ‖x-p‖ := by
  let S := K + closedBall (0 : Model.X n) 1
  have hc : IsCompact S := hk.1.add (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := (hc.add (isCompact_closedBall (0 : Model.X n) 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  have h (y) (hy : y ∈ S + closedBall (0 : Model.X n) 1) : |φ y| ≤ max C 1 :=
    (Real.norm_eq_abs _).symm.trans_le ((hC _ hy).trans (le_max_left _ _))
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_,fun _ hp x =>
    concave_growth_of_unit_bound hf h hp x⟩
  intro p hp
  exact h _ (mem_add.mpr ⟨p,mem_add.mpr ⟨p,hk.1.isClosed.frontier_subset hp,0,
    by simp,add_zero _⟩,0,by simp,add_zero _⟩)

/-- A unit outer normal translates the signed support exactly along its ray. -/
theorem variation_generator (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : p ∈ frontier K)
    (ht : 0 ≤ t) (hb : |φ p| ≤ M) (hm : t*M ≤ r) :
    let z := p + (t*φ p) • gradient (signedSupport K) p
    signedSupport K z = t * φ p ∧ ‖z-p‖ ≤ t*M := by
  have hz := signedSupport_frontier hn hk hp
  have hu := (signed_collar hn hk hr hs).2.1 p (show -(r/2) < signedSupport K p by
    rw [hz]; linarith)
  have ho : Outer K p (gradient (signedSupport K) p) := by
    simpa only [hz,zero_smul,sub_zero] using signedMax_outer hk hu
  have hd := mul_le_mul_of_nonneg_left hb ht
  have ha : |t*φ p| ≤ t*M := by rwa [abs_mul,abs_of_nonneg ht]
  refine ⟨(signedSupport_normal_ray hn hk hr hs ho (abs_le.mp (ha.trans hm)).1).1,?_⟩
  simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hu.1,mul_one] using ha

theorem variation_sublevel_convex (hn : 1 ≤ n) (hk : Model.body K)
    (hf : ConcaveOn ℝ univ φ) (ht : 0 ≤ t) (a : ℝ) :
    Convex ℝ {x | signedSupport K x - t * φ x ≤ a} := by
  intro x hx y hy b c hb hc hs
  have hd := (signedSupport_convex hn hk).2 (mem_univ x) (mem_univ y) hb hc hs
  have hp := hf.2 (mem_univ x) (mem_univ y) hb hc hs
  simp only [smul_eq_mul] at hd hp
  change signedSupport K x - t * φ x ≤ a at hx
  change signedSupport K y - t * φ y ≤ a at hy
  change signedSupport K _ - t * φ _ ≤ a
  linarith only [hd,mul_le_mul_of_nonneg_left hp ht,mul_le_mul_of_nonneg_left hx hb,
    mul_le_mul_of_nonneg_left hy hc,congrArg (· * a) hs]

theorem variation_subset_sublevel (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hf : ConcaveOn ℝ univ φ)
    (hM : 0 < M) (hb : ∀ p ∈ frontier K, |φ p| ≤ M)
    (hl : ∀ p ∈ K + closedBall (0 : Model.X n) 1, ∀ x, φ x - φ p ≤ (2*M) * ‖x-p‖)
    (ht : 0 ≤ t) (hm : t*M ≤ r) (h1 : t*M ≤ 1) (hA : 2*M*M ≤ A) :
    normalVariation K φ t ⊆ {x | signedSupport K x - t * φ x ≤ A*t^2} := by
  refine convexHull_min ?_ (variation_sublevel_convex hn hk hf ht _)
  rintro _ ⟨p,hp,rfl⟩
  let z := p + (t * φ p) • gradient (signedSupport K) p
  obtain ⟨he,hd⟩ := variation_generator hn hk hr hs hp ht (hb p hp) hm
  have hz : z ∈ K + closedBall (0 : Model.X n) 1 :=
    mem_add.mpr ⟨p,hk.1.isClosed.frontier_subset hp,z-p,by
      rw [mem_closedBall,dist_zero_right]; exact hd.trans h1,add_sub_cancel _ _⟩
  have h := hl z hz p
  rw [norm_sub_rev] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  change signedSupport K z - t * φ z ≤ A*t^2
  change signedSupport K z = _ at he
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h' ht,mul_le_mul_of_nonneg_right hA (sq_nonneg t)]


end Crossing.Contact
end
