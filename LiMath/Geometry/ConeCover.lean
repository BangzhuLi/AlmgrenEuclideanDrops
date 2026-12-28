import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact conical covers by simultaneous stratification of scale, position
and direction. No regularity of the radius or the direction field is needed. -/

open Set Metric TopologicalSpace
noncomputable section
namespace LiMath.Geometry

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S : Set X} {δ : ℝ} {w : X}

/-- A fixed-direction secant inequality survives taking the closure. -/
theorem closed_secant_cone
    (h : ∀ x ∈ S, ∀ y ∈ S, |inner ℝ (y - x) w| ≤ δ * dist x y) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, |inner ℝ (y - x) w| ≤ δ * dist x y := by
  intro x hx y hy
  let T := fun (u v : X) => |inner ℝ (v - u) w| ≤ δ * dist u v
  have h₁ (u : X) (hu : u ∈ S) : T u y := by
    have hcl : IsClosed {v | T u v} := isClosed_le
      (((continuous_id.sub continuous_const).inner continuous_const).abs)
      (continuous_const.mul (continuous_const.dist continuous_id))
    exact closure_minimal (show S ⊆ {v | T u v} from fun _ hv => h u hu _ hv) hcl hy
  have hcl : IsClosed {u | T u y} := isClosed_le
    (((continuous_const.sub continuous_id).inner continuous_const).abs)
    (continuous_const.mul (continuous_id.dist continuous_const))
  exact closure_minimal (show S ⊆ {u | T u y} from fun u hu => h₁ u hu) hcl hx

/-- A radius condition at both endpoints is enough. The index type is a
subtype of a countable set, possibly empty. The compact pieces can contain
points outside S. -/
theorem compact_cone_cover [ProperSpace X] {N : X → X} {ρ : X → ℝ}
    (hδ : 0 < δ) (hN : ∀ x ∈ S, ‖N x‖ = 1) (hρ : ∀ x ∈ S, 0 < ρ x)
    (hsec : ∀ x ∈ S, ∀ y ∈ S, dist x y < ρ x → dist x y < ρ y →
      |inner ℝ (y - x) (N x)| ≤ δ * dist x y) :
    ∃ (I : Set (ℕ × ℕ × ℕ)) (K : I → Set X) (v : I → X), S ⊆ ⋃ i, K i ∧
      ∀ i, IsCompact (K i) ∧ ‖v i‖ = 1 ∧
        ∀ x ∈ K i, ∀ y ∈ K i, |inner ℝ (y - x) (v i)| ≤ (2 * δ) * dist x y := by
  classical
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let u := denseSeq X
  have hd : ∀ x : X, ∀ t > (0:ℝ), ∃ k, dist x (u k) < t :=
    Metric.denseRange_iff.mp (denseRange_denseSeq X)
  let P (q : ℕ × ℕ × ℕ) : Set X := {x | x ∈ S ∧ r q.1 < ρ x ∧
    dist x (u q.2.1) < r q.1 / 2 ∧ dist (N x) (u q.2.2) < δ / 2}
  let I := {q | (P q).Nonempty}
  let a : I → X := fun i => i.property.choose
  have ha (i : I) : a i ∈ P i := i.property.choose_spec
  refine ⟨I,fun i => closure (P i),fun i => N (a i),?_,?_⟩
  · intro x hx
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (hρ x hx)
    obtain ⟨j,hj⟩ := hd x (r k / 2) (half_pos (by unfold r; positivity))
    obtain ⟨l,hl⟩ := hd (N x) (δ / 2) (half_pos hδ)
    have hq : x ∈ P (k,j,l) := ⟨hx,hk,hj,hl⟩
    exact mem_iUnion.mpr ⟨⟨(k,j,l),x,hq⟩,subset_closure hq⟩
  · intro i
    have hsub : P i ⊆ ball (u i.val.2.1) (r i.val.1 / 2) := fun _ hx => mem_ball.mpr hx.2.2.1
    refine ⟨(isBounded_ball.subset hsub).isCompact_closure,hN _ (ha i).1,
      closed_secant_cone ?_⟩
    intro x hx y hy
    have hxy : dist x y < r i.val.1 := by
      linarith only [hx.2.2.1,hy.2.2.1,dist_triangle_right x y (u i.val.2.1)]
    have hv : ‖N (a i) - N x‖ ≤ δ := by
      rw [← dist_eq_norm]
      linarith only [(ha i).2.2.2,hx.2.2.2,dist_triangle_right (N (a i)) (N x) (u i.val.2.2)]
    have hc := hsec x hx.1 y hy.1 (hxy.trans hx.2.1) (hxy.trans hy.2.1)
    have ht := (abs_real_inner_le_norm (y-x) (N (a i) - N x)).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    rw [← dist_eq_norm,dist_comm y x,inner_sub_right] at ht
    exact (abs_le.mpr ⟨by linarith only [(abs_le.mp ht).1,(abs_le.mp hc).1],
      by linarith only [(abs_le.mp ht).2,(abs_le.mp hc).2]⟩)

end LiMath.Geometry
end
