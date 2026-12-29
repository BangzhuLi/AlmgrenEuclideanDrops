module

public import Frontier.RollingBall

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

variable {p q u v' : Model.X n}

private theorem inner_spheres_one_side (h : InnerSpheres K r) (hr : 0 < r)
    (hp : Outer K p u) (hq : Outer K q v') :
    r * (1 - inner ℝ v' u) ≤ inner ℝ v' (q-p) := by
  have hx : r • v' + (p - r • u) ∈ K := by
    apply h p u hp
    rw [Metric.mem_closedBall,dist_add_self_left,norm_smul,hq.2.1,mul_one,
      Real.norm_eq_abs,abs_of_pos hr]
  have ht := hq.2.2 _ hx
  rw [inner_sub_right,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hq.2.1] at ht
  rw [inner_sub_right]
  linarith only [ht]

/-- Uniform inner spheres give a Lipschitz bound for the entire set of
outer normals. In particular no point has two different unit normals. -/
theorem inner_spheres_lipschitz (h : InnerSpheres K r) (hr : 0 < r)
    (hp : Outer K p u) (hq : Outer K q v') :
    r * ‖u - v'‖ ≤ ‖p - q‖ := by
  have h₁ := inner_spheres_one_side h hr hp hq
  have h₂ := inner_spheres_one_side h hr hq hp
  have h₃ : r * ‖u - v'‖ ^ 2 ≤ inner ℝ (u-v') (p-q) := by
    rw [norm_sub_sq_real, hp.2.1,hq.2.1,inner_sub_left]
    rw [real_inner_comm u v', ← neg_sub p q, inner_neg_right] at h₁
    linarith only [h₁,h₂]
  by_cases h0 : u - v' = 0
  · rw [h0,norm_zero,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
  calc
    _ = r * ‖u - v'‖ ^ 2 := by ring
    _ ≤ _ := h₃.trans (real_inner_le_norm _ _)

theorem inner_spheres_normal (hk : Model.body K) (h : InnerSpheres K r) (hr : 0 < r) :
    ∃ N : Model.X n → Model.X n, (∀ p ∈ frontier K, Outer K p (N p)) ∧
      (∀ p u, Outer K p u → u = N p) ∧
      ∀ p ∈ frontier K, ∀ q ∈ frontier K, r * ‖N p - N q‖ ≤ ‖p-q‖ := by
  classical
  have he : ∀ p, ∃ u, p ∈ frontier K → Outer K p u := by
    intro x
    by_cases hx : x ∈ frontier K
    · obtain ⟨u,hu⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 hx
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose N hN using he
  refine ⟨N,hN,?_,fun p hp q hq => inner_spheres_lipschitz h hr (hN p hp) (hN q hq)⟩
  intro p u hu
  have hl := inner_spheres_lipschitz h hr hu (hN p (outer_on_frontier hu))
  rw [sub_self,norm_zero] at hl
  by_contra hne
  exact (mul_pos hr (norm_sub_pos_iff.mpr hne)).not_ge hl

end Crossing.Contact
end
