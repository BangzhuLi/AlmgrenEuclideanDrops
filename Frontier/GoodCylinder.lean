import Frontier.CylinderCutoff

/-! Uniform tangential and normal cutoffs. The shape is fixed while centres
and positive scales vary. -/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {v : Model.X n} {r : ℝ} {ψ : ℝ → ℝ} {f : tangentSpace v → ℝ}

structure GoodCylinder (hv : ‖v‖ = 1) (f : tangentSpace v → ℝ) (ψ : ℝ → ℝ) : Prop where
  hf : ContDiff ℝ 1 f
  hψ : ContDiff ℝ 1 ψ
  hfc : HasCompactSupport f
  hψc : HasCompactSupport ψ
  fb : ∀ u, f u ∈ Icc (0:ℝ) 1
  ψb : ∀ t, ψ t ∈ Icc (0:ℝ) 1
  fzero : ∀ u, 2 ≤ ‖u‖ → f u = 0
  ψzero : ∀ t, 2 ≤ |t| → ψ t = 0
  one : ∃ η : ℝ, 0 < η ∧ ∀ t, |t| ≤ η → ψ t = 1

variable {hv : ‖v‖ = 1}

theorem GoodCylinder.ψ_one (g : GoodCylinder hv f ψ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ψ t = 1 := by
  obtain ⟨η,hη,h⟩ := g.one
  filter_upwards [closedBall_mem_nhds (0:ℝ) hη] with t ht
  exact h t (by simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht)

theorem GoodCylinder.range (g : GoodCylinder hv f ψ) (x : Model.X n) (r : ℝ) (y : Model.X n) :
    cylinderCutoff hv x r f ψ y ∈ Icc (0:ℝ) 1 := by
  unfold cylinderCutoff
  exact ⟨mul_nonneg (g.fb _).1 (g.ψb _).1,
    (mul_le_of_le_one_right (g.fb _).1 (g.ψb _).2).trans (g.fb _).2⟩

/-- A scaled distance is bounded by the sum of its two scaled components. -/
theorem dist_le_cylinder_sum (hv : ‖v‖ = 1) (x y : Model.X n) (hr : 0 < r) :
    r⁻¹ * dist y x ≤ ‖r⁻¹ • chartCoordinate hv (y-x)‖ + |r⁻¹ * inner ℝ v (y-x)| := by
  have h := norm_add_le (r⁻¹ • P v (y-x)) ((r⁻¹ * inner ℝ v (y-x)) • v)
  rw [norm_smul (r⁻¹ * inner ℝ v (y-x)) v,Real.norm_eq_abs,hv,mul_one,
    mul_smul,← smul_add,P_apply,sub_add_cancel,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),← dist_eq_norm] at h
  exact h

theorem GoodCylinder.support (g : GoodCylinder hv f ψ) (x : Model.X n) (hr : 0 < r) :
    Function.support (cylinderCutoff hv x r f ψ) ⊆ ball x (4*r) := by
  intro y hy
  have h := mul_ne_zero_iff.mp (show f (r⁻¹ • chartCoordinate hv (y-x)) *
    ψ (r⁻¹ * inner ℝ v (y-x)) ≠ 0 from hy)
  have hf : ‖r⁻¹ • chartCoordinate hv (y-x)‖ < 2 :=
    lt_of_not_ge (fun h' => h.1 (g.fzero _ h'))
  have hψ : |r⁻¹ * inner ℝ v (y-x)| < 2 :=
    lt_of_not_ge (fun h' => h.2 (g.ψzero _ h'))
  rw [mem_ball,mul_comm,← inv_mul_lt_iff₀ hr]
  linarith only [hf,hψ,dist_le_cylinder_sum hv x y hr]

end Crossing.Contact
end
