import Frontier.PairedFlux

/-! No boundary data are required for the absolute value conclusion.
The input is the pointwise norm bound in all slope and space variables. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n}
  {T : ℕ → Model.X n × Model.X n → Model.X n}
  {ψ φ : Model.X n → ℝ}
  {U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {C A B R : ℝ} {L : ℝ≥0} {f : Model.X n → ℝ}

theorem flux_family_absolute (hn : 1 ≤ n)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (hT : ∀ j, FluxTest (T j) C A B)
    (hb : ∀ j z y, ‖T j (z,y)‖ ≤ C * (1-‖normal z‖))
    (hφ : ConvexOn ℝ univ φ)
    (hpair : ∀ᵐ y ∂volume.restrict E, DifferentiableAt ℝ φ (gradient ψ y) ∧
      gradient φ (gradient ψ y) = y)
    (hU : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (U y) y)
    (hl : ∀ᵐ y ∂volume.restrict E, Tendsto
      (fun j => fluxTrace (T j) (gradient ψ y) y (U y)) atTop (𝓝 (f y))) :
    IntegrableOn f E ∧ |∫ y in E, f y| ≤ C * inverseLoss E ψ U := by
  obtain ⟨σ,hs⟩ := exists_fluxBoundary hn he hv
  have hc : 0 ≤ C := by
    have h₀ := (norm_nonneg _).trans (hb 0 0 0)
    exact nonneg_of_mul_nonneg_left h₀ (sub_pos.mpr (norm_normal_lt_one _))
  have hx (j : ℕ) (z y ν : Model.X n) (hν : ‖ν‖ = 1) :
      |inner ℝ ν (T j (z,y))| ≤ C * (1-inner ℝ ν (normal z)) := by
    have hi := abs_real_inner_le_norm ν (T j (z,y))
    have hj := (le_abs_self _).trans (abs_real_inner_le_norm ν (normal z))
    rw [hν,one_mul] at hi hj
    exact hi.trans ((hb j z y).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hj _) hc))
  have h₁ := flux_family_paired hn hs he hv (k := fun _ => 0) measurable_const
    (R := 0) (fun _ => by simp) hT (fun j z y ν hν => by
      rw [zero_sub]
      exact (neg_le_abs _).trans (hx j z y ν hν)) hφ hpair hU hl
  have h₂ := flux_family_paired hn hs he hv (k := fun _ => 0) measurable_const
    (R := 0) (fun _ => by simp) (T := fun j => -(T j)) (fun j => (hT j).neg)
    (fun j z y ν hν => by
      rw [Pi.neg_apply,inner_neg_right,zero_sub,neg_neg]
      exact (le_abs_self _).trans (hx j z y ν hν)) hφ hpair hU (f := fun y => -f y)
    (hl.mono fun y hy => by simp only [fluxTrace_neg]; exact hy.neg)
  refine ⟨h₁.fint,abs_le.mpr ?_⟩
  have h₃ := h₁.slack
  have h₄ := h₂.slack
  rw [integral_zero] at h₃
  rw [integral_zero,integral_neg] at h₄
  unfold inverseLoss
  constructor <;> linarith only [h₃,h₄]

end Crossing.Contact
end
