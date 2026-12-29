module

public import Frontier.CollarSpectrum
public import Frontier.CollarJetBound

@[expose] public section

/-! From spectral relative error to the weighted trace and displacement
terms in the collar, with the degenerating factors kept explicit. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

open Crossing.MetricOT
variable {G : Model.X n →L[ℝ] Model.X n} {N A : Module.End ℝ (Model.X n)}
  {j t d : ℝ}

private theorem positive_trace_of_form (h : ∀ v, 0 ≤ inner ℝ (A v) v) :
    0 ≤ LinearMap.trace ℝ (Model.X n) A := by
  have h₁ : (1 : Module.End ℝ (Model.X n)).IsSymmetric := fun _ _ => rfl
  have h₂ (v : Model.X n) : 0 ≤ inner ℝ ((1 : Module.End ℝ (Model.X n)) v) v := by
    rw [Module.End.one_apply,real_inner_self_eq_norm_sq]
    positivity
  simpa only [mul_one] using trace_test_nonneg _ _ h h₁ h₂

theorem relative_trace_bound (h : ∀ v, |inner ℝ (Q v) v - inner ℝ (G v) v| ≤
    t * inner ℝ (G v) v) :
    |LinearMap.trace ℝ (Model.X n) Q.toLinearMap - LinearMap.trace ℝ (Model.X n) G.toLinearMap| ≤
      t * LinearMap.trace ℝ (Model.X n) G.toLinearMap := by
  have h₁ : ∀ v, 0 ≤ inner ℝ ((t • G.toLinearMap - (Q.toLinearMap - G.toLinearMap)) v) v := by
    intro v
    change 0 ≤ inner ℝ (t • G v - (Q v - G v)) v
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,sub_nonneg]
    exact (abs_le.mp (h v)).2
  have h₂ : ∀ v, 0 ≤ inner ℝ ((t • G.toLinearMap + (Q.toLinearMap - G.toLinearMap)) v) v := by
    intro v
    change 0 ≤ inner ℝ (t • G v + (Q v - G v)) v
    rw [inner_add_left,inner_sub_left,real_inner_smul_left]
    linarith only [(abs_le.mp (h v)).1]
  have ha := positive_trace_of_form h₁
  have hb := positive_trace_of_form h₂
  rw [map_sub,map_smul,map_sub,smul_eq_mul] at ha
  rw [map_add,map_smul,map_sub,smul_eq_mul] at hb
  exact abs_le.mpr ⟨by linarith only [hb],sub_nonneg.mp ha⟩

theorem collar_relative_trace (hs : G.toLinearMap.IsSymmetric) (hu : ∀ v, 0 ≤ inner ℝ (G v) v)
    (hc : inverseCost z G ≤ C) (ht : 0 ≤ t)
    (h : ∀ v, |inner ℝ (Q v) v - inner ℝ (G v) v| ≤ t * inner ℝ (G v) v) :
    |collarTrace z Q - collarTrace z G| ≤ 4 * C * t := by
  have hr := pow_nonneg (reciprocalW_pos z).le 3
  have h₁ := h (normal z)
  rw [real_inner_comm (normal z) (Q (normal z)),real_inner_comm (normal z) (G (normal z))] at h₁
  have hq : reciprocalW z^3 * inner ℝ (normal z) (G (normal z)) ≤ C :=
    (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_normal_lt_one _).le)) hr).trans
      ((collar_hessian_le_cost hs hu z (norm_normal_lt_one z).le).trans hc)
  have ht' := (collar_trace_le_cost hs hu z).trans hc
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hd,he⟩ := abs_le.mp (relative_trace_bound h)
  unfold collarTrace
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_left hb hr,
    mul_le_mul_of_nonneg_left hd hr,mul_le_mul_of_nonneg_left he hr,
    mul_le_mul_of_nonneg_left hq ht,mul_le_mul_of_nonneg_left ht' ht]

end Crossing.Contact
end
