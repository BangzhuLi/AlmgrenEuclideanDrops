module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Frontier.LayerBudgetDensity
public import Frontier.LayerClip
public import Frontier.DirectionalCost

@[expose] public section

/-! The regular part of the inverse flux. The two derivatives are
evaluated independently, without any derivative of a limiting BV map. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)}
  {V q p : Model.X n → Model.X n} {τ s ψ φ Φ β J : Model.X n → ℝ}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {L R : ℝ≥0}
  {y z : Model.X n} {A B C w : ℝ} {D : Model.X n →L[ℝ] ℝ}
  {Q : Model.X n →L[ℝ] Model.X n}

theorem layerFluxDensity_tendsto
    {z' : ℕ → Model.X n} {w' : ℕ → ℝ} {D' : ℕ → Model.X n →L[ℝ] ℝ}
    {Q' : ℕ → Model.X n →L[ℝ] Model.X n}
    (hz : Tendsto z' atTop (𝓝 z)) (hw : Tendsto w' atTop (𝓝 w))
    (hD : Tendsto D' atTop (𝓝 D)) (hQ : Tendsto Q' atTop (𝓝 Q)) :
    Tendsto (fun i => layerFluxDensity τ y (z' i) (w' i) (D' i) (Q' i)) atTop
      (𝓝 (layerFluxDensity τ y z w D Q)) := by
  have hn := (normal_C1.continuous.tendsto _).comp hz
  have ht := ((inverseCost_continuous _).tendsto _).comp (hz.prodMk_nhds hQ)
  have ha := (tendsto_const_nhds (x := τ y)).sub hw
  have hq := (continuous_fst.clm_apply continuous_snd).tendsto _
    |>.comp (hQ.prodMk_nhds hn)
  have hd := (continuous_fst.clm_apply continuous_snd).tendsto _
    |>.comp (hD.prodMk_nhds hq)
  have hf := ((fderiv ℝ τ y).continuous.tendsto _).comp hn
  exact ((ha.pow 2).mul ht).add ((ha.const_mul 2).mul (hf.sub hd))

theorem layerFluxDensity_le
    (ht : |τ y| ≤ A) (ht' : ‖fderiv ℝ τ y‖ ≤ A)
    (hw : |w| ≤ A * (1 - ‖normal z‖^2))
    (hD : |D (Q (normal z))| ≤ A * inverseCost z Q)
    (hQ : 0 ≤ inverseCost z Q) :
    layerFluxDensity τ y z w D Q ≤ 8*A^2 * inverseCost z Q + 4*A^2 := by
  have ha := (abs_nonneg _).trans ht
  have hs : |w| ≤ A := hw.trans (mul_le_of_le_one_right ha (by linarith only [sq_nonneg ‖normal z‖]))
  have hu : |τ y - w| ≤ 2*A := (abs_sub _ _).trans (by linarith only [ht,hs])
  have hd : |fderiv ℝ τ y (normal z)| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ τ y).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_normal_lt_one _).le).trans ht')
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hsq
  unfold layerFluxDensity
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hsq hQ) (le_abs_self _))
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hcross := mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    ((abs_sub _ _).trans (add_le_add hd hD)) (abs_nonneg _) (by positivity)
  exact (add_le_add le_rfl hcross).trans_eq (by ring)

theorem layerFluxDensity_eq (ht : ContDiff ℝ 1 τ) (hs : ContDiff ℝ 1 s)
    (hq : ContDiff ℝ 1 q) (C : ℝ) (y : Model.X n) :
    traceDiv (fun x => (C-(τ x-s (q x))^2) • normal (q x)) y =
      C * inverseCost (q y) (fderiv ℝ q y) -
        layerFluxDensity τ y (q y) (s (q y)) (fderiv ℝ s (q y)) (fderiv ℝ q y) := by
  let a := fun x => τ x - s (q x)
  have ha := (ht.differentiable one_ne_zero y).hasFDerivAt.fun_sub
    ((hs.differentiable one_ne_zero (q y)).hasFDerivAt.comp y
      (hq.differentiable one_ne_zero y).hasFDerivAt)
  change HasFDerivAt a _ y at ha
  have h := (ha.pow 2).const_sub C
  change traceDiv (fun x => (C-(a x)^2) • (normal ∘ q) x) y = _
  rw [layer_trace_product (W := normal ∘ q) h.differentiableAt
    ((normal_C1.comp hq).differentiable one_ne_zero y),h.fderiv,← inverseCost_traceDiv hq]
  simp only [layerFluxDensity,a,Function.comp_apply,neg_apply,
    smul_apply,sub_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  ring

end Crossing.Contact
end
