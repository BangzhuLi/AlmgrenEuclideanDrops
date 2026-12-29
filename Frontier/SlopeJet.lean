module

public import Frontier.SlopePassage
public import Frontier.DirectionalCost

@[expose] public section

/-! First jets of a slope-cut test χ(q) P(T(q), y). The slope derivative
of T and the Hessian of the potential are passed to limits separately. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {p T q V : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C A M : ℝ}

variable {χ : Model.X n → ℝ} {P : Model.X n × Model.X n → Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n} {y z x e : Model.X n}
  {b s d : ℝ}

def slopeAction (χ : Model.X n → ℝ) (P : Model.X n × Model.X n → Model.X n)
    (y z x : Model.X n) (D Q : Model.X n →L[ℝ] Model.X n) (e : Model.X n) :=
  χ z • (fderiv ℝ P (x,y) (D (Q e), e)) + fderiv ℝ χ z (Q e) • P (x,y)

def slopeDiv (χ : Model.X n → ℝ) (P : Model.X n × Model.X n → Model.X n)
    (y z x : Model.X n) (D Q : Model.X n →L[ℝ] Model.X n) : ℝ :=
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i : Fin n, inner ℝ (slopeAction χ P y z x D Q (v i)) (v i)

theorem slopeDiv_eq (hχ : ContDiff ℝ 1 χ) (hP : ContDiff ℝ 1 P)
    (hT : ContDiff ℝ 1 T) (hq : ContDiff ℝ 1 q) (y : Model.X n) :
    traceDiv (fun u => χ (q u) • P (T (q u),u)) y =
      slopeDiv χ P y (q y) (T (q y)) (fderiv ℝ T (q y)) (fderiv ℝ q y) := by
  have h₁ := (hq.differentiable one_ne_zero y).hasFDerivAt
  have h₂ := (hT.differentiable one_ne_zero (q y)).hasFDerivAt.comp y h₁
  have h₃ := (hP.differentiable one_ne_zero (T (q y),y)).hasFDerivAt.comp y (f := fun u => (T (q u),u))
    (h₂.prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  have h₄ := (hχ.differentiable one_ne_zero (q y)).hasFDerivAt.comp y h₁
  have h₅ := (h₄.smul h₃).fderiv
  change fderiv ℝ (fun u => χ (q u) • P (T (q u),u)) y = _ at h₅
  rw [← divField_eq_traceDiv,Model.divField,h₅]
  simp only [slopeDiv,slopeAction,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right,one_mul]
  rfl

private theorem slope_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℕ → X →L[ℝ] Y} {a : X →L[ℝ] Y} {v : ℕ → X} {u : X}
    (hA : Tendsto A atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun j => A j (v j)) atTop (𝓝 (a u)) := by
  have h : Continuous (fun t : (X →L[ℝ] Y) × X => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto _).comp (hA.prodMk_nhds hv)

theorem slopeDiv_tendsto (hχ : ContDiff ℝ 1 χ) (hP : ContDiff ℝ 1 P)
    {z' x' : ℕ → Model.X n} {D' Q' : ℕ → Model.X n →L[ℝ] Model.X n}
    (hz : Tendsto z' atTop (𝓝 z)) (hx : Tendsto x' atTop (𝓝 x))
    (hD : Tendsto D' atTop (𝓝 D)) (hQ : Tendsto Q' atTop (𝓝 Q)) :
    Tendsto (fun i => slopeDiv χ P y (z' i) (x' i) (D' i) (Q' i)) atTop
      (𝓝 (slopeDiv χ P y z x D Q)) := by
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  apply tendsto_finsetSum
  intro i _
  have hxy := hx.prodMk_nhds (tendsto_const_nhds (x := y))
  have hχ₀ := (hχ.continuous.tendsto z).comp hz
  have hP₀ := (hP.continuous.tendsto _).comp hxy
  have hχ₁ := ((hχ.continuous_fderiv one_ne_zero).tendsto z).comp hz
  have hP₁ := ((hP.continuous_fderiv one_ne_zero).tendsto _).comp hxy
  have hv := slope_apply hQ (tendsto_const_nhds (x := v i))
  have hw := (slope_apply hD hv).prodMk_nhds (tendsto_const_nhds (x := v i))
  exact ((hχ₀.smul (slope_apply hP₁ hw)).add ((slope_apply hχ₁ hv).smul hP₀)).inner
    tendsto_const_nhds

theorem slope_hessian_bound (hs : Q.toLinearMap.IsSymmetric)
    (hu : ∀ v, 0 ≤ inner ℝ (Q v) v) (he : ‖e‖ ≤ 1) (hz : ‖z‖ ≤ b) :
    ‖Q e‖ ≤ W b ^ 3 * inverseCost z Q := by
  have h (w) (hw : ‖w‖ ≤ 1) : |inner ℝ (Q e) w| ≤ W b ^ 3 * inverseCost z Q := by
    have h' := abs_inner_comp_le_trace hs hu
      (show ‖ContinuousLinearMap.id ℝ (Model.X n)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
      he hw
    rw [one_mul] at h'
    exact h'.trans (trace_le_W_cube_inverseCost hs hu hz)
  by_cases h₀ : ‖Q e‖ = 0
  · rw [h₀]
    exact mul_nonneg (pow_nonneg (W_pos _).le _) (inverse_cost_positive hs hu)
  have hr := (norm_nonneg _).lt_of_ne (Ne.symm h₀)
  have h' := h (‖Q e‖⁻¹ • Q e) (by rw [norm_smul_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_cancel₀ h₀])
  rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ h₀,
    abs_of_pos hr] at h'

end Crossing.Contact
end
