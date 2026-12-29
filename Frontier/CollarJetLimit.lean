module

public import Frontier.CollarTraceJet

@[expose] public section

/-! Independent limits of the potential and scaled inverse regularizations.
The first derivatives of a Lipschitz extension are only sampled at its
points of differentiability. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

private theorem collar_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℕ → X →L[ℝ] Y} {a : X →L[ℝ] Y} {v : ℕ → X} {u : X}
    (hA : Tendsto A atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun j => A j (v j)) atTop (𝓝 (a u)) := by
  have h : Continuous (fun t : (X →L[ℝ] Y) × X => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto _).comp (hA.prodMk_nhds hv)

theorem collarDensity_tendsto (hg : ContDiff ℝ 1 g)
    {z' x' : ℕ → Model.X n} {D' Q' : ℕ → Model.X n →L[ℝ] Model.X n}
    (hz : Tendsto z' atTop (𝓝 z)) (hx : Tendsto x' atTop (𝓝 x))
    (hD : Tendsto D' atTop (𝓝 D)) (hQ : Tendsto Q' atTop (𝓝 Q)) :
    Tendsto (fun i => collarDensity g y (z' i) (x' i) (D' i) (Q' i)) atTop
      (𝓝 (collarDensity g y z x D Q)) := by
  let X := Model.X n
  let tr : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have ht := (tr.continuous.tendsto _).comp hQ
  have hr := ((reciprocalW_C1 n).continuous.tendsto _).comp hz
  have hn := (normal_C1.continuous.tendsto _).comp hz
  have hf := ((collarField_C1 n).continuous.tendsto _).comp hz
  have hq := collar_apply hQ hf
  have hX := hr.smul hx
  have hYX := (tendsto_const_nhds (x := y)).sub hX
  have h₀ := (hg.continuous.tendsto _).comp hYX
  have h₁ := ((hg.continuous_fderiv one_ne_zero).tendsto _).comp hYX
  have h₂ := (hr.pow 3).mul (((hn.inner (𝕜 := ℝ) (collar_apply hQ hn)).const_mul 3).sub ht)
  have h₃ := hf.sub (hr.smul ((collar_apply hD hq).sub ((hn.inner (𝕜 := ℝ) hq).smul hX)))
  simp only [collarDensity,collarInverseD_apply]
  exact (h₀.mul h₂).add (collar_apply h₁ h₃)

end Crossing.Contact
end
