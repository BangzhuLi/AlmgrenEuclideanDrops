import Frontier.LayerFluxPassage

/-! The regular divergence of a field with two independent variables.
The second variable is the spatial variable. -/
open MeasureTheory Filter Set LiMath.Analysis
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {F : Model.X n × Model.X n → Model.X n}
  {q : Model.X n → Model.X n}

def fluxTrace (F : Model.X n × Model.X n → Model.X n)
    (z y : Model.X n) (H : Model.X n →L[ℝ] Model.X n) : ℝ :=
  LinearMap.trace ℝ (Model.X n)
    (((fderiv ℝ F (z,y)).comp (H.prod (ContinuousLinearMap.id ℝ _))).toLinearMap)

def slopeTrace (F : Model.X n × Model.X n → Model.X n)
    (z y : Model.X n) (H : Model.X n →L[ℝ] Model.X n) : ℝ :=
  LinearMap.trace ℝ (Model.X n)
    (((fderiv ℝ F (z,y)).comp (H.prod 0)).toLinearMap)

theorem fluxTrace_split (F : Model.X n × Model.X n → Model.X n) (z y : Model.X n)
    (H : Model.X n →L[ℝ] Model.X n) :
    fluxTrace F z y H = slopeTrace F z y H + fluxTrace F z y 0 := by
  let D := fderiv ℝ F (z,y)
  let I := ContinuousLinearMap.id ℝ (Model.X n)
  have he : D.comp (H.prod I) = D.comp (H.prod 0) +
      D.comp ((0 : Model.X n →L[ℝ] Model.X n).prod I) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,add_apply,
      ContinuousLinearMap.prod_apply,zero_apply]
    rw [← map_add]
    simp
  unfold fluxTrace slopeTrace
  rw [he,ContinuousLinearMap.toLinearMap_add,map_add]

theorem fluxTrace_smooth (hF : ContDiff ℝ 1 F) (hq : ContDiff ℝ 1 q) (y : Model.X n) :
    fluxTrace F (q y) y (fderiv ℝ q y) =
      traceDiv (fun t => F (q t,t)) y := by
  let γ := fun t => (q t, t)
  have h := (hF.differentiable one_ne_zero (γ y)).hasFDerivAt.comp y
    (((hq.differentiable one_ne_zero y).hasFDerivAt).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  unfold traceDiv
  rw [show fderiv ℝ (fun t => F (q t,t)) y = _ from h.fderiv]
  rfl

theorem fluxTrace_tendsto {z : ℕ → Model.X n} {b y : Model.X n}
    {H : ℕ → Model.X n →L[ℝ] Model.X n} {U : Model.X n →L[ℝ] Model.X n}
    (hF : ContDiff ℝ 1 F) (hz : Tendsto z atTop (𝓝 b))
    (hH : Tendsto H atTop (𝓝 U)) :
    Tendsto (fun j => fluxTrace F (z j) y (H j)) atTop (𝓝 (fluxTrace F b y U)) := by
  let X := Model.X n
  let trace : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have ha := ((hF.continuous_fderiv one_ne_zero).tendsto (b,y)).comp
    (hz.prodMk_nhds tendsto_const_nhds)
  let P := fun D : X →L[ℝ] X =>
    (ContinuousLinearMap.inl ℝ X X).comp D + ContinuousLinearMap.inr ℝ X X
  have eq (D : X →L[ℝ] X) : D.prod (ContinuousLinearMap.id ℝ X) = P D := by
    apply ContinuousLinearMap.ext
    intro v
    simp [P]
  have hc : Continuous (fun t : ((X × X) →L[ℝ] X) × (X →L[ℝ] X) =>
      trace (t.1.comp (P t.2))) := by
    unfold P
    fun_prop
  change Tendsto (fun j => trace ((fderiv ℝ F (z j,y)).comp ((H j).prod
    (ContinuousLinearMap.id ℝ X)))) atTop
    (𝓝 (trace ((fderiv ℝ F (b,y)).comp (U.prod (ContinuousLinearMap.id ℝ X)))))
  simp_rw [eq]
  exact (hc.tendsto _).comp (ha.prodMk_nhds hH)

end Crossing.Contact
end
