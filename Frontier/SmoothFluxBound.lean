import Frontier.FluxPairing
import Frontier.RegularFlux

/-! An arbitrary joint C¹ field in the compensated inequality.
The first variation of the boundary measure is used only through
Gauss' formula for smooth tests. -/
open Set MeasureTheory Filter LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {E : Set (Model.X n)}
  {σ : Measure (Model.X n × Model.X n)} {k : Model.X n → ℝ}
  {F : Model.X n × Model.X n → Model.X n} {q : Model.X n → Model.X n}
  {C A B R : ℝ}

structure FluxTest (F : Model.X n × Model.X n → Model.X n) (C A B : ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  bounded : ∀ t, ‖F t‖ ≤ B
  explicit : ∀ z y, |fluxTrace F z y 0| ≤ A
  slope : ∀ z y (Q : Model.X n →L[ℝ] Model.X n), Q.toLinearMap.IsSymmetric →
    (∀ v, 0 ≤ inner ℝ (Q v) v) → |slopeTrace F z y Q| ≤ C * inverseCost z Q

theorem FluxTest.estimate (h : FluxTest F C A B) (z y : Model.X n)
    {H : Model.X n →L[ℝ] Model.X n} (hs : H.toLinearMap.IsSymmetric)
    (hp : ∀ v, 0 ≤ inner ℝ (H v) v) :
    |fluxTrace F z y H| ≤ C * inverseCost z H + A := by
  rw [fluxTrace_split]
  exact (abs_add_le _ _).trans (add_le_add (h.slope z y H hs hp) (h.explicit z y))

theorem FluxTest.smooth_pair (h : FluxTest F C A B)
    (hs : FluxBoundary E σ) (hf : Model.finitePerimeter E)
    (hk : Measurable k) (ha : ∀ y, |k y| ≤ R)
    (hd : ∀ z y ν, ‖ν‖ = 1 →
      k y - inner ℝ ν (F (z,y)) ≤ C * (1-inner ℝ ν (normal z)))
    (hq : ContDiff ℝ 1 q)
    (hsym : ∀ y, (fderiv ℝ q y).toLinearMap.IsSymmetric)
    (hp : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ q y v) v)
    (hvol : volume E ≠ ⊤)
    (hI : IntegrableOn (fun y => inverseCost (q y) (fderiv ℝ q y)) E) :
    LayerFluxPair (volume.restrict E) (Model.perimeter E).toReal C A
      (∫ z, k z.1 ∂σ) (fun y => inverseCost (q y) (fderiv ℝ q y))
      (fun y => fluxTrace F (q y) y (fderiv ℝ q y)) := by
  let J := fun y => inverseCost (q y) (fderiv ℝ q y)
  let G := fun y => F (q y,y)
  let Z := normal ∘ q
  have hG : ContDiff ℝ 1 G := h.smooth.comp (hq.prodMk contDiff_id)
  have hZ : ContDiff ℝ 1 Z := normal_C1.comp hq
  have hc : ContDiff ℝ 1 (C • Z) := hZ.const_smul C
  have hV : ContDiff ℝ 1 (C • Z - G) := hc.sub hG
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hvol⟩
  have hg (y) : |traceDiv G y| ≤ C * J y + A := by
    change |traceDiv (fun t => F (q t,t)) y| ≤ _
    rw [← fluxTrace_smooth h.smooth hq]
    exact h.estimate _ _ (hsym y) (hp y)
  have hi : IntegrableOn (traceDiv G) E := by
    refine ((hI.const_mul C).add (integrable_const A)).mono'
      (traceDiv_continuous_C1 hG).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hg y
  let V := C • Z - G
  have heq : traceDiv V = fun y => C*J y - traceDiv G y := by
    funext y
    change traceDiv (C • Z - G) y = C*inverseCost (q y) (fderiv ℝ q y) - traceDiv G y
    rw [inverseCost_traceDiv hq]
    unfold traceDiv
    rw [fderiv_sub (hc.differentiable one_ne_zero y)
      (hG.differentiable one_ne_zero y),
      fderiv_const_smul (hZ.differentiable one_ne_zero y),ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul,map_sub,map_smul,smul_eq_mul]
  have hiv : IntegrableOn (traceDiv V) E := by
    rw [heq]
    exact (hI.const_mul C).sub hi
  have hb (y) : ‖V y‖ ≤ |C|+B := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (h.bounded _))
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_normal_lt_one _).le
  have hu (y ν : Model.X n) (hv : ‖ν‖ = 1) : k y + inner ℝ ν (V y) ≤ C := by
    change k y + inner ℝ ν (C • normal (q y) - F (q y,y)) ≤ C
    rw [inner_sub_right,real_inner_smul_right]
    linarith only [hd (q y) y ν hv]
  have he := hs.pairing (V := V) hf hV hiv hb hk ha hu
  rw [heq,integral_sub (hI.const_mul C) hi,integral_const_mul] at he
  simp_rw [fluxTrace_smooth h.smooth hq]
  refine ⟨hI,hi,Eventually.of_forall fun y => (abs_le.mp (hg y)).2,?_⟩
  change _ ≤ C * (_ - ∫ y in E, J y) + ∫ y in E, traceDiv G y
  linarith only [he]

end Crossing.Contact
end
