module

public import Frontier.GraphPDE
public import Frontier.GraphColumn
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Differentiate the pointwise equation. Symmetry of DV persists for
each column thanks to symmetry of the second derivative of V. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {D : Set X} {A : X → ((X →L[ℝ] X) →L[ℝ] ℝ)} {V : X → X} {f : X → ℝ}
  {x : X}

theorem graphColumn_hasFDerivAt {U : X → Y}
    (hu : ContDiffAt ℝ 2 U x) (e : X) :
    HasFDerivAt (graphColumn U e) (fderiv ℝ (fderiv ℝ U) x e) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ U) x := hu.fderiv_right (m := 1) le_rfl
  have hsym : (fderiv ℝ (fderiv ℝ U) x).flip e = fderiv ℝ (fderiv ℝ U) x e := by
    apply ContinuousLinearMap.ext
    intro z
    exact hu.isSymmSndFDerivAt (by simp) z e
  have h := (hd.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) e x)
  simp only [ContinuousLinearMap.comp_zero,zero_add,hsym] at h
  exact h

theorem GraphPDE.column (hp : GraphPDE A V f D) (ho : IsOpen D)
    (ha : ContDiffOn ℝ 1 A D) (hv : ContDiffOn ℝ 2 V D) (hf : ContDiffOn ℝ 1 f D)
    (e : X) : GraphPDE A (graphColumn V e) (linearGraphRhs A V f e) D := by
  refine ⟨?_,?_,hp.frames⟩
  · intro x hx v w
    have hu := hv.contDiffAt (ho.mem_nhds hx)
    let H := fderiv ℝ (fderiv ℝ V) x
    have hs (a b : X) : H a b = H b a := hu.isSymmSndFDerivAt (by simp) _ _
    have he : (innerSL ℝ w ∘ graphColumn V v) =ᶠ[𝓝 x]
        (innerSL ℝ v ∘ graphColumn V w) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      change inner ℝ w (fderiv ℝ V y v) = inner ℝ v (fderiv ℝ V y w)
      exact (real_inner_comm _ _).trans (hp.symm y hy v w)
    have h₁ := (innerSL ℝ w).hasFDerivAt.comp x (graphColumn_hasFDerivAt hu v)
    have h₂ := (innerSL ℝ v).hasFDerivAt.comp x (graphColumn_hasFDerivAt hu w)
    have he' : inner ℝ w (H v e) = inner ℝ v (H w e) :=
      DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) e
    rw [hs v e,hs w e] at he'
    rw [(graphColumn_hasFDerivAt hu e).fderiv]
    exact (real_inner_comm _ _).trans he'
  · intro x hx
    have hx' := ho.mem_nhds hx
    have h₁ := (ha.differentiableOn one_ne_zero).differentiableAt hx'
    have h₂ : ContDiffAt ℝ 1 (fderiv ℝ V) x := (hv.contDiffAt hx').fderiv_right (m := 1) le_rfl
    have h₃ := (hf.differentiableOn one_ne_zero).differentiableAt hx'
    have he : (fun z => A z (fderiv ℝ V z)) =ᶠ[𝓝 x] f :=
      Filter.eventually_of_mem hx' fun z hz => hp.equation z hz
    have hd := h₁.hasFDerivAt.clm_apply (h₂.differentiableAt one_ne_zero).hasFDerivAt
    have h : A x (fderiv ℝ (fderiv ℝ V) x e) + fderiv ℝ A x e (fderiv ℝ V x) =
        fderiv ℝ f x e :=
      DFunLike.congr_fun (hd.unique (h₃.hasFDerivAt.congr_of_eventuallyEq he)) e
    rw [(graphColumn_hasFDerivAt (hv.contDiffAt hx') e).fderiv]
    exact eq_sub_of_add_eq h

end Crossing.Contact
end
