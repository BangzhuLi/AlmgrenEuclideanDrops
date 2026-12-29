module

public import Frontier.GraphInterior
public import Frontier.GraphPDE

@[expose] public section

/-! The actual tangent-height equation in normalized frozen frames. -/
open Set Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

section Coefficient
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

def graphTracePair (T : Type*) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] : (T →L[ℝ] T) →L[ℝ] ((T →L[ℝ] T) →L[ℝ] ℝ) :=
  let L : (T →L[ℝ] T) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ T).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  ((ContinuousLinearMap.compL ℝ _ _ _) L).comp (ContinuousLinearMap.compL ℝ T T T)

def graphCoefficient (z : T) : (T →L[ℝ] T) →L[ℝ] ℝ :=
  graphTracePair T (Jacobian.bend z)

omit [FiniteDimensional ℝ T] in
theorem graphWeight_smooth : ContDiff ℝ ∞ (W (X := T)) :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun _ => by positivity)

theorem graphCoefficient_smooth : ContDiff ℝ ∞ (graphCoefficient (T := T)) := by
  have hn : ContDiff ℝ ∞ (Jacobian.normal (X := T)) := graphSlopeFlux_contDiff
  have hj : ContDiff ℝ ∞ (fun z : T => innerSL ℝ z) :=
    (InnerProductSpace.toDual ℝ T).toContinuousLinearEquiv.contDiff
  have hd : ContDiff ℝ ∞ (Jacobian.bend (X := T)) :=
    contDiff_const.sub ((hj.comp hn).smulRight hn)
  have hL : ContDiff ℝ ∞ (graphTracePair T) :=
    @ContinuousLinearMap.contDiff ℝ (T →L[ℝ] T) ((T →L[ℝ] T) →L[ℝ] ℝ)
      _ _ _ _ _ _ (graphTracePair T)
  exact hL.comp hd

theorem graphCoefficient_frame {z : T} (hz : 1 + ‖z‖^2 ≤ 4) :
    GraphFrameAt (graphCoefficient z) (graphFlatten z) := by
  obtain ⟨hR,hD,hA,hN,hc⟩ := graphFlatten_data z hz
  refine ⟨hR,hD,hN,hc,?_⟩
  intro B
  rw [hA]
  rfl

end Coefficient

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v r : ℝ} {p u : Model.X n}

theorem convex_min_graph_normalized (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u) :
    let V := gradient (tangentHeight K p u)
    let D := ball (0 : tangentSpace u) (r/4)
    GraphPDE (graphCoefficient ∘ V) V
      (fun x => W (V x) * (surfacePressure K g - g (chartSurface K p u x))) D := by
  intro V D
  have hd (x : tangentSpace u) (hx : x ∈ D) : DifferentiableAt ℝ V x :=
    ((convex_min_graph_gradient_C1 hn hv hg hm hr hi hp).differentiableOn
      one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hu := (tangentHeight_regular hm.1 hr hi hp).2.1
    have ho : IsOpen D := isOpen_ball
    have he : (interior D).Nonempty := by rw [ho.interior_eq]; exact ⟨x,hx⟩
    have hV (w : tangentSpace u) (hw : w ∈ interior D) :
        HasGradientAt (tangentHeight K p u) (V w) w :=
      ((hu.differentiableOn one_ne_zero).differentiableAt
        (ho.mem_nhds (interior_subset hw))).hasGradientAt
    exact symmetric_support_derivative (convex_ball 0 (r/4)) he hV hx
      (hd x hx).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    have h := ((convex_min_graph_classical_of_radius hn hv hg hm hr hi hp).2 x hx).2
    have e := graph_frozen_div (hd x hx) (V x)
    rw [traceDiv,traceDiv,
      fderiv_comp x (Jacobian.bend (V x)).differentiableAt (hd x hx),
      fderiv_comp x (fderiv ℝ graphSlopeFlux (V x)).differentiableAt (hd x hx),
      (Jacobian.bend (V x)).fderiv,(fderiv ℝ graphSlopeFlux (V x)).fderiv] at e
    exact e.trans (congrArg (W (V x) * ·) (eq_sub_of_add_eq h))
  · intro x hx
    exact ⟨_,graphCoefficient_frame (tangentHeight_normal hn hm.1 hr hi hp hx).1⟩

def GraphSmoothInput {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (V : X → X) (D : Set X) : Prop :=
    ∃ (C : X → ((X →L[ℝ] X) →L[ℝ] ℝ))
      (Q F : X → ℝ),
      ContDiff ℝ ∞ C ∧ ContDiff ℝ ∞ Q ∧
      GraphPDE (C ∘ V) V (fun x => Q (V x) * F x) D ∧
      (∀ k : ℕ, ContDiffOn ℝ ((k : ℕ∞ω)+1) V D →
        ContDiffOn ℝ (((k : ℕ∞ω)+1)+1) F D)

theorem convex_min_graph_pde (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hp : Outer K p u)
    (hg' : ContDiff ℝ ∞ g) :
    let V := gradient (tangentHeight K p u)
    let D := ball (0 : tangentSpace u) (r/4)
    GraphSmoothInput V D := by
  intro V D
  let F := fun x => surfacePressure K g - g (chartSurface K p u x)
  refine ⟨graphCoefficient,W,F,graphCoefficient_smooth,graphWeight_smooth,
    convex_min_graph_normalized hn hv hg hm hr hi hp,?_⟩
  intro k hV
  have hd := (tangentHeight_regular hm.1 hr hi hp).2.1.differentiableOn one_ne_zero
  have hu := height_succ_of_gradient (k := k+1) isOpen_ball hd
    (show ContDiffOn ℝ ((k+1 : ℕ) : ℕ∞ω) (gradient (tangentHeight K p u)) D by
       rw [Nat.cast_succ]; exact hV)
  rw [Nat.cast_succ] at hu
  have hS : ContDiffOn ℝ (((k : ℕ∞ω)+1)+1) (chartSurface K p u) D :=
    (contDiffOn_const.add (tangentSpace u).subtypeL.contDiff.contDiffOn).sub
      (hu.smul (contDiffOn_const (c := u)))
  exact contDiffOn_const.sub ((hg'.of_le (by simp : (((k : ℕ∞ω)+1)+1) ≤ ∞)).comp_contDiffOn hS)

end Crossing.Contact
end
