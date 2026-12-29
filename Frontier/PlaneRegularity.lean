module

public import Frontier.LineCurvature

@[expose] public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T]

theorem height_succ_of_gradient {D : Set T} (ho : IsOpen D) {U : T → ℝ}
    (hd : DifferentiableOn ℝ U D) {k : ℕ} (hc : ContDiffOn ℝ k (gradient U) D) :
    ContDiffOn ℝ ((k : ℕ∞ω)+1) U D := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨hd, by simp, ?_⟩
  have h := (InnerProductSpace.toDual ℝ T).toContinuousLinearEquiv.contDiff.comp_contDiffOn hc
  apply h.congr
  intro x hx
  exact (hd.differentiableAt (ho.mem_nhds hx)).hasGradientAt.hasFDerivAt.fderiv

variable {K : Set (Model.X 2)} {p u : Model.X 2} {r v : ℝ} {g : Model.X 2 → ℝ}

theorem plane_gradient_succ (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) {k : ℕ}
    (hc : ContDiffOn ℝ k (planeGraphCurvature K g p u) (ball 0 (r/4))) :
    ContDiffOn ℝ ((k : ℕ∞ω)+1) (gradient (tangentHeight K p u)) (ball 0 (r/4)) := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  have ha := fun w hw => plane_graph_hasFDerivAt hv hg hm hr hs hp (w := w) hw
  refine ⟨fun w hw => (ha w hw).differentiableAt.differentiableWithinAt,by simp,?_⟩
  let I := ContinuousLinearMap.id ℝ (tangentSpace u)
  let B : ℝ →L[ℝ] (tangentSpace u →L[ℝ] tangentSpace u) :=
    ContinuousLinearMap.toSpanSingleton ℝ I
  have hcB : ContDiff ℝ k B :=
    @ContinuousLinearMap.contDiff ℝ ℝ (tangentSpace u →L[ℝ] tangentSpace u) _ _ _ _ _ _ B
  have hb : ContDiffOn ℝ k (B ∘ planeGraphCurvature K g p u) (ball 0 (r/4)) :=
    hcB.comp_contDiffOn hc
  apply hb.congr
  intro w hw
  rw [(ha w hw).fderiv, Function.comp_apply]
  exact (ContinuousLinearMap.toSpanSingleton_apply ℝ I _).symm

/-- C² regularity on the actual tangent charts, without differentiability of g. -/
theorem plane_graph_C2 (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) :
    ContDiffOn ℝ 2 (tangentHeight K p u) (ball 0 (r/4)) := by
  have h0 : ContDiffOn ℝ (↑(0 : ℕ) : ℕ∞ω) (planeGraphCurvature K g p u) (ball 0 (r/4)) := by
    rw [Nat.cast_zero,contDiffOn_zero]
    exact planeGraphCurvature_continuous hg hm.1 hr hs hp
  have h1 := plane_gradient_succ hv hg hm hr hs hp h0
  have hd := (tangentHeight_regular hm.1 hr hs hp).2.1.differentiableOn (by simp)
  exact height_succ_of_gradient (k := 1) isOpen_ball hd (by simpa using h1)

/-- Smooth bootstrapping on the same tangent charts for smooth potentials.
No strong convexity or positive-curvature premise is needed. -/
theorem plane_graph_smooth (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (hr : 0 < r) (hs : InnerSpheres K r)
    (hp : Outer K p u) (hg' : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (tangentHeight K p u) (ball 0 (r/4)) := by
  let U := tangentHeight K p u
  let D := ball (0 : tangentSpace u) (r/4)
  have h0 := (tangentHeight_regular hm.1 hr hs hp).2.1
  have ht (k : ℕ) : ContDiffOn ℝ k U D ∧ ContDiffOn ℝ k (gradient U) D := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,contDiffOn_zero]
      exact ⟨h0.continuousOn,(tangentHeight_regular hm.1 hr hs hp).2.2.2.2.continuousOn⟩
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨height_succ_of_gradient isOpen_ball (h0.differentiableOn (by simp)) ih.2,
        plane_gradient_succ hv hg hm hr hs hp ?_⟩
      have hS : ContDiffOn ℝ k (chartSurface K p u) D :=
        (contDiffOn_const.add (tangentSpace u).subtypeL.contDiff.contDiffOn).sub
          (ih.1.smul (contDiffOn_const (c := u)))
      have hG := (hg'.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).comp_contDiffOn hS
      have hQ : ContDiffOn ℝ k (fun w => 1 + ‖gradient U w‖^2) D :=
        contDiffOn_const.add (ih.2.norm_sq ℝ)
      exact ((hQ.sqrt (fun x _ => by positivity)).pow 3).mul (contDiffOn_const.sub hG)
  exact contDiffOn_infty.mpr (fun k => (ht k).1)

end Crossing.Contact
end
