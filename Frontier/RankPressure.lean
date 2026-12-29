module

public import Frontier.RankDrift

@[expose] public section

/-! Comparison of translated divergence equations on the true tangent
graph. Convexity of the ambient potential is applied before its Lipschitz
bound, so the pressure error is proportional to the second difference. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}


theorem rankDiff_gradient (hx : DifferentiableAt ℝ U x)
    (hp : DifferentiableAt ℝ U (x+z)) (hm : DifferentiableAt ℝ U (x-z)) :
    HasGradientAt (rankDiff U z) (rankDiff (gradient U) z x) x := by
  have h₁ := hp.hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z)
  have h₂ := hm.hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
  rw [ContinuousLinearMap.comp_id] at h₁ h₂
  apply hasGradientAt_iff_hasFDerivAt.mpr
  simp only [rankDiff,map_sub,map_add]
  exact (h₁.add h₂).sub (hx.hasGradientAt.hasFDerivAt.add hx.hasGradientAt.hasFDerivAt)

omit [FiniteDimensional ℝ T] in
theorem rankDiff_trace {F : T → T} (hx : DifferentiableAt ℝ F x)
    (hp : DifferentiableAt ℝ F (x+z)) (hm : DifferentiableAt ℝ F (x-z)) :
    DifferentiableAt ℝ (rankDiff F z) x ∧
    traceDiv (rankDiff F z) x = rankDiff (traceDiv F) z x := by
  have h₁ := hp.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z)
  have h₂ := hm.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
  rw [ContinuousLinearMap.comp_id] at h₁ h₂
  have h := (h₁.add h₂).sub (hx.hasFDerivAt.add hx.hasFDerivAt)
  change HasFDerivAt (rankDiff F z) _ x at h
  refine ⟨h.differentiableAt,?_⟩
  rw [traceDiv,h.fderiv]
  change LinearMap.trace ℝ T (((fderiv ℝ F (x+z)).toLinearMap + (fderiv ℝ F (x-z)).toLinearMap) -
    ((fderiv ℝ F x).toLinearMap + (fderiv ℝ F x).toLinearMap)) = _
  rw [map_sub,map_add,map_add]
  rfl

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p u : Model.X n} {r v : ℝ} {a b : tangentSpace u}

/-- No differentiability of the potential is needed, including at the
midpoint of the chord. -/
theorem rankDiff_potential (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hi : InnerSpheres K r) (ho : Outer K p u)
    (hg : ConvexOn ℝ univ g) (hL : LipschitzOnWith L g K)
    (ha : a ∈ ball (0 : tangentSpace u) (r/4))
    (hp : a+b ∈ ball (0 : tangentSpace u) (r/4))
    (hm : a-b ∈ ball (0 : tangentSpace u) (r/4)) :
    -(rankDiff (g ∘ chartSurface K p u) b a) ≤
      (L:ℝ)*rankDiff (tangentHeight K p u) b a := by
  let U := tangentHeight K p u
  let X := chartSurface K p u
  let m := (1/2:ℝ) • X (a+b) + (1/2:ℝ) • X (a-b)
  have hX : ∀ w ∈ ball (0 : tangentSpace u) (r/4), X w ∈ K := fun w hw =>
    hk.1.isClosed.frontier_subset ((chartSurface_local hn hk hi ho hr).1 w hw)
  have hmk : m ∈ K := hk.2.1 (hX _ hp) (hX _ hm) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hmid : g m ≤ (1/2:ℝ)*g (X (a+b)) + (1/2:ℝ)*g (X (a-b)) :=
    hg.2 (mem_univ _) (mem_univ _) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hgap : 0 ≤ rankDiff U b a :=
    rankDiff_nonneg (tangentHeight_regular hk hr hi ho).1 hp hm
  have he : X a - m = (rankDiff U b a / 2) • u := by
    change p + (a : Model.X n) - U a • u -
      ((1/2:ℝ) • (p + ((a+b : tangentSpace u) : Model.X n) - U (a+b) • u) +
       (1/2:ℝ) • (p + ((a-b : tangentSpace u) : Model.X n) - U (a-b) • u)) = _
    rw [Submodule.coe_add,Submodule.coe_sub,rankDiff]
    module
  have hh := lipschitzOnWith_iff_norm_sub_le.mp hL (hX a ha) hmk
  rw [he,norm_smul,Real.norm_of_nonneg (div_nonneg hgap (by norm_num)),ho.2.1,mul_one,
    Real.norm_eq_abs] at hh
  change - (g (X (a+b)) + g (X (a-b)) - (g (X a) + g (X a))) ≤ (L:ℝ)*rankDiff U b a
  linarith only [hmid,(abs_le.mp hh).2]

end Crossing.Contact
end
