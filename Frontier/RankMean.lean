module

public import Frontier.RankUniform
public import Frontier.ChordBall

@[expose] public section

/-! Geometric reduction. The scalar mean inequality is the only explicit
analytic premise in this part. It applies at the origin of every chart,
where the leading coefficient has value I. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}


def RankMean (K : Set (Model.X n)) (R M : ℝ) : Prop :=
  ∀ p u, Outer K p u → ∀ b ∈ ball (0 : tangentSpace u) (R/4),
    let V := rankDiff (tangentHeight K p u) b
    (∫ a in ball 0 R, V a) ≤ M * volume.real (ball (0 : tangentSpace u) (R/2)) * V 0

theorem rankDiff_local (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (hR : 0 < R) (hR' : R ≤ r/16)
    (hb : b ∈ ball (0 : tangentSpace u) (R/4)) :
    let V := rankDiff (tangentHeight K p u) b
    ContinuousOn V (closedBall 0 R) ∧ IntegrableOn V (ball 0 R) ∧
      ∀ a ∈ ball 0 R, 0 ≤ V a := by
  intro V
  obtain ⟨hc,hd,_⟩ := tangentHeight_regular hk hr hi ho
  have hsub (w : tangentSpace u) (hw : w ∈ closedBall 0 R) :
      w ∈ ball (0 : tangentSpace u) (r/4) ∧
      w+b ∈ ball (0 : tangentSpace u) (r/4) ∧ w-b ∈ ball (0 : tangentSpace u) (r/4) := by
    rw [mem_closedBall,dist_zero_right] at hw
    rw [mem_ball,dist_zero_right] at hb
    simp only [mem_ball,dist_zero_right]
    exact ⟨by linarith,(norm_add_le _ _).trans_lt (by linarith),
      (norm_sub_le _ _).trans_lt (by linarith)⟩
  have hu := hd.continuousOn
  have hv : ContinuousOn V (closedBall 0 R) :=
    ((hu.comp (continuous_id.add continuous_const).continuousOn (fun w hw => (hsub w hw).2.1)).add
      (hu.comp (continuous_id.sub continuous_const).continuousOn (fun w hw => (hsub w hw).2.2))).sub
      ((hu.add hu).mono (fun w hw => (hsub w hw).1))
  refine ⟨hv,(hv.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,?_⟩
  intro w hw
  obtain ⟨_,h₁,h₂⟩ := hsub w (ball_subset_closedBall hw)
  exact rankDiff_nonneg hc h₁ h₂

theorem RankMean.zero (h : RankMean K R M)
    (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (hR : 0 < R) (hR' : R ≤ r/16)
    (hb : b ∈ ball (0 : tangentSpace u) (R/4))
    (hz : rankDiff (tangentHeight K p u) b 0 = 0) (ha : a ∈ ball (0 : tangentSpace u) R) :
    rankDiff (tangentHeight K p u) b a = 0 := by
  obtain ⟨hc,hI,hn⟩ := rankDiff_local hk hr hi ho hR hR' hb
  have hle := h _ _ ho _ hb
  dsimp only at hle
  rw [hz,mul_zero] at hle
  have hnn : 0 ≤ᵐ[volume.restrict (ball 0 R)] rankDiff (tangentHeight K p u) b :=
    (ae_restrict_mem measurableSet_ball).mono fun w hw => hn w hw
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hI).mp
    (le_antisymm hle (integral_nonneg_of_ae hnn))
  exact Measure.eqOn_of_ae_eq he (hc.mono ball_subset_closedBall) continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) ha

/-- At a point of the supporting plane the graph height is at most the
depth of any given point in the same fibre. No bound on that depth is needed. -/
theorem rank_fibre_le (ho : Outer K p u) {s : ℝ}
    (hy : p + (a : Model.X n) - s • u ∈ K) : tangentHeight K p u a ≤ s := by
  refine csInf_le ⟨(0:ℝ),?_⟩ hy
  intro t ht
  have h := ho.2.2 _ ht
  rw [show p + (a : Model.X n) - t • u - p = (a : Model.X n) - t • u by abel,
    inner_sub_right,show inner ℝ u (a : Model.X n) = 0 from a.2,
    real_inner_smul_right,real_inner_self_eq_norm_sq,ho.2.1] at h
  linarith only [h]

theorem rank_fibre_mem (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (ha : a ∈ ball (0 : tangentSpace u) (r/4)) :
    p + (a : Model.X n) ∈ K ↔ tangentHeight K p u a = 0 := by
  have hb := tangentHeight_base_mem p ha
  have he := (rolling_chart hk hi ho hr).2.2.2.2.1 _ hb
  constructor
  · intro h
    have hout : Outer K (p + (a : Model.X n)) u := by
      refine ⟨h,ho.2.1,fun y hy => ?_⟩
      rw [← sub_sub,inner_sub_right,show inner ℝ u (a : Model.X n) = 0 from a.2,sub_zero]
      exact ho.2.2 _ hy
    exact he.2.2.1.mp (outer_on_frontier hout)
  exact fun h => he.1.mpr (le_of_eq h)

end Crossing.Contact
end
