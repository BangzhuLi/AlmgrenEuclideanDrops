module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A scale-free mean inequality with the exact volume normalization.
A pointwise continuity argument suffices even when V changes sign. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact

theorem rank_shrink {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
    {V : T → ℝ} {K R : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hv : ContinuousOn V (closedBall 0 R))
    (hi : ∀ ε : ℝ, 0 < ε → ε < R → (∫ x in ball 0 R, V x) ≤
      K*(1/ε^(Module.finrank ℝ T)) * (∫ x in ball 0 ε, V x)) :
    (∫ x in ball 0 R, V x) ≤
      (K/(R/2)^(Module.finrank ℝ T))*volume.real (ball (0:T) (R/2))*V 0 := by
  let d := Module.finrank ℝ T
  have hb (r : ℝ) (hr : 0 < r) :
      volume.real (ball (0:T) r) = r^d * volume.real (ball (0:T) 1) := by
    cases subsingleton_or_nontrivial T with
    | inl h =>
      have ha (u : ℝ) (hu : 0 < u) : ball (0:T) u = univ := by
        ext x
        simp [mem_ball, Subsingleton.elim x (0:T),hu]
      rw [ha r hr,ha 1 one_pos]
      simp [d,Module.finrank_zero_of_subsingleton]
    | inr h =>
      rw [measureReal_def,addHaar_ball volume _ hr.le,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      rfl
  have hs : 0 < R/2 := half_pos hR
  rw [hb _ hs, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hs d).ne']
  let C := K * volume.real (ball (0:T) 1)
  have hlim : Tendsto (fun t : ℝ => C * t) (𝓝[>] (V 0)) (𝓝 (C * V 0)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hcont := (hv 0 (mem_closedBall_self hR.le)).continuousAt (closedBall_mem_nhds _ hR)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds ht))
  let ε := min r (R/2)
  have he : 0 < ε := lt_min hr hs
  have her : ε < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have his : IntegrableOn V (ball 0 ε) :=
    (hv.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ((ball_subset_ball her.le).trans ball_subset_closedBall)
  have hc : IntegrableOn (fun _ : T => t) (ball 0 ε) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 ε)).mono_set
      ball_subset_closedBall
  have hle : (∫ x in ball 0 ε, V x) ≤ ∫ _x : T in ball 0 ε, t :=
    setIntegral_mono_on his hc measurableSet_ball fun _ hx =>
      (hr' (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))).le
  refine (hi ε he her).trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_)
  rw [setIntegral_const,smul_eq_mul,hb ε he]
  unfold C d
  field_simp

end Crossing.Contact
end
