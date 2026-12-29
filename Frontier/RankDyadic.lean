module

public import Frontier.RankSeparation

@[expose] public section

/-! Expansion of the displacement by dyadic steps. Translations are
paid for by decreasing the integration radius by the step length. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable [MeasurableSpace T] [BorelSpace T]

theorem rank_shift_integral {s : ℝ} (h : ContinuousOn U (closedBall 0 R))
    (hn : ∀ x ∈ ball 0 R, 0 ≤ U x) (hz : s + ‖z‖ ≤ R) :
    IntegrableOn (fun a => U (a+z)) (ball 0 s) ∧
    (∫ a in ball 0 s, U (a+z)) ≤ ∫ a in ball 0 R, U a := by
  have hc : ContinuousOn (fun a => U (a+z)) (closedBall 0 s) := by
    apply h.comp (continuous_id.add continuous_const).continuousOn
    intro a ha
    rw [mem_closedBall,dist_zero_right] at ha ⊢
    exact (norm_add_le a z).trans (by linarith only [ha,hz])
  refine ⟨(hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,?_⟩
  have hi : IntegrableOn U (ball 0 R) :=
    (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hm : MeasurableEmbedding (fun a => a + z) := (MeasurableEquiv.addRight z).measurableEmbedding
  have hsub : (fun a => a + z) '' (ball 0 s) ⊆ ball 0 R := by
    rintro _ ⟨a,ha,rfl⟩
    rw [mem_ball,dist_zero_right] at ha ⊢
    exact (norm_add_le _ _).trans_lt (by linarith only [ha,hz])
  rw [← (measurePreserving_add_right volume z).setIntegral_image_emb hm]
  exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_ball).mono fun x hx => hn x hx)
    (Eventually.of_forall hsub)

theorem rank_double_integral {s : ℝ} (h : ContinuousOn (rankDiff U z) (closedBall 0 R))
    (hn : ∀ x ∈ ball 0 R, 0 ≤ rankDiff U z x) (hz : s + ‖z‖ ≤ R) :
    (∫ a in ball 0 s, rankDiff U ((2:ℝ) • z) a) ≤ 4 * ∫ a in ball 0 R, rankDiff U z a := by
  have he : rankDiff U ((2:ℝ) • z) = (fun a => rankDiff U z (a+z) + rankDiff U z (a+(-z)) +
      (rankDiff U z a + rankDiff U z a)) := by
    funext a
    simp only [rankDiff,two_smul,← sub_eq_add_neg,add_sub_cancel_right,sub_add_cancel,
      add_assoc,sub_sub]
    abel
  obtain ⟨hp,hp'⟩ := rank_shift_integral h hn hz
  obtain ⟨hm,hm'⟩ := rank_shift_integral h hn (z := -z) (s := s) (by simpa using hz)
  obtain ⟨hc,hc'⟩ := rank_shift_integral h hn (z := 0) (s := s) (by simpa using
    (show s ≤ R by linarith only [hz,norm_nonneg z]))
  simp only [add_zero] at hc hc'
  have hi₁ : IntegrableOn (fun a => rankDiff U z (a+z)+rankDiff U z (a+(-z)))
      (ball 0 s) := hp.add hm
  have hi₂ : IntegrableOn (fun a => rankDiff U z a+rankDiff U z a) (ball 0 s) := hc.add hc
  simp only [he]
  rw [integral_add hi₁ hi₂, integral_add hp hm, integral_add hc hc]
  linarith only [hp',hm',hc']

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}

theorem rank_dyadic_integral
    (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (hR : 0 < R) (hR' : R ≤ r/16)
    (j : ℕ) (hb : ‖((2:ℝ)^j) • b‖ < R/4) :
    let U := tangentHeight K p u
    (∫ a in ball 0 (R-‖((2:ℝ)^j) • b‖), rankDiff U (((2:ℝ)^j) • b) a) ≤
      ((2:ℝ)^j)^2 * ∫ a in ball 0 R, rankDiff U b a := by
  intro U
  induction j with
  | zero =>
    simp only [pow_zero,one_smul,one_pow,one_mul] at hb ⊢
    obtain ⟨_,hi,hn⟩ := rankDiff_local hk hr hi ho hR hR' (b := b) (by simpa using hb)
    exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_ball).mono fun x hx => hn x hx)
      (Eventually.of_forall (ball_subset_ball (sub_le_self _ (norm_nonneg _))))
  | succ j ih =>
    let w := ((2:ℝ)^j) • b
    have he : ((2:ℝ)^(j+1)) • b = (2:ℝ) • w := by rw [pow_succ',mul_smul]
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
    have hw : ‖w‖ < R/4 := by linarith only [hb,hR]
    obtain ⟨hc,_,hn⟩ := rankDiff_local hk hr hi ho hR hR' (b := w) (by simpa using hw)
    have hs : R-‖w‖ ≤ R := sub_le_self _ (norm_nonneg _)
    have h₂ : R - ‖(2:ℝ) • w‖ + ‖w‖ ≤ R-‖w‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    rw [he]
    refine (rank_double_integral (hc.mono (closedBall_subset_closedBall hs))
      (fun a ha => hn a (ball_subset_ball hs ha)) h₂).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih hw) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    rw [pow_succ]
    ring

end Crossing.Contact
end
