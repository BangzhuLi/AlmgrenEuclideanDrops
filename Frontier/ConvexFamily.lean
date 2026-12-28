import Frontier.GraphPressure
import Mathlib.Analysis.Convex.Continuous

/-! A single absolute bound and a single local Lipschitz constant for
a compactly convergent family of finite convex potentials. -/
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
    {R B : ℝ}

theorem convex_family_bound (hf : ∀ j, ConvexOn ℝ univ (f j))
    (hg : ConvexOn ℝ univ g) (hlim : TendstoUniformlyOn f g atTop (closedBall 0 R)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ closedBall 0 R, |g x| ≤ B) ∧
      ∀ j, ∀ x ∈ closedBall 0 R, |f j x| ≤ B := by
  have compactBound (a : Model.X n → ℝ) (ha : ConvexOn ℝ univ a) :
      ∃ M : ℝ, ∀ x ∈ closedBall 0 R, |a x| ≤ M := by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Model.X n) R).exists_bound_of_continuousOn
      ha.locallyLipschitz.continuous.continuousOn
    exact ⟨M,fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx⟩
  obtain ⟨C,hC⟩ := compactBound g hg
  choose b hb using fun j => compactBound (f j) (hf j)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hlim 1 one_pos)
  obtain ⟨D,hD⟩ := ((finite_Iio N).image b).bddAbove
  refine ⟨max (max 0 (C + 1)) D, (le_max_left _ _).trans (le_max_left _ _),
    fun x hx => ((hC x hx).trans (by linarith : C ≤ C+1)).trans
      ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro j x hx
  rcases lt_or_ge j N with hj | hj
  · exact (hb j x hx).trans ((hD (mem_image_of_mem b hj)).trans (le_max_right _ _))
  have hh := hN j hj x hx
  rw [Real.dist_eq] at hh
  have hs : |f j x| ≤ C + 1 := by
    have h := abs_sub_le (f j x) (g x) 0
    simp only [sub_zero] at h
    have h' := abs_sub_comm (f j x) (g x)
    linarith [hC x hx]
  exact hs.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem convex_family_lipschitz (hR : 0 ≤ R) (hg : ConvexOn ℝ univ g)
    (hb : ∀ x ∈ closedBall 0 (3*R+1), |g x| ≤ B) :
    LipschitzOnWith (2*B/(1/2)).toNNReal g (closedBall 0 R) := by
  have h := (hg.subset (subset_univ _) (convex_ball 0 (3*R+1))).lipschitzOnWith_of_abs_le
    (show (0:ℝ) < 1/2 by norm_num) (fun x hx => hb x (mem_closedBall.mpr hx.le))
  exact h.mono (closedBall_subset_ball (by linarith))

end Crossing.Contact
end
