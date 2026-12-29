module

public import Frontier.RankDyadic

@[expose] public section

/-! A positive gap at a fixed length and the mean inequality imply a
quadratic lower bound at every small scale in every tangent plane. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}


theorem RankMean.macroscopic (h : RankMean K R M)
    (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (hR : 0 < R) (hR' : R ≤ r/16)
    {d : ℝ} (hgap : ∀ p u, Outer K p u → ∀ y ∈ K, R/16 ≤ ‖y-p‖ → d ≤ inner ℝ u (p-y))
    (hb : ‖b‖ < R/4) (j : ℕ) (hlo : R/16 ≤ ‖((2:ℝ)^j) • b‖)
    (hhi : ‖((2:ℝ)^j) • b‖ < R/4) :
    2*d ≤ ((2:ℝ)^j)^2 * (M * rankDiff (tangentHeight K p u) b 0) := by
  let U := tangentHeight K p u
  let w := ((2:ℝ)^j) • b
  let D := ball (0 : tangentSpace u) (R/2)
  let B := ball (0 : tangentSpace u) (R-‖w‖)
  have hD : D ⊆ B := ball_subset_ball (by unfold w; linarith)
  have hB : B ⊆ ball 0 R := ball_subset_ball (sub_le_self _ (norm_nonneg _))
  have hle : ∀ x ∈ D, 2*d ≤ rankDiff U w x := by
    intro x hx
    have hx' : ‖x‖ < R/2 := by simpa [D] using hx
    apply rankDiff_gap hn hk hr hi ho hgap hlo
    · simpa only [mem_ball,dist_zero_right] using (show ‖x‖ < r/4 by linarith)
    · rw [mem_ball,dist_zero_right]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · rw [mem_ball,dist_zero_right]
      exact (norm_sub_le _ _).trans_lt (by linarith)
  obtain ⟨_,hI,hnn⟩ := rankDiff_local hk hr hi ho hR hR' (b := w) (by simpa [w] using hhi)
  have hfin : volume D ≠ ⊤ := measure_ball_ne_top
  have hm := setIntegral_mono_on (integrableOn_const (C := 2*d) hfin)
    (hI.mono_set (hD.trans hB)) measurableSet_ball hle
  rw [setIntegral_const,smul_eq_mul] at hm
  have he := setIntegral_mono_set (hI.mono_set hB)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => hnn x (hB hx))
    (Eventually.of_forall hD)
  have hdy := rank_dyadic_integral hk hr hi ho hR hR' j hhi
  have hme := h p u ho b (by simpa using hb)
  have hv : 0 < volume.real D := ENNReal.toReal_pos
    (measure_ball_pos volume _ (half_pos hR)).ne' hfin
  apply le_of_mul_le_mul_left _ hv
  refine (hm.trans (he.trans hdy)).trans ?_
  refine (mul_le_mul_of_nonneg_left hme (sq_nonneg _)).trans_eq ?_
  unfold D
  ring

theorem RankMean.centered_square (h : RankMean K R M)
    (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (hR : 0 < R) (hR' : R ≤ r/16) (hM : 0 < M) :
    ∃ k : ℝ, 0 < k ∧ ∀ p u, Outer K p u → ∀ b : tangentSpace u, ‖b‖ ≤ R/8 →
      k*‖b‖^2 ≤ rankDiff (tangentHeight K p u) b 0 := by
  obtain ⟨d,hd,hgap⟩ := h.separation hk hr hi hR hR' (by positivity : 0 < R/16)
  refine ⟨2*d / ((R/8)^2*M),by positivity,?_⟩
  intro p u ho b hb
  by_cases hz : b = 0
  · simp [hz,rankDiff]
  have hbp := norm_pos_iff.mpr hz
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hbp).mpr hb) (by norm_num : (1:ℝ) < 2)
  have hhi := (le_div_iff₀ hbp).mp hj
  have hlo := (div_lt_iff₀ hbp).mp hj'
  rw [pow_succ] at hlo
  have hw : ‖((2:ℝ)^j) • b‖ = 2^j * ‖b‖ := by rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hmain := h.macroscopic hn hk hr hi ho hR hR' hgap (b := b) (by linarith) j
    (by rw [hw]; linarith) (by rw [hw]; linarith)
  have hv : 0 ≤ rankDiff (tangentHeight K p u) b 0 :=
    (rankDiff_local hk hr hi ho hR hR' (b := b)
      (by rw [mem_ball,dist_zero_right];linarith)).2.2 _ (mem_ball_self hR)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hsq := pow_le_pow_left₀ (by positivity) hhi 2
  have hlast := mul_le_mul_of_nonneg_right hsq (mul_nonneg hM.le hv)
  linarith only [hlast,mul_le_mul_of_nonneg_right hmain (sq_nonneg ‖b‖)]

end Crossing.Contact
end
