import Frontier.SmallBallSelection
import Frontier.SmallBallPolar

/-! At every reduced point, each of the two phases controls the
inner perimeter mass on all sufficiently small concentric balls. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E A : Set (Model.X n)} {x v : Model.X n}
    {r s t c h : ℝ}

theorem small_ball_flux_control_of_normal {μ : Measure (Model.X n)}
    {N : Model.X n → Model.X n} (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hN : IsPerimeterNormal E μ N) (hx : x ∈ reducedBoundary E) :
    ∃ R : ℝ, 0 < R ∧ ∀ r s : ℝ, 0 < r → r < s → s < R →
      ∀ A ∈ ({E,Eᶜ} : Set (Set (Model.X n))),
        μ.real (ball x r) * (s-r) ≤ 16 * volume.real (A ∩ ball x s) := by
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  obtain ⟨R,hR,hsmall⟩ := small_ball_tilt_radius he hN hx
  refine ⟨R,hR,?_⟩
  intro r s hr hrs hs A hA
  have hmeas : MeasurableSet A := by
    simp only [mem_insert_iff,mem_singleton_iff] at hA
    rcases hA with rfl|rfl
    · exact he.1
    · exact he.1.compl
  obtain ⟨t,hrt,hts,hshell⟩ := small_ball_shell_selection hn hmeas x hrs
  have ht := hr.trans_le hrt
  have hst : ∀ᶠ h in 𝓝[>] (0:ℝ),
      1 - inner ℝ (outerNormal E x) (⨍ y in closedBall x (t+h), N y ∂μ) ≤ 1/2 := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hts.trans hs))] with h hh
    exact hsmall _ (add_pos ht hh.1) (by linarith only [hh.2])
  have hbound := small_ball_shell_mass he hN hA (hN.precise he hx).1 ht hst hshell
  have hle : μ.real (ball x r) ≤ μ.real (closedBall x t) :=
    measureReal_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrt))
  refine (mul_le_mul_of_nonneg_right (hle.trans hbound) (sub_pos.mpr hrs).le).trans_eq ?_
  rw [mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hrs).ne']
  ring

theorem small_ball_flux_control (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hx : x ∈ reducedBoundary E) :
    ∃ R : ℝ, 0 < R ∧ ∀ r s : ℝ, 0 < r → r < s → s < R →
      ∀ A ∈ ({E,Eᶜ} : Set (Set (Model.X n))),
        (perimeterMeasure E).real (ball x r) * (s-r) ≤ 32 * volume.real (A ∩ ball x s) := by
  obtain ⟨R,hR,hb⟩ := small_ball_flux_control_of_normal hn he
    (isPerimeterNormal_outerNormal hn he hv) hx
  exact ⟨R,hR,fun r s hr hrs hs A hA =>
    (hb r s hr hrs hs A hA).trans (mul_le_mul_of_nonneg_right (by norm_num) measureReal_nonneg)⟩

end Crossing.Contact
end
