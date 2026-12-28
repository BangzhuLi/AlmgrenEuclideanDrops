import Frontier.JetAnnulus

/-! An estimate using the derivative on a conull relative domain. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {Y : Model.X n → Model.X n}
    {v w x : Model.X n} {A : Model.X n →L[ℝ] Model.X n}
    {μ : Measure (Model.X n)} {f : Model.X n → ℝ}

variable [IsLocallyFiniteMeasure μ] {S : Set (Model.X n)}

def jetScaleError (v w : Model.X n) (θ : ℝ) := 2 * ‖v‖ * (1+θ) * θ * ‖w‖

theorem DirectionalMeasureOn.shrinking (hm : DirectionalMeasureOn U Y v w μ)
    (hu : U ∈ 𝓝 x) (hs : ∀ᵐ y ∂volume, y ∈ U → y ∈ S)
    (ha : 0 ≤ inner ℝ (A v) w) (hd : HasFDerivWithinAt Y A S x)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    μ.real (closedBall x t) / volume.real (closedBall x t) ≤
      (1+θ)^n * (inner ℝ (A v) w + jetScaleError v w θ) ∧
    inner ℝ (A v) w ≤ (1+θ)^n *
      (μ.real (closedBall x ((1+θ)*t)) / volume.real (closedBall x ((1+θ)*t)) +
        jetScaleError v w θ) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hd
  obtain ⟨ρ,hρ,hlin⟩ := Metric.mem_nhdsWithin_iff.mp (hd (show 0 < θ^2 by positivity))
  obtain ⟨σ,hσ,hopen⟩ := Metric.mem_nhds_iff.mp hu
  have hzero : Tendsto (fun t : ℝ => (1+θ)*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul (1+θ)
  filter_upwards [self_mem_nhdsWithin,hzero.eventually_lt_const hρ,
    hzero.eventually_lt_const hσ] with t ht h1 h2
  change 0 < t at ht
  have hr : t + θ*t = (1+θ)*t := by ring
  have hsub : closedBall x (t+θ*t) ⊆ U :=
    (closedBall_subset_ball (hr.trans_lt h2)).trans hopen
  have herr : ∀ᵐ y ∂volume, y ∈ closedBall x (t+θ*t) →
      ‖Y y - (Y x + A (y-x))‖ ≤ θ^2 * (t+θ*t) := by
    filter_upwards [hs] with y hy
    intro h
    have hl := hlin (show y ∈ ball x ρ ∩ S from
      ⟨closedBall_subset_ball (hr.trans_lt h1) h,hy (hsub h)⟩)
    rw [← sub_sub]
    exact hl.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using h) (sq_nonneg θ))
  have h := hm.annulus ht (mul_pos hθ ht) hsub ha herr
  dsimp only at h
  have hscale : 2 / (θ*t) * ‖v‖ * (θ^2 * (t+θ*t) * ‖w‖) = jetScaleError v w θ := by
    unfold jetScaleError
    field_simp
  rw [hscale,hr] at h
  have vol : volume.real (closedBall x ((1+θ)*t)) =
      (1+θ)^n * volume.real (closedBall x t) := by
    rw [Measure.addHaar_real_closedBall' volume _ (show 0 ≤ (1+θ)*t by positivity),
      Measure.addHaar_real_closedBall' volume _ ht.le, mul_pow,mul_assoc]
    simp [Model.X]
  have ht' : 0 < volume.real (closedBall x t) :=
    ENNReal.toReal_pos ((measure_ball_pos volume x ht).trans_le
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne
  rw [vol] at h ⊢
  constructor
  · rw [div_le_iff₀ ht']
    exact h.1.trans_eq (by ring)
  have hp : 0 < (1+θ)^n := by positivity
  rw [mul_add,← mul_div_assoc,mul_div_mul_left _ _ hp.ne',← sub_le_iff_le_add,
    le_div_iff₀ ht']
  linarith only [h.2]

end Crossing.Contact
end
