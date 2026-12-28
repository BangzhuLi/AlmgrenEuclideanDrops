import Frontier.InteriorSlope

/-! A pointwise source trace bound and identification of the reciprocal
contact radius for the original envelope, before any transport is chosen. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {x : Model.X n} {f : Model.X n → ℝ}

/-- The scalar regularization remainder vanishes at zero. The representative
at the boundary does not enter this identity. -/
theorem interior_radius_normal (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hx : x ∈ interior K) :
    let s := height (envelope K) 0 x
    let p := slope (envelope K) u 0 x
    let R := radius (envelope K) u x
    0 < R ∧ s * W p = R ∧ normal p = R⁻¹ • (x + u x) := by
  intro s p R
  obtain ⟨hs,hsq,hsp,_,_⟩ := interior_height_data hn hk hu hl
  have hpos : 0 < s := hs x hx
  have hr : 0 < s * W p := mul_pos hpos (W_pos _)
  have hsum : s^2 + ‖x + u x‖^2 = R^2 + (0:ℝ)^2 := by
    dsimp only [s, R]
    rw [hsq x hx, radius_sq (u := u) (envelope_le hk.1 x (interior_subset hx))]
    ring
  have hR : 0 < R := by
    have hnn : 0 ≤ R := Real.sqrt_nonneg _
    nlinarith only [hnn,hsum,pow_pos hpos 2,sq_nonneg ‖x+u x‖]
  obtain ⟨hr2,hZ⟩ := scale_normal hpos hR hsum (hsp x hx)
  have h₂ : (s * W p)^2 = R^2 + (0:ℝ)^2 := hr2
  have he : s * W p = R := by nlinarith only [h₂,hr,hR]
  refine ⟨hR,he,?_⟩
  change normal p = (R / (s * W p)) • (R⁻¹ • (x + u x)) at hZ
  rwa [he,div_self hR.ne',one_smul] at hZ

theorem interior_upper_at (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hlaw : BoundaryLaw K f) (hf : ConcaveOn ℝ K f)
    (hx : x ∈ interior K) (hdu : DifferentiableAt ℝ u x)
    (hdp : DifferentiableAt ℝ (slope (envelope K) u 0) x) :
    let p := slope (envelope K) u 0
    traceDiv (normal ∘ p) x - (radius (envelope K) u x)⁻¹ ≤ f x := by
  intro p
  let R := radius (envelope K) u x
  let T := (fderiv ℝ u x).toLinearMap
  let Z := normal (p x)
  let z := R⁻¹ • (x + u x)
  let Lx := (fderiv ℝ (normal ∘ p) x).toLinearMap
  obtain ⟨hR,he,hZ⟩ := interior_radius_normal hn hk hu hl hx
  obtain ⟨hs,_,hsp,_,hg⟩ := interior_height_data hn hk hu hl
  have hu' : Supports (envelope K) u (interior K) :=
    fun y hy w hw => hu y (interior_subset hy) w (interior_subset hw)
  have hi : x ∈ interior (interior K) := by rwa [interior_interior]
  obtain ⟨_, hBG, hL, _, _⟩ := metric_of_coordinate hi hu' hsp (hs x hx) (hg x hx) hdp hdu
  have hrepr : Lx = R⁻¹ • (1 + P Z * T) := by
    change (fderiv ℝ (normal ∘ slope (envelope K) u 0) x).toLinearMap = _
    rw [hL,he,mul_smul,hBG]
    rfl
  have ht := trace_of_boundary hu (envelope_le hk.1) hl.continuousOn hx hdu.hasFDerivAt
    hR (envelope_attained hk.1 (interior_subset hx)) hlaw hf
  have hz : Z = (R/R) • z := by rw [div_self hR.ne',one_smul]; exact hZ
  have hsq : R^2 = R^2 + (0:ℝ)^2 := by simp
  change LinearMap.trace ℝ (Model.X n) Lx - R⁻¹ ≤ _
  rw [trace_split hR hsq hz hrepr]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,add_zero]
  exact (div_le_iff₀ hR).mpr (ht.trans_eq (mul_comm R (f x)))

end Crossing.Contact
end
