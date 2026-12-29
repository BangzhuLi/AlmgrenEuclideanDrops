module

public import Frontier.PerimeterTranslation
public import Frontier.EnergyBridge
public import Frontier.UniformSupport
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Convex.Measure

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

/-- A positive factor whose n-th power is the mass ratio. For a loss of
at most half the mass, neither homothety nor the perimeter coefficient
exceeds the mass ratio, and the mass ratio is at most two. -/
theorem repair_factor (hn : 1 ≤ n) (hv : 0 < v) (hw : v / 2 ≤ w) (hle : w ≤ v) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ r ^ n * w = v ∧ r ^ (n - 1) ≤ v / w := by
  have hw' : 0 < w := lt_of_lt_of_le (half_pos hv) hw
  have hc : 1 ≤ v / w := (one_le_div hw').mpr hle
  have hp : 0 < v / w := div_pos hv hw'
  let r := (v / w) ^ (n : ℝ)⁻¹
  have hr : 1 ≤ r := Real.one_le_rpow hc (by positivity)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : r ^ n = v / w := by
    unfold r
    rw [← Real.rpow_mul_natCast hp.le, inv_mul_cancel₀ hnr, Real.rpow_one]
  refine ⟨r, hr, ?_, by rw [he, div_mul_cancel₀ _ hw'.ne'], ?_⟩
  · calc
      r = r ^ 1 := (pow_one _).symm
      _ ≤ r ^ n := pow_le_pow_right₀ hr hn
      _ = v / w := he
      _ ≤ 2 := (div_le_iff₀ hw').mpr (by linarith only [hw])
  · exact (pow_le_pow_right₀ hr (Nat.sub_le n 1)).trans_eq he

/-- Enlarge E about a point x using positive dilation followed by
translation. Written with right addition for perimeter_translation. -/
def restoreSet (E : Set (Model.X n)) (x : Model.X n) (r : ℝ) : Set (Model.X n) :=
  (fun y => y + (1-r) • x) '' (r • E)

theorem restoreSet_contains (hE : Convex ℝ E) {x : Model.X n} (hx : x ∈ E) (hr : 1 ≤ r) :
    E ⊆ restoreSet E x r := by
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  intro z hz
  have h := hE hz hx (inv_pos.mpr hp).le
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (by ring)
  refine ⟨r • (r⁻¹ • z + (1 - r⁻¹) • x), smul_mem_smul_set h, ?_⟩
  dsimp only
  rw [smul_add, smul_inv_smul₀ hp.ne', smul_smul, add_assoc, ← add_smul,
    mul_sub, mul_one, mul_inv_cancel₀ hp.ne', sub_add_sub_cancel, sub_self, zero_smul,
    add_zero]

theorem restoreSet_bound {x : Model.X n} (hs : E ⊆ Metric.closedBall 0 R)
    (hx : x ∈ E) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    restoreSet E x r ⊆ Metric.closedBall 0 (3 * R) := by
  have hx' := hs hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  have hp : 0 ≤ r := zero_le_one.trans hr
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hy
  have hz' := hs hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz' ⊢
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp,
    abs_of_nonpos (sub_nonpos.mpr hr)]
  nlinarith only [mul_le_mul_of_nonneg_left hz' hp,
    mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right hr' ((norm_nonneg _).trans hx')]

theorem restoreSet_body (hE : Model.body E) {x : Model.X n} (hx : x ∈ E)
    (hr : 1 ≤ r) : Model.body (restoreSet E x r) := by
  refine ⟨(hE.1.smul r).image (continuous_id.add continuous_const), ?_,
    hE.2.2.mono (interior_mono (restoreSet_contains hE.2.1 hx hr))⟩
  unfold restoreSet
  rw [← add_singleton]
  exact (hE.2.1.smul r).add (convex_singleton _)

theorem restoreSet_volume (hE : Model.body E) {x : Model.X n} (hx : x ∈ E) (hr : 1 ≤ r)
    (hw : volume E = ENNReal.ofReal w) (he : r ^ n * w = v) :
    volume (restoreSet E x r) = ENNReal.ofReal v := by
  have hp := zero_le_one.trans hr
  have hm := (restoreSet_body hE hx hr).1.measurableSet
  have h := (measurePreserving_add_right volume ((1-r) • x)).measure_preimage hm.nullMeasurableSet
  unfold restoreSet at h
  rw [preimage_image_eq _ (add_left_injective _), Measure.addHaar_smul_of_nonneg volume hp, hw,
    ← ENNReal.ofReal_mul (by positivity)] at h
  simpa only [restoreSet, Model.X, finrank_euclideanSpace_fin, he] using h.symm

end Crossing.Contact
end
