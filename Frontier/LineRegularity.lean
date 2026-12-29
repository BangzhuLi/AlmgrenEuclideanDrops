module

public import Frontier.TangentGraphEuler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology NNReal ContDiff Interval
noncomputable section
namespace Crossing.Contact

/-- An a.e. derivative with a continuous representative determines the
classical derivative of a Lipschitz function on an open interval. -/
theorem hasDerivAt_of_lipschitz_ae {D : Set ℝ} (hop : IsOpen D)
    (hc : Convex ℝ D) {L : ℝ≥0} {f g : ℝ → ℝ}
    (hl : LipschitzOnWith L f D) (hg : ContinuousOn g D)
    (ha : ∀ᵐ t ∂volume.restrict D, HasDerivAt f (g t) t)
    {x : ℝ} (hx : x ∈ D) : HasDerivAt f (g x) x := by
  have hd : HasDerivAt (fun u => ∫ t in x..u, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (ContinuousOn.stronglyMeasurableAtFilter hop hg x hx)
      (hg.continuousAt (hop.mem_nhds hx))
  apply (hd.add_const (f x)).congr_of_eventuallyEq
  filter_upwards [hop.mem_nhds hx] with y hy
  have hxy : [[x,y]] ⊆ D := by
    rw [← segment_eq_uIcc]
    exact hc.segment_subset hx hy
  have he : (∫ t in x..y, g t) = ∫ t in x..y, deriv f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' hop.measurableSet).mp ha] with z hz
    intro h
    exact (hz (hxy (uIoc_subset_uIcc h))).deriv.symm
  rw [he, (hl.mono hxy).absolutelyContinuousOnInterval.integral_deriv_eq_sub, sub_add_cancel]

section
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

theorem one_dimensional_trace_eq (h : Module.finrank ℝ T = 1)
    (A : T →L[ℝ] T) :
    A = (LinearMap.trace ℝ T A.toLinearMap) • ContinuousLinearMap.id ℝ T := by
  have ht : Nontrivial T := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ T)
  obtain ⟨v,hv⟩ := exists_ne (0 : T)
  have span (y : T) : ∃ c : ℝ, c • v = y := by
    apply Submodule.mem_span_singleton.mp
    rw [(finrank_eq_one_iff_of_nonzero v hv).mp h]
    trivial
  obtain ⟨c,hc⟩ := span (A v)
  have he : A = c • ContinuousLinearMap.id ℝ T := by
    ext y
    obtain ⟨a,rfl⟩ := span y
    rw [map_smul, ← hc, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_comm]
  rw [he]
  change c • ContinuousLinearMap.id ℝ T =
    (LinearMap.trace ℝ T (c • LinearMap.id)) • ContinuousLinearMap.id ℝ T
  rw [map_smul, LinearMap.trace_id, h, Nat.cast_one, smul_eq_mul, mul_one]

def lineIsometry (h : Module.finrank ℝ T = 1) : ℝ ≃ₗᵢ[ℝ] T :=
  (stdOrthonormalBasis ℝ ℝ).repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr
      (show Module.finrank ℝ ℝ = Module.finrank ℝ T by simp [h]))).trans
      (stdOrthonormalBasis ℝ T).repr.symm)

variable [MeasurableSpace T] [BorelSpace T]

theorem line_derivative_upgrade (h : Module.finrank ℝ T = 1) {r : ℝ}
    {L : ℝ≥0} {F : T → T} {g : T → ℝ}
    (hl : LipschitzOnWith L F (ball 0 r)) (hg : ContinuousOn g (ball 0 r))
    (ha : ∀ᵐ w ∂volume.restrict (ball (0 : T) r),
      HasFDerivAt F (g w • ContinuousLinearMap.id ℝ T) w)
    {w : T} (hw : w ∈ ball (0 : T) r) :
    HasFDerivAt F (g w • ContinuousLinearMap.id ℝ T) w := by
  let e := lineIsometry h
  have pre : e ⁻¹' ball 0 r = ball (0 : ℝ) r := by
    ext t
    simp [mem_ball]
  have hm : MapsTo e (ball 0 r) (ball 0 r) := pre.ge
  let f := e.symm ∘ F ∘ e
  have hf : LipschitzOnWith (1*(L*1)) f (ball 0 r) :=
    e.symm.lipschitz.comp_lipschitzOnWith (hl.comp e.lipschitz.lipschitzOnWith hm)
  have hd : ∀ᵐ t ∂volume.restrict (ball (0 : ℝ) r), HasDerivAt f ((g ∘ e) t) t := by
    rw [← pre]
    have hmp := e.measurePreserving.restrict_preimage (measurableSet_ball (x := (0 : T)) (ε := r))
    filter_upwards [hmp.quasiMeasurePreserving.ae ha] with t ht
    have he := e.symm.hasFDerivAt.comp t (ht.comp t e.hasFDerivAt)
    simpa [f, Function.comp_def] using he.hasDerivAt
  have hew : e.symm w ∈ ball 0 r := by simpa [mem_ball] using hw
  have hx := hasDerivAt_of_lipschitz_ae isOpen_ball (convex_ball 0 r) hf
    (hg.comp e.continuous.continuousOn hm) hd hew
  have hz := e.hasFDerivAt.comp w (hx.hasFDerivAt.comp w e.symm.hasFDerivAt)
  have eq : e ∘ f ∘ e.symm = F := by ext x; simp [f]
  rw [eq] at hz
  convert hz using 1
  ext y
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [mul_comm, ← smul_eq_mul, map_smul, e.apply_symm_apply]

end
end Crossing.Contact
end
