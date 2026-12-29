module

public import Frontier.SkinGauss
public import Frontier.ChartSurface

@[expose] public section

/-! A rank-one flux test with a clipped affine profile. At either corner,
differentiability of the composite forces a zero directional derivative. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

/-- Linear on (a,b), clamped at both ends. -/
def slabHeight (a b s : ℝ) := min (max 0 (s-a)) (b-a)

theorem slabHeight_bounds (hab : a < b) (s : ℝ) :
    0 ≤ slabHeight a b s ∧ slabHeight a b s ≤ b-a :=
  ⟨le_min (le_max_left ..) (sub_nonneg.mpr hab.le),min_le_right ..⟩

theorem slabHeight_left (hab : a < b) {s : ℝ} (hs : s ≤ a) :
    slabHeight a b s = 0 := by
  rw [slabHeight,max_eq_left (sub_nonpos.mpr hs),min_eq_left (sub_nonneg.mpr hab.le)]

theorem slabHeight_right {s : ℝ} (hs : b ≤ s) : slabHeight a b s = b-a :=
  min_eq_right ((sub_le_sub hs (le_refl a)).trans (le_max_right ..))

theorem slabHeight_deriv {s c d : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (hd : HasDerivAt (fun t : ℝ => c * slabHeight a b (s+t)) d 0) :
    d = if s ∈ Ioo a b then c else 0 := by
  split_ifs with hs
  · have hd' : HasDerivAt (fun t : ℝ => c * ((s+t)-a)) c 0 := by
      simpa only [mul_one] using (((hasDerivAt_id' (0:ℝ)).const_add s).sub_const a).const_mul c
    refine hd.unique (hd'.congr_of_eventuallyEq ?_)
    have ht : Tendsto (fun t : ℝ => s+t) (𝓝 0) (𝓝 s) := by
      have H := (show Continuous (fun t : ℝ => s+t) by fun_prop).tendsto 0
      change Tendsto _ _ (𝓝 (s+0)) at H
      rw [add_zero] at H
      exact H
    filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hs)] with t h
    rw [slabHeight,max_eq_right (sub_nonneg.mpr h.1.le),
        min_eq_left (sub_le_sub h.2.le (le_refl a))]
  · rcases le_or_gt s a with hlo|hlo
    · apply IsLocalMin.hasDerivAt_eq_zero _ hd
      filter_upwards with t
      simp only [add_zero,slabHeight_left hab hlo,mul_zero]
      exact mul_nonneg hc (slabHeight_bounds hab _).1
    · have hhi : b ≤ s := le_of_not_gt (fun h => hs ⟨hlo,h⟩)
      apply IsLocalMax.hasDerivAt_eq_zero _ hd
      filter_upwards with t
      simp only [add_zero,slabHeight_right hhi]
      exact mul_le_mul_of_nonneg_left (slabHeight_bounds hab _).2 hc

theorem traceDiv_direction {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → ℝ} {z : X} (hf : DifferentiableAt ℝ f z) (v : X) :
    HasDerivAt (fun t : ℝ => f (z+t • v)) (traceDiv (fun y => f y • v) z) 0 := by
  have h : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have htr : traceDiv (fun y => f y • v) z = fderiv ℝ f z v := by
    rw [traceDiv,(hf.hasFDerivAt.smul_const v).fderiv]
    exact LinearMap.trace_smulRight (fderiv ℝ f z).toLinearMap v
  rw [htr]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem chart_line (hu : ‖u‖ = 1) (p x : Model.X n) (t : ℝ) :
    chartCoordinate hu (x + t • u - p) = chartCoordinate hu (x-p) ∧
    inner ℝ u (x + t • u - p) = inner ℝ u (x-p) + t := by
  have hz : chartCoordinate hu u = 0 := by
    apply Subtype.ext
    change u - inner ℝ u u • u = 0
    rw [real_inner_self_eq_norm_sq,hu,one_pow,one_smul,sub_self]
  rw [add_sub_right_comm,map_add,map_smul,hz,smul_zero,add_zero,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  exact ⟨rfl,rfl⟩

theorem slab_trace_ae (hu : ‖u‖ = 1) (p : Model.X n) (hab : a < b)
    {χ : tangentSpace u → ℝ} (hχ : ∀ z, 0 ≤ χ z)
    {L : ℝ≥0} (hl : LipschitzWith L (fun x => χ (chartCoordinate hu (x-p)) *
      slabHeight a b (inner ℝ u (x-p)))) :
    traceDiv (fun x => (χ (chartCoordinate hu (x-p)) *
        slabHeight a b (inner ℝ u (x-p))) • u) =ᵐ[volume]
      fun x => if inner ℝ u (x-p) ∈ Ioo a b then χ (chartCoordinate hu (x-p)) else 0 := by
  filter_upwards [hl.ae_differentiableAt (μ := volume)] with x hx
  apply slabHeight_deriv hab (hχ _)
  refine (traceDiv_direction hx u).congr_of_eventuallyEq ?_
  exact Eventually.of_forall (fun t => by
    simp only [(chart_line hu p x t).1,(chart_line hu p x t).2])

end Crossing.Contact
end
