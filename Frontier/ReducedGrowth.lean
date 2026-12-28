import Frontier.PolarCutoff
import Frontier.DyadicGrowth
import Frontier.BallHausdorff

/-! At each reduced point, the tilt excess becomes absorbable.
The resulting upper power bound depends only on dimension. -/
open Set MeasureTheory Filter Metric LiMath.Analysis
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)}
  {μ : Measure (Model.X n)} {N : Model.X n → Model.X n} {x : Model.X n}

theorem reduced_uniform_growth (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Set (Model.X n)} {μ : Measure (Model.X n)}
      {N : Model.X n → Model.X n}, Model.finitePerimeter E → IsPerimeterNormal E μ N →
      ∀ x ∈ reducedBoundary E, ∀ᶠ r in 𝓝[>] (0:ℝ),
        μ.real (closedBall x r) ≤ C * r ^ (n-1) := by
  obtain ⟨A,hA,ha⟩ := perimeter_ball_tilt_bound hn
  refine ⟨2 * A + 1,by positivity,?_⟩
  intro E μ N he hN x hx
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  obtain ⟨hv,hl⟩ := hN.precise he hx
  let v := outerNormal E x
  let ε := (2 * 2 ^ (n-1) : ℝ)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have ht : Tendsto (fun r => 1 - inner ℝ v (⨍ y in closedBall x r, N y ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    have hd := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := outerNormal E x)).inner (𝕜 := ℝ) hl)
    rwa [real_inner_self_eq_norm_sq,hv,one_pow,sub_self] at hd
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually (gt_mem_nhds hε))
  refine dyadic_power_growth (M := μ.real univ) (R := δ/2) hA measureReal_nonneg (half_pos hδ)
    (fun r _ => measureReal_mono (subset_univ _)) ?_
  intro r hr hr'
  refine (ha he hN x v hv r hr).trans (add_le_add le_rfl ?_)
  have hsmall : 1 - inner ℝ v (⨍ y in closedBall x (2*r), N y ∂μ) < ε :=
    hb (show 2*r ∈ Ioo 0 δ from ⟨by positivity,by linarith⟩)
  exact mul_le_mul_of_nonneg_right hsmall.le measureReal_nonneg

/-- Uniform coefficient, nonuniform radii. The strata need not be measurable. -/
theorem measure_le_hausdorff_of_eventual_growth {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hg : ∀ᵐ x ∂ν, ∀ᶠ r in 𝓝[>] (0:ℝ), ν.real (closedBall x r) ≤ C * r ^ d)
    (T : Set X) : ν T ≤ ENNReal.ofReal C * Measure.hausdorffMeasure (d : ℝ) T := by
  let S (m : ℕ) : Set X := {x | ∀ r : ℝ, 0 < r → r < 1 / ((m : ℝ) + 1) →
    ν.real (closedBall x r) ≤ C * r ^ d}
  have hs : Monotone (fun m => T ∩ S m) := by
    intro i j hij x hx
    refine ⟨hx.1,fun r hr hr' => hx.2 r hr (hr'.trans_le ?_)⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hsub : T ≤ᵐ[ν] ⋃ m : ℕ, T ∩ S m := by
    filter_upwards [hg] with x hx
    intro h
    obtain ⟨ρ,hρ,hy⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < ρ from hρ)
    exact mem_iUnion.mpr ⟨m,h,fun r hr hr' =>
      hy (show r ∈ Ioo 0 ρ from ⟨hr,hr'.trans hm⟩)⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [hs.measure_iUnion]
  exact iSup_le fun i => measure_inter_le_hausdorff_of_closedBall_bound
    (S := S i) (ρ := 1 / ((i:ℝ) + 1)) hC (by positivity) (fun _ hx => hx) T

theorem perimeter_domination_reduced (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Set (Model.X n)}, Model.finitePerimeter E → volume E ≠ ⊤ →
      ∀ T : Set (Model.X n), perimeterMeasure E T ≤ ENNReal.ofReal C *
        Measure.hausdorffMeasure ((n-1:ℕ) : ℝ) (T ∩ reducedBoundary E) := by
  obtain ⟨C,hC,hg⟩ := reduced_uniform_growth hn
  refine ⟨C,hC,?_⟩
  intro E he hv T
  have h := isPerimeterNormal_outerNormal hn he hv
  let : IsFiniteMeasure (perimeterMeasure E) := ⟨h.localMass.total.trans_lt he.2⟩
  have hb : ∀ᵐ x ∂perimeterMeasure E, x ∈ reducedBoundary E :=
    h.concentrated he ▸ ae_restrict_mem (μ := perimeterMeasure E) (h.borel he)
  refine (measure_mono_ae (show T ≤ᵐ[perimeterMeasure E] T ∩ reducedBoundary E from
    hb.mono fun _ hx ht => ⟨ht,hx⟩)).trans ?_
  exact measure_le_hausdorff_of_eventual_growth hC (hb.mono fun x => hg he h x) _

end Crossing.Contact
end
