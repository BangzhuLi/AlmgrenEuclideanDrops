module

public import Frontier.BoundedExistence
public import Frontier.SquareCost

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {m v a : ℝ}

/-- The model quadratic with Hessian equal to m times the identity. -/
def sharpQuadratic (m : ℝ) (x : Model.X n) : ℝ := (m / 2) * ‖x‖ ^ 2

theorem sharpQuadratic_gradient (m : ℝ) :
    gradient (sharpQuadratic (n := n) m) = fun x => m • x := by
  funext x
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m/2)
  have he : (InnerProductSpace.toDual ℝ (Model.X n)) (m • x) =
      (m/2) • (2 • innerSL ℝ x) := by
    ext y
    simp [two_smul]
    ring
  rw [he]
  exact h

theorem sharpQuadratic_uniform (hm : 0 < m) :
    Model.uniform (sharpQuadratic (n := n) m) m := by
  refine ⟨hm, contDiff_const.mul (contDiff_norm_sq ℝ), ?_⟩
  intro x h
  have hd : HasFDerivAt (fun y : Model.X n => m • y)
      (m • ContinuousLinearMap.id ℝ (Model.X n)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul m
  rw [sharpQuadratic_gradient, hd.fderiv]
  change m * ‖h‖ ^ 2 ≤ inner ℝ (m • h) h
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]

theorem sharpQuadratic_cost (m : ℝ) (z : Model.X n × Model.X n) :
    bregmanCost (sharpQuadratic m) z = (m/2) * ‖z.2 - z.1‖ ^ 2 := by
  unfold bregmanCost Model.linearCost
  rw [sharpQuadratic_gradient, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm z.2 z.1]
  unfold sharpQuadratic
  ring

/-- Exact scaling of the two infima, with no attainment or moment
hypothesis. The coefficient is strictly positive and finite. -/
theorem sharpQuadratic_bregman (hm : 0 < m) (K E : Set (Model.X n)) :
    Model.bregman (sharpQuadratic m) K E = ENNReal.ofReal (m/2) * Model.squareCost K E := by
  have hpos := (ENNReal.ofReal_pos.mpr (half_pos hm)).ne'
  unfold Model.bregman Model.squareCost
  rw [ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
  refine iInf_congr fun π => ?_
  rw [ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
  refine iInf_congr fun _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul (half_pos hm).le, ← sharpQuadratic_cost]
  rfl

/-- A unit gap forces a cost at least equal to the total mass of the
first marginal. The infimum need not be attained. -/
theorem volume_le_squareCost_of_separation (hk : MeasurableSet K) (he : MeasurableSet E)
    (hsep : ∀ x ∈ K, ∀ y ∈ E, 1 ≤ ‖y - x‖) : volume K ≤ Model.squareCost K E := by
  unfold Model.squareCost
  refine le_iInf fun π => le_iInf fun hπ => ?_
  have hmass : π univ = volume K := by
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
      congrArg (fun μ : Measure (Model.X n) => μ univ) hπ.2.1
  calc
    _ = ∫⁻ _z, (1 : ℝ≥0∞) ∂π := by rw [lintegral_const, one_mul, hmass]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [coupling_ae_product hk he hπ] with z hz
      have h : 1 ≤ ‖z.2 - z.1‖ ^ 2 := one_le_pow₀ (hsep _ hz.1 _ hz.2)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

private theorem exists_separated_shift (hn : 1 ≤ n) (hk : IsCompact K) :
    ∃ u : Model.X n, ∀ x ∈ K, ∀ y ∈ (fun z => z + u) '' K, 1 ≤ ‖y - x‖ := by
  obtain ⟨R,hR,hsub⟩ := hk.isBounded.subset_ball_lt 0 0
  let u : Model.X n := EuclideanSpace.single (⟨0,hn⟩ : Fin n) (2*R+1)
  have hu : ‖u‖ = 2*R+1 := by
    change ‖PiLp.single 2 (β := fun _ : Fin n => ℝ) ⟨0,hn⟩ (2*R+1)‖ = _
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨u, ?_⟩
  rintro x hx _ ⟨y,hy,rfl⟩
  have hx' : ‖x‖ < R := by simpa [mem_ball] using hsub hx
  have hy' : ‖y‖ < R := by simpa [mem_ball] using hsub hy
  rw [show y + u - x = u - (x - y) by abel]
  refine le_trans ?_ (norm_sub_norm_le u (x-y))
  linarith only [hu,norm_sub_le x y,hx',hy']

/-- Translates of a convex-class minimizer for the exact quadratic
potential rule out every coefficient above m/2 in all positive volumes. -/
theorem sharp_coefficient_of_global {n : ℕ}
    (hglobal : ∀ {g : Model.X n → ℝ} {v : ℝ} {K : Set (Model.X n)},
      0 < v → Model.potential g → Model.convexMin g v K → Model.minimizer g v K) :
    Model.sharpCoefficient n := by
  intro hn m v a hm hv ha
  have hn' : 1 ≤ n := by omega
  let g : Model.X n → ℝ := sharpQuadratic m
  have hg : Model.uniform g m := sharpQuadratic_uniform hm
  have hpot := uniform_potential hg
  obtain ⟨K,hmin,_⟩ := exists_convex_min hn' hv hpot
  obtain ⟨hadm,_,_,hreal⟩ := convex_min_properties hn' hv hpot hmin
  have hk := hmin.1.1
  obtain ⟨u,hsep⟩ := exists_separated_shift hn' hk
  let E := (fun x => x + u) '' K
  have hc : IsCompact E := hk.image (continuous_id.add continuous_const)
  have hE : Model.adm v E :=
    ⟨hv, ⟨hc.measurableSet, (perimeter_translation K u).trans_lt hadm.2.1.2⟩,
      (volume_translated hk.measurableSet u).trans hadm.2.2⟩
  have hglobalK := hglobal hv hpot hmin
  have hprofile : Model.profile g v = Model.energy g K := by
    unfold Model.profile
    exact le_antisymm (iInf₂_le K hadm) (le_iInf fun T =>
      le_iInf fun hT => hglobalK.2.2.2 T hT)
  refine ⟨g,K,E,hg,hmin.1,hglobalK,hE,?_⟩
  have heq := convex_min_translate_equality hn' hv hpot hmin
    (show Model.translate K E from ⟨u,Filter.EventuallyEqSet.rfl⟩)
  have hcost : Model.bregman g K E = ENNReal.ofReal (m/2) * Model.squareCost K E :=
    sharpQuadratic_bregman hm K E
  rw [hcost, hreal] at heq
  have hpos : 0 < Model.squareCost K E :=
    ((ENNReal.ofReal_pos.mpr hv).trans_eq hadm.2.2.symm).trans_le
      (volume_le_squareCost_of_separation hk.measurableSet hc.measurableSet hsep)
  have hfin : Model.squareCost K E ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hm)).ne',
      EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      energy_eq_real_bounded hE.2.1 hc.isBounded hpot] at heq
    exact EReal.coe_ne_top _ heq.symm
  rw [← heq, hprofile, hreal]
  apply EReal.add_lt_add_left_coe
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr
    (ENNReal.mul_lt_mul_left hpos.ne' hfin
      ((ENNReal.ofReal_lt_ofReal_iff ((half_pos hm).trans ha)).mpr ha))

end Crossing.Contact
end
