import Frontier.InteriorUpper

/-! Pointwise convergence of the actual source jets as the regularization
parameter tends to zero. No bound on the limiting slope is imposed. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {x : Model.X n} {δ : ℕ → ℝ}

private theorem slope_differential_formula
    {s : Model.X n → ℝ} {p : Model.X n → Model.X n}
    (hs : 0 < s x) (he : ∀ᶠ y in 𝓝 x, s y • p y = y + u y)
    (hg : HasGradientAt (fun y => -s y) (p x) x)
    (hp : DifferentiableAt ℝ p x) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ p x = (s x)⁻¹ • (ContinuousLinearMap.id ℝ (Model.X n) +
        fderiv ℝ u x + (innerSL ℝ (p x)).smulRight (p x)) := by
  ext v : 1
  change fderiv ℝ p x v = (s x)⁻¹ • (v + fderiv ℝ u x v + inner ℝ (p x) v • p x)
  calc
    _ = (s x)⁻¹ • (s x • fderiv ℝ p x v) := (inv_smul_smul₀ hs.ne' _).symm
    _ = _ := by rw [derivative_slope he hg hp hu]; congr 1; abel

theorem slope_differential_limit (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hd : ∀ j, 0 < δ j) (ht : Tendsto δ atTop (𝓝 0))
    (hx : x ∈ interior K) (hdu : DifferentiableAt ℝ u x) :
    let p := fun r => slope (envelope K) u r
    (∀ j, DifferentiableAt ℝ (p (δ j)) x) ∧
    Tendsto (fun j => p (δ j) x) atTop (𝓝 (p 0 x)) ∧
    Tendsto (fun j => fderiv ℝ (p (δ j)) x) atTop (𝓝 (fderiv ℝ (p 0) x)) ∧
    Tendsto (fun j => fderiv ℝ (normal ∘ p (δ j)) x) atTop (𝓝 (fderiv ℝ (normal ∘ p 0) x)) := by
  intro p
  let s := height (envelope K)
  obtain ⟨hs,_,hsp,_,hg⟩ := interior_height_data hn hk hu hl
  have ht' : Tendsto (fun j => s (δ j) x) atTop (𝓝 (s 0 x)) :=
    (tendsto_const_nhds.add (ht.pow 2)).sqrt
  have hpos : 0 < s 0 x := hs x hx
  have hit := ht'.inv₀ hpos.ne'
  have hpt : Tendsto (fun j => p (δ j) x) atTop (𝓝 (p 0 x)) :=
    hit.smul (tendsto_const_nhds (x := x+u x))
  have hds : DifferentiableAt ℝ (s 0) x := by
    simpa only [Pi.neg_def,neg_neg] using (hg x hx).differentiableAt.neg
  have hdp : DifferentiableAt ℝ (p 0) x :=
    (hds.inv hpos.ne').smul (differentiableAt_id.add hdu)
  have hdp' (j) : DifferentiableAt ℝ (p (δ j)) x :=
    envelope_slope_differentiable hk hu hl (hd j) hx hdu
  have h0 : ∀ᶠ y in 𝓝 x, s 0 y • p 0 y = y + u y :=
    Filter.Eventually.mono (isOpen_interior.mem_nhds hx) hsp
  let J (y : Model.X n) := ContinuousLinearMap.id ℝ (Model.X n) +
      fderiv ℝ u x + (innerSL ℝ y).smulRight y
  have hJ : Continuous J := by
    unfold J
    exact continuous_const.add (((ContinuousLinearMap.smulRightL ℝ (Model.X n) (Model.X n)).continuous.comp
      (innerSL ℝ).continuous).clm_apply continuous_id)
  have he : fderiv ℝ (p 0) x = (s 0 x)⁻¹ • J (p 0 x) :=
    slope_differential_formula hpos h0 (hg x hx) hdp hdu
  have hG : Tendsto (fun j => fderiv ℝ (p (δ j)) x) atTop (𝓝 (fderiv ℝ (p 0) x)) := by
    rw [he]
    refine (hit.smul ((hJ.tendsto _).comp hpt)).congr' (Eventually.of_forall fun j => ?_)
    have hpos' (z) (hz : z ∈ K) : 0 < s (δ j) z := envelope_height_positive hk (hd j) hz
    have hsp' : ∀ᶠ y in 𝓝 x, s (δ j) y • p (δ j) y = y + u y := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      exact smul_inv_smul₀ (hpos' _ hy).ne' _
    exact (slope_differential_formula (hpos' _ (interior_subset hx)) hsp'
      (envelope_slope_gradient hk hu hl (hd j) hx) (hdp' j) hdu).symm
  refine ⟨hdp',hpt,hG,?_⟩
  have hD : Continuous (fderiv ℝ (normal (X := Model.X n))) :=
    normal_C1.continuous_fderiv one_ne_zero
  rw [fderiv_comp x (normal_deriv _).differentiableAt hdp]
  have hcomp : Continuous (fun z : (Model.X n →L[ℝ] Model.X n) ×
        (Model.X n →L[ℝ] Model.X n) => z.1.comp z.2) :=
      continuous_fst.clm_comp continuous_snd
  refine ((hcomp.tendsto _).comp (((hD.tendsto _).comp hpt).prodMk_nhds hG)).congr' ?_
  exact Eventually.of_forall fun j => (fderiv_comp x (normal_deriv _).differentiableAt (hdp' j)).symm

end Crossing.Contact
end
