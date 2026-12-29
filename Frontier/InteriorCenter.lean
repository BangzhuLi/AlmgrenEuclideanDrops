module

public import Frontier.MixedApproximation

@[expose] public section

/-! The interior estimate used at the start of the collar argument.
After smoothing, the absolutely continuous energy and the singular
budget are both L¹ quantities. No coordinatewise BV chain rule is
needed here. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal ContDiff Pointwise
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {V : Set (Model.X n)} {Z : Model.X n → Model.X n} {B R : ℝ}


variable {W : ℕ → Model.X n → Model.X n} {e s : ℕ → Model.X n → ℝ}
  {ε : ℕ → ℝ} {D C S δ : ℝ}

/-- A common center under the smoothed density estimate and a
nonnegative integrable error with the singular budget. -/
theorem exists_center_of_density_approx
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hpos : volume V ≠ 0)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : ∀ x ∈ V, ‖x‖ ≤ R)
    (hw : ∀ j, ContDiff ℝ 1 (W j))
    (hwB : ∀ j x, x ∈ V → ‖W j x‖ ≤ B)
    (hD : 0 ≤ D)
    (hei : ∀ j, IntegrableOn (e j) V volume) (hsi : ∀ j, IntegrableOn (s j) V volume)
    (hen : ∀ j, ∀ᵐ x ∂volume.restrict V, 0 ≤ e j x)
    (hsn : ∀ j, ∀ᵐ x ∂volume.restrict V, 0 ≤ s j x)
    (hle : ∀ j, ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ (W j) x‖ ≤
      D * (Real.sqrt (e j x) + e j x) + s j x)
    (he : ∀ j, (∫ x in V, e j x) ≤ C * δ + ε j)
    (hs : ∀ j, (∫ x in V, s j x) ≤ S * δ + ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun j => W j x) atTop (𝓝 (Z x))) :
    ∃ u : Model.X n, ‖u‖ ≤ B ∧ IntegrableOn (fun x => ‖Z x-u‖^2) V volume ∧
      (∫ x in V, ‖Z x-u‖^2) ≤
        (4 * mixedPoincareConstant n R B * ((D^2+D)*C + S)) * δ := by
  let G := fun j x => D * Real.sqrt (e j x)
  let H := fun j x => D * e j x + s j x
  have hg (j) : (fun x => G j x^2) =ᵐ[volume.restrict V] fun x => D^2*e j x := by
    filter_upwards [hen j] with x hx
    simp only [G,mul_pow,Real.sq_sqrt hx]
  have hh (j) : (fun x => |H j x|) =ᵐ[volume.restrict V] H j := by
    filter_upwards [hen j,hsn j] with x hx hx'
    exact abs_of_nonneg (add_nonneg (mul_nonneg hD hx) hx')
  have hgi (j) : IntegrableOn (fun x => G j x^2) V volume :=
    ((hei j).const_mul (D^2)).congr (hg j).symm
  have hhi (j) : IntegrableOn (fun x => |H j x|) V volume :=
    (((hei j).const_mul D).add (hsi j)).congr (hh j).symm
  have hle' (j) : ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ (W j) x‖ ≤ G j x + H j x := by
    filter_upwards [hle j] with x hx
    unfold G H
    linarith only [hx]
  have ht : Tendsto (fun j => (D^2+D+1)*ε j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul (D^2+D+1)
  refine exists_center_of_mixed_approx hm hb hv hpos hR hB hr hw hwB hgi hhi hle' ?_ ht hlim
  intro j
  rw [integral_congr_ae (hg j),integral_congr_ae (hh j)]
  unfold H
  rw [integral_add ((hei j).const_mul D) (hsi j),integral_const_mul,integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (he j)
    (add_nonneg (sq_nonneg D) hD),hs j]

/-- Paper I §10.1, target-local squared error. Restricting the single
center estimate for the zero extension to V ∩ E gives exactly the
local input needed in the collar bound. -/
theorem exists_collar_center_of_density_approx
    {E : Set (Model.X n)} {X : Model.X n → Model.X n} (hEm : MeasurableSet E)
    (hm : MeasurableSet V) (hb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hpos : volume V ≠ 0)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : ∀ x ∈ V, ‖x‖ ≤ R)
    (hw : ∀ j, ContDiff ℝ 1 (W j))
    (hwB : ∀ j x, x ∈ V → ‖W j x‖ ≤ B)
    (hD : 0 ≤ D)
    (hei : ∀ j, IntegrableOn (e j) V volume) (hsi : ∀ j, IntegrableOn (s j) V volume)
    (hen : ∀ j, ∀ᵐ x ∂volume.restrict V, 0 ≤ e j x)
    (hsn : ∀ j, ∀ᵐ x ∂volume.restrict V, 0 ≤ s j x)
    (hle : ∀ j, ∀ᵐ x ∂volume.restrict V, ‖fderiv ℝ (W j) x‖ ≤
      D * (Real.sqrt (e j x) + e j x) + s j x)
    (he : ∀ j, (∫ x in V, e j x) ≤ C * δ + ε j)
    (hs : ∀ j, (∫ x in V, s j x) ≤ S * δ + ε j)
    (hε : Tendsto ε atTop (𝓝 0))
    (hlim : ∀ᵐ x ∂volume.restrict V, Tendsto (fun j => W j x) atTop
      (𝓝 (E.indicator (fun y => y-X y) x))) :
    ∃ u : Model.X n, ‖u‖ ≤ B ∧ IntegrableOn (fun y => ‖y-X y-u‖^2) (V ∩ E) volume ∧
      (∫ y in V ∩ E, ‖y-X y-u‖^2) ≤
        (4 * mixedPoincareConstant n R B * ((D^2+D)*C + S)) * δ := by
  let Z := E.indicator (fun y => y-X y)
  obtain ⟨u,hu,hi,hcost⟩ := exists_center_of_density_approx
    (Z := Z) hm hb hv hpos hR hB hr hw hwB hD hei hsi hen hsn hle he hs hε hlim
  have hsub : V ∩ E ⊆ V := inter_subset_left
  have heq : (fun y => ‖y-X y-u‖^2) =ᵐ[volume.restrict (V ∩ E)] fun y => ‖Z y-u‖^2 := by
    filter_upwards [ae_mono (restrict_mono (inter_subset_right : V ∩ E ⊆ E) le_rfl)
      (ae_restrict_mem (show MeasurableSet E from hEm))] with y hy
    simp only [Z,indicator_of_mem hy]
  refine ⟨u,hu,(hi.mono_set hsub).congr heq.symm,?_⟩
  rw [integral_congr_ae heq]
  exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => hsub h)).trans hcost


end Crossing.Contact
end
