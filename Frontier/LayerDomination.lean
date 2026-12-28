import Frontier.SelectedLayer
import Frontier.CompleteSelection

/-! Uniform transfer to a dominated boundary law.
The domination hypothesis is an explicit obligation, not a formal proof
of equality of perimeter and surface measure. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Alignment
variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {v : ℝ}

theorem recenter_finite_for_layer (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hfin : volume E ≠ ⊤) (t : Model.X n) :
    let F := (fun y => y - t) '' E
    Model.finitePerimeter F ∧ volume F ≠ ⊤ := by
  dsimp only
  have hf : (fun y => y - t) '' E = (fun y => y + t) ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · intro hy
      exact ⟨y + t,hy,add_sub_cancel_right y t⟩
  obtain ⟨μ,hμ,_⟩ := exists_unique_perimeterMeasure hn he hfin
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hf]
    exact (measurable_id.add measurable_const) he.1
  · rw [← (hμ.recenter t).total, Measure.map_apply
      (show Measurable (fun y : Model.X n => y - t) from measurable_id.sub measurable_const) MeasurableSet.univ, preimage_univ, hμ.total]
    exact he.2
  · rw [hf, (measurePreserving_add_right volume t).measure_preimage he.1.nullMeasurableSet]
    exact hfin

theorem boundary_square_le_of_domination {μ ν : Measure (Model.X n)}
    [IsFiniteMeasure μ] {A : ℝ} (hA : 0 ≤ A)
    (h : ν ≤ ENNReal.ofReal A • μ) (S : Set (Model.X n)) :
    (∫ y, (min 1 (infDist y S)) ^ 2 ∂ν) ≤
      A * (∫ y, (min 1 (infDist y S)) ^ 2 ∂μ) := by
  let f : Model.X n → ℝ := fun y => (min 1 (infDist y S)) ^ 2
  have hc : Continuous f :=
    (continuous_const.min (continuous_infDist_pt S)).pow 2
  have hi : Integrable f μ := by
    refine (integrable_const (μ := μ) (1:ℝ)).mono' hc.aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    have h₀ : 0 ≤ min 1 (infDist y S) := le_min zero_le_one infDist_nonneg
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f y from sq_nonneg _)]
    unfold f
    rw [sq]
    exact (mul_le_of_le_one_right h₀ (min_le_left _ _)).trans (min_le_left _ _)
  have hh := integral_mono_measure (f := f) h
    (ae_of_all _ fun y => show 0 ≤ f y from sq_nonneg _)
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA, smul_eq_mul] at hh
  exact hh

def HasLayerLaw (g : Model.X n → ℝ) (K : Set (Model.X n)) (v : ℝ)
    (θ : Set (Model.X n) → Measure (Model.X n)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Model.X n), Model.finitePerimeter E →
    volume E = ENNReal.ofReal v → IntegrableOn id E →
    ∃ (π : Measure (Model.X n × Model.X n)) (t : Model.X n),
      Model.coupling K E π ∧ (∀ z, planCost π t ≤ planCost π z) ∧
      let F := (fun y => y-t) '' E
      planCost π t + volume.real (symmDiff F K)^2 +
        (∫ y, (min 1 (infDist y (frontier K)))^2 ∂θ F) +
        (∫ y in symmDiff F K, min 1 (infDist y (frontier K))) ≤ C * Model.gap g K E

theorem HasLimitLayer.transfer_dominated (h : HasLimitLayer g K v)
    (hn : 1 ≤ n) (θ : Set (Model.X n) → Measure (Model.X n))
    {A : ℝ} (hA : 0 ≤ A)
    (hθ : ∀ (F : Set (Model.X n)) (μ : Measure (Model.X n)),
      Model.finitePerimeter F → volume F ≠ ⊤ → IsPerimeterMeasure F μ →
      θ F ≤ ENNReal.ofReal A • μ) : HasLayerLaw g K v θ := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨(1 + A) * C, mul_pos (by linarith) hC, ?_⟩
  intro E he hvol hi
  obtain ⟨π,t,hπ,ht,hrest⟩ := H E he hvol hi
  refine ⟨π,t,hπ,ht,?_⟩
  let F := (fun y => y-t) '' E
  obtain ⟨μ,hμ,hsum⟩ := hrest
  have hfin : volume E ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  obtain ⟨hf,hf'⟩ := recenter_finite_for_layer hn he hfin t
  let : IsFiniteMeasure μ := ⟨hμ.total.trans_lt hf.2⟩
  let W := fun y => min 1 (infDist y (frontier K))
  let B := fun ν : Measure (Model.X n) => ∫ y, (W y)^2 ∂ν
  let V := ∫ y in symmDiff F K, W y
  let T := planCost π t + volume.real (symmDiff F K)^2
  have hT : 0 ≤ T := by
    refine add_nonneg ?_ (sq_nonneg _)
    exact integral_nonneg fun _ => le_min zero_le_one (sq_nonneg _)
  have hV : 0 ≤ V := integral_nonneg fun _ => le_min zero_le_one infDist_nonneg
  have hB : 0 ≤ B μ := integral_nonneg fun _ => sq_nonneg _
  have hle : B (θ F) ≤ A * B μ :=
    boundary_square_le_of_domination hA (hθ F μ hf hf' hμ) (frontier K)
  change T + B μ + V ≤ C * Model.gap g K E at hsum
  change T + B (θ F) + V ≤ (1 + A) * C * Model.gap g K E
  calc
    _ ≤ (1 + A) * (T + B μ + V) := by
      nlinarith [mul_nonneg hA hT, mul_nonneg hA hV]
    _ ≤ _ := by
      rw [mul_assoc (1 + A) C]
      exact mul_le_mul_of_nonneg_left hsum (by linarith)

theorem HasLimitLayer.transfer_scaled (h : HasLimitLayer g K v)
    (hn : 1 ≤ n) (θ : Set (Model.X n) → Measure (Model.X n))
    {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hθ : ∀ (F : Set (Model.X n)) (μ : Measure (Model.X n)),
      Model.finitePerimeter F → volume F ≠ ⊤ → IsPerimeterMeasure F μ →
      θ F ≤ ENNReal.ofReal D • μ) :
    HasLayerLaw g K v (fun F => ENNReal.ofReal b • θ F) := by
  refine h.transfer_dominated hn _ (mul_nonneg hb hD) ?_
  intro F μ hf hv hμ
  rw [ENNReal.ofReal_mul hb, mul_smul]
  refine Measure.le_iff'.mpr fun s => ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp (hθ F μ hf hv hμ) s) bot_le

end Crossing.Contact
end
