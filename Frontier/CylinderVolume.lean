module

public import Frontier.ChartSurface
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-! Exact tangent cylinders for the local Gauss formula. Splitting
off the normal uses an orthogonal identification with the L² product.
The Hausdorff normalization is chosen once on a fixed Euclidean space
and transported to every tangent plane, including dimension zero. -/
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {u : Model.X n}

private def tangentSplit (hu : ‖u‖ = 1) : Model.X n ≃ₗ[ℝ] tangentSpace u × ℝ where
  toFun x := (chartCoordinate hu x, inner ℝ u x)
  map_add' x y := by simp [inner_add_right]
  map_smul' c x := by simp [real_inner_smul_right]
  invFun z := (z.1 : Model.X n) + z.2 • u
  left_inv x := by
    change P u x + inner ℝ u x • u = x
    rw [P_apply,sub_add_cancel]
  right_inv z := by
    obtain ⟨w,t⟩ := z
    have hw : inner ℝ u (w : Model.X n) = 0 := w.property
    have ht : inner ℝ u ((w : Model.X n) + t • u) = t := by
      rw [inner_add_right,hw,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hu,one_pow,mul_one,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change P u ((w : Model.X n) + t • u) = (w : Model.X n)
      rw [P_apply,ht,add_sub_cancel_right]
    · exact ht

private def tangentSplitIso (hu : ‖u‖ = 1) :
    Model.X n ≃ₗᵢ[ℝ] WithLp 2 (tangentSpace u × ℝ) where
  toLinearEquiv := (tangentSplit hu).trans (WithLp.linearEquiv 2 ℝ _).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖P u x‖^2 + ‖inner ℝ u x‖^2 = ‖x‖^2
    rw [P_apply,norm_sub_sq_real,real_inner_smul_right,real_inner_comm u x,norm_smul,hu,
      mul_one,Real.norm_eq_abs,sq_abs]
    ring

/-- Orthogonal tangent and normal coordinates send Euclidean volume to
the product volume without an additional Jacobian factor. -/
theorem cylinder_measurePreserving (p : Model.X n) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun x => (chartCoordinate hu (x-p),inner ℝ u (x-p)))
      volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (tangentSpace u) ℝ).comp
    ((tangentSplitIso hu).measurePreserving.comp (measurePreserving_sub_right volume p))

/-- Volume of a tangent cylinder relative to its actual tangent plane. -/
theorem cylinder_volume (p : Model.X n) {u : Model.X n} (hu : ‖u‖ = 1)
    {C : Set (tangentSpace u)} (hc : IsCompact C) {a b : ℝ} (hab : a < b) :
    volume.real {x : Model.X n | chartCoordinate hu (x-p) ∈ C ∧ inner ℝ u (x-p) ∈ Set.Ioo a b} =
      (b-a) * volume.real C := by
  have h := (cylinder_measurePreserving p hu).measure_preimage
    (hc.measurableSet.prod (measurableSet_Ioo (a := a) (b := b))).nullMeasurableSet
  rw [Measure.prod_prod,Real.volume_Ioo] at h
  exact (congrArg ENNReal.toReal h).trans (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),mul_comm]
    rfl)

/-- One constant works on all tangent spaces of the prescribed dimension.
Its value is the ratio of the Haar measures on the standard model. -/
theorem tangent_measure (n : ℕ) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ u : Model.X n, ‖u‖ = 1 →
      (volume : Measure (tangentSpace u)) = a • hausdorffMeasure ((n-1:ℕ):ℝ) := by
  let V := Model.X (n-1)
  let μ : Measure V := hausdorffMeasure (Module.finrank ℝ V)
  have hd : Module.finrank ℝ V = n-1 := by simp [V,Model.X]
  let c := Measure.addHaarScalarFactor (volume : Measure V) μ
  have he : (volume : Measure V) = c • hausdorffMeasure ((n-1:ℕ):ℝ) := by
    have h : (volume : Measure V) = c • hausdorffMeasure (Module.finrank ℝ V) :=
      Measure.isAddLeftInvariant_eq_smul volume μ
    rw [hd] at h
    exact h
  refine ⟨c,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure volume μ,?_⟩
  intro u hu
  let e : tangentSpace u ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ (tangentSpace u)).reindex (finCongr (tangentSpace_dim hu))).repr
  ext S hS
  have h₁ := e.symm.measurePreserving.measure_preimage hS.nullMeasurableSet
  have h₂ := (e.symm.toIsometryEquiv.measurePreserving_hausdorffMeasure
    ((n-1:ℕ):ℝ)).measure_preimage hS.nullMeasurableSet
  rw [← h₁,he,Measure.smul_apply,Measure.smul_apply]
  exact congrArg (c • ·) h₂

/-- A real form for the compact projected sets in the local flux identity. -/
theorem tangent_volume (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : Model.X n, ‖u‖ = 1 →
      ∀ C : Set (tangentSpace u), IsCompact C →
        volume.real C = a * (hausdorffMeasure ((n-1:ℕ):ℝ)).real C := by
  obtain ⟨a,ha,h⟩ := tangent_measure n
  refine ⟨a,ha,?_⟩
  intro u hu C _
  rw [Measure.real_def,h u hu,Measure.smul_apply,ENNReal.toReal_smul]
  rfl

end Crossing.Contact
end
