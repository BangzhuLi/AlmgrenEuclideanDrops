module

public import Frontier.RollingBall
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {t δ : ℝ}

/-- Every open cap of positive depth has strictly positive mass. A maximizing
point belongs to the closure of the interior, including at nonsmooth points. -/
theorem cap_volume_pos (hk : Model.body K) (u : Model.X n) (ht : 0 < t) :
    0 < volume.real (K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t)}) := by
  let O := {x : Model.X n | 0 < inner ℝ u x - (bodySupport K u - t)}
  have ho : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨z,hz,hmax,_⟩ := bodySupport_max hk u
  have hz' : z ∈ closure (interior K) := by
    rw [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2]
    exact subset_closure hz
  have hzo : z ∈ O := by
    change 0 < inner ℝ u z - (bodySupport K u - t)
    rw [hmax, sub_sub_cancel]
    exact ht
  have hne := mem_closure_iff.mp hz' O ho hzo
  have hs : O ∩ interior K ⊆ K ∩ O := fun _ hx => ⟨interior_subset hx.2,hx.1⟩
  have hp := ((ho.inter isOpen_interior).measure_pos volume hne).trans_le (measure_mono hs)
  exact ENNReal.toReal_pos hp.ne'
    ((measure_mono inter_subset_left).trans_lt hk.1.measure_lt_top).ne

/-- Contracting a cap towards its apex lands strictly above the layer.
We estimate its complement directly, with no assumption on the measure
of the cutting hyperplane. -/
theorem cap_layer_retained (hk : Model.body K) (u : Model.X n)
    (hd : 0 < δ) (hdt : δ < t) :
    (1 - δ/t)^n * volume.real (K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t)}) ≤
      volume.real (K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t)}) -
      volume.real (K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t) ∧
        inner ℝ u x - (bodySupport K u - t) < δ}) := by
  let w := fun x : Model.X n => inner ℝ u x - (bodySupport K u - t)
  let Q := K ∩ {x | 0 < w x}
  let S := K ∩ {x | 0 < w x ∧ w x < δ}
  have hw : Continuous w := by unfold w; fun_prop
  have hm : MeasurableSet Q := hk.1.measurableSet.inter (isOpen_lt continuous_const hw).measurableSet
  have hs : MeasurableSet S := hk.1.measurableSet.inter
    ((isOpen_lt continuous_const hw).inter (isOpen_lt hw continuous_const)).measurableSet
  have hsub : S ⊆ Q := fun _ hx => ⟨hx.1,hx.2.1⟩
  have hfin : volume Q < ⊤ := (measure_mono inter_subset_left).trans_lt hk.1.measure_lt_top
  obtain ⟨z,hz,hmax,_⟩ := bodySupport_max hk u
  have ht := hd.trans hdt
  let a := δ/t
  let r := 1-a
  have ha : 0 < a := div_pos hd ht
  have hr : 0 < r := sub_pos.mpr ((div_lt_one ht).mpr hdt)
  have har : a + r = 1 := add_sub_cancel _ _
  have hat : a * t = δ := div_mul_cancel₀ _ ht.ne'
  have hmap : r • Q ⊆ (fun y => a • z + y) ⁻¹' (Q \ S) := by
    rintro _ ⟨x,hx,rfl⟩
    have hw' : w (a • z + r • x) = δ + r * w x := by
      unfold w
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hmax,← hat]
      unfold r
      ring
    have hlt : δ < w (a • z + r • x) := by
      rw [hw']
      exact lt_add_of_pos_right _ (mul_pos hr hx.2)
    exact ⟨⟨hk.2.1 hz hx.1 ha.le hr.le har,hd.trans hlt⟩,fun h => hlt.not_ge h.2.2.le⟩
  have hvol := measure_mono (μ := volume) hmap
  rw [Measure.addHaar_smul_of_nonneg volume hr.le,
    (measurePreserving_add_left volume (a • z)).measure_preimage (hm.diff hs).nullMeasurableSet,
    show Module.finrank ℝ (Model.X n) = n by simp [Model.X]] at hvol
  have h := ENNReal.toReal_mono ((measure_mono sdiff_subset).trans_lt hfin).ne hvol
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at h
  rw [← measureReal_sdiff hsub hs hfin.ne]
  exact h

/-- The layer between heights 0 and δ in a cap of depth t has mass
at most n δ / t times that of the cap. No direction normalization required. -/
theorem cap_layer_volume_le (hk : Model.body K) (u : Model.X n)
    (hd : 0 < δ) (hdt : δ < t) :
    volume.real (K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t) ∧
      inner ℝ u x - (bodySupport K u - t) < δ}) ≤
    (n : ℝ) * δ / t * volume.real (K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t)}) := by
  have h := cap_layer_retained hk u hd hdt
  have hlt : δ/t < 1 := (div_lt_one (hd.trans hdt)).mpr hdt
  have hb := one_add_mul_le_pow (by linarith only [hlt] : -2 ≤ -(δ/t)) n
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg, ← mul_div_assoc] at hb
  have hm := mul_le_mul_of_nonneg_right hb (measureReal_nonneg
    (μ := volume) (s := K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t)}))
  linarith only [hm,h]

end Crossing.Contact
end
