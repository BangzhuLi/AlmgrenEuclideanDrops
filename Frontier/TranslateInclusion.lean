module

public import Frontier.StationaryBalance
public import Frontier.HullSupport

@[expose] public section

/-! Equal-volume inclusion and composition of translations modulo null sets. -/
open Set Filter MeasureTheory Metric
noncomputable section

namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)}

/-- An actual inclusion in a translate and equality of masses force
equality up to null sets. No condition on the boundary is needed. -/
theorem translate_of_inclusion (hk : Model.body K) (he : Model.body E)
    (hm : volume E = volume K)
    (hi : ∃ a : Model.X n, ∀ x ∈ E, x + a ∈ K) : Model.translate K E := by
  obtain ⟨a, ha⟩ := hi
  have hsub : E ⊆ (fun x => x + -a) '' K := fun x hx =>
    ⟨x + a, ha x hx, add_neg_cancel_right x a⟩
  have hvol := volume_translated hk.1.measurableSet (-a)
  exact ⟨-a, ae_eq_of_subset_of_measure_ge hsub (hvol.trans hm.symm).le
    he.1.measurableSet.nullMeasurableSet (hvol.trans_ne hk.1.measure_lt_top.ne)⟩

private theorem mem_shift_iff {a x : Model.X n} :
    x ∈ (fun y => y + a) '' E ↔ x + -a ∈ E := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [add_neg_cancel_right] using hy
  · intro hx
    exact ⟨x + -a,hx,neg_add_cancel_right x a⟩

/-- Push null equality through a translation, without choosing measurable
representatives of the sets. -/
theorem ae_eq_translate (he : E =ᵐ[volume] F) (a : Model.X n) :
    (fun x => x + a) '' E =ᵐ[volume] (fun x => x + a) '' F := by
  have h : ∀ᵐ z ∂volume, z ∈ E ↔ z ∈ F := by
    filter_upwards [he] with z hz
    exact iff_of_eq hz
  filter_upwards [(measurePreserving_add_right volume (-a)).quasiMeasurePreserving.ae h]
    with x hx
  apply propext
  rw [mem_shift_iff,mem_shift_iff]
  exact hx

theorem translate_symm (he : Model.translate K E) : Model.translate E K := by
  obtain ⟨a,ha⟩ := he
  refine ⟨-a, ?_⟩
  have h := (ae_eq_translate ha (-a)).symm
  simpa only [image_image, add_neg_cancel_right, image_id'] using h

theorem translate_trans (he : Model.translate K E) (hf : Model.translate E F) :
    Model.translate K F := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hf
  refine ⟨a+b, ?_⟩
  simpa only [image_image, add_assoc] using hb.trans (ae_eq_translate ha b)

/-- Even without a measurability assumption, every interior point belongs
to the interior of the hull of the restricted-volume support. -/
theorem interior_subset_support_hull (E : Set (Model.X n)) :
    interior E ⊆ interior (convexHull ℝ (volume.restrict E).support) := by
  refine interior_maximal ?_ isOpen_interior
  intro x hx
  apply subset_convexHull ℝ _
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (mem_interior_iff_mem_nhds.mp hx))
  have hE : ball x r ⊆ E := hsub.trans inter_subset_right
  refine lt_of_lt_of_le ?_ (measure_mono (hsub.trans inter_subset_left))
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hE]
  exact isOpen_ball.measure_pos volume ⟨x,mem_ball_self hr⟩

end Crossing.Contact
end
