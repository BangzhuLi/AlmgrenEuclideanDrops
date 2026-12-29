module

public import Frontier.BVCauchy
public import Frontier.BVConcentration
public import Frontier.StationaryBalance
public import Frontier.PerimeterTranslation

@[expose] public section

/-! Recentring a uniformly bounded perimeter sequence of fixed positive volume. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {A : ℕ → Set (Model.X n)} {m P : ℝ}

theorem bv_recenter (ha : ∀ j, Model.adm m (A j))
    (hp : ∀ j, (Model.perimeter (A j)).toReal ≤ P) :
    ∃ (b : ℕ → Model.X n) (r c : ℝ), 0 < r ∧ 0 < c ∧
      ∀ j, let E := ((fun x => x + -b j) '' A j)
           b j ∈ A j ∧ Model.adm m E ∧ (Model.perimeter E).toReal ≤ P ∧
           c ≤ volume.real (E ∩ ball 0 r) := by
  have hP : 0 ≤ P := ENNReal.toReal_nonneg.trans (hp 0)
  obtain ⟨r,c,hr,hc,hb⟩ := uniform_mass_ball n (ha 0).1 hP
  choose b hmem hmass using fun j => hb _ (ha j) (hp j)
  refine ⟨b,r,c,hr,hc,fun j => ?_⟩
  let T := fun x => x + -b j
  let E := T '' A j
  have hm : MeasurableSet E :=
    (MeasurableEquiv.addRight (-b j)).measurableEmbedding.measurableSet_image' (ha j).2.1.1
  have hv : volume E = volume (A j) := volume_translated (ha j).2.1.1 _
  have hq : Model.perimeter E = Model.perimeter (A j) := perimeter_translation _ _
  refine ⟨hmem j,⟨(ha j).1,⟨hm,hq.trans_lt (ha j).2.1.2⟩,hv.trans (ha j).2.2⟩,
    by change (Model.perimeter E).toReal ≤ P; rw [hq]; exact hp j,?_⟩
  have hsub : T '' (A j ∩ ball (b j) r) ⊆ E ∩ ball 0 r := by
    rintro _ ⟨x,⟨hx,hxr⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    simpa only [T,mem_ball_zero_iff,← sub_eq_add_neg,← dist_eq_norm] using
      (show dist x (b j) < r from hxr)
  have hvol := volume_translated ((ha j).2.1.1.inter
    (measurableSet_ball : MeasurableSet (ball (b j) r))) (-b j)
  refine (hmass j).trans ?_
  rw [measureReal_def,← hvol]
  exact measureReal_mono hsub (ne_top_of_le_ne_top measure_ball_ne_top
    (measure_mono inter_subset_right))

end Crossing.Contact
end
