import Frontier.BodyPerimeter
import Frontier.StationaryBalance
import Frontier.ConvexRolling

/-! Move the common ball to the origin while making the potential
coercive. Nonnegativity on the entire space suffices. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

theorem translated_rolling_body (hk : Model.body K) (o : Model.X n) :
    Model.body ((fun x => x+o) '' K) := by
  refine ⟨hk.1.image (continuous_id.add continuous_const),?_,?_⟩
  · rw [← add_singleton]
    exact hk.2.1.add (convex_singleton _)
  apply (hk.2.2.image (fun x => x+o)).mono
  exact interior_maximal (image_mono interior_subset)
    (isOpenMap_add_right o _ isOpen_interior)

theorem translate_back_inner_spheres (hs : InnerSpheres ((fun x => x + -o) '' K) r) :
    InnerSpheres K r := by
  intro p u hp x hx
  have hout : Outer ((fun y => y + -o) '' K) (p + -o) u := by
    refine ⟨mem_image_of_mem _ hp.1,hp.2.1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [add_sub_add_right_eq_sub]
    exact hp.2.2 z hz
  have hh : x + -o ∈ closedBall (p + -o - r • u) r := by
    rw [show p + -o - r • u = (p - r • u) + -o by abel,
      mem_closedBall,dist_add_right]
    exact hx
  obtain ⟨y,hy,he⟩ := hs _ _ hout hh
  have hxy : y = x := add_right_cancel he
  exact hxy ▸ hy

/-- A lower bound is sufficient for the energy identity before
translation. The original potential need not be coercive. -/
theorem rolling_body_energy_translation (hc : ConvexOn ℝ univ g)
    (hb : BddBelow (range g)) (hk : Model.body K) (o : Model.X n) :
    Model.energy g ((fun z => z+o) '' K) =
      (((Model.perimeter K).toReal + ∫ x in K, g (x+o) : ℝ) : EReal) := by
  have h := translated_rolling_body hk o
  have hf : Model.finitePerimeter ((fun z => z+o) '' K) :=
    ⟨h.1.measurableSet,body_perimeter_lt_top h⟩
  have he : MeasurableEmbedding (fun z => z+o) :=
    (MeasurableEquiv.addRight o).measurableEmbedding
  rw [energy_eq_real hf h.1.measure_ne_top hb
    (hc.locallyLipschitz.continuous.continuousOn.integrableOn_compact h.1),
    perimeter_translation,(measurePreserving_add_right volume o).setIntegral_image_emb he]

end Crossing.Contact
end
