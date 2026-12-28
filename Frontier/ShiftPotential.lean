import Frontier.ConvexExistence
import Frontier.BodyPerimeter

/-! Addition of a constant to a finite potential preserves every
minimizer within the convex class at its prescribed volume. -/
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g : Model.X n → ℝ} {K : Set (Model.X n)} {v : ℝ}

theorem drop_potential_add_const (hg : Model.potential g) (c : ℝ) :
    Model.potential (fun x => g x + c) := by
  refine ⟨hg.1.add (convexOn_const c convex_univ),?_⟩
  intro B
  obtain ⟨R,hR⟩ := hg.2 (B-c)
  exact ⟨R,fun x hx => by linarith [hR x hx]⟩

theorem convex_min_add_const (hg : Model.potential g) (hm : Model.convexMin g v K)
    (c : ℝ) : Model.convexMin (fun x => g x + c) v K := by
  have h (E : Set (Model.X n)) (he : Model.body E) :
      Model.energy (fun x => g x + c) E = Model.energy g E + ((volume.real E * c : ℝ) : EReal) := by
    have hf : Model.finitePerimeter E := ⟨he.1.measurableSet,body_perimeter_lt_top he⟩
    have hi : IntegrableOn g E volume := hg.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact he.1
    have hc : IntegrableOn (fun _ => c) E := integrableOn_const he.1.measure_ne_top
    rw [energy_eq_real_bounded hf he.1.isBounded hg,
      energy_eq_real_bounded hf he.1.isBounded (drop_potential_add_const hg c),
      integral_add hi hc,setIntegral_const,smul_eq_mul,← EReal.coe_add,add_assoc]
  refine ⟨hm.1,hm.2.1,?_⟩
  intro E he hv
  have eq : volume.real E = volume.real K := by
    rw [Measure.real,Measure.real,hv,hm.2.1]
  rw [h E he,h K hm.1,eq]
  exact add_le_add (hm.2.2 E he hv) le_rfl

end Crossing.Contact
end
