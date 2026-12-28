import Frontier.ModulusIntersection

/-! Paper I, Proposition 7.5. The same minimizing body and the same
residual work in the classification and the intersection formula. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Papers.EuclideanDrops
open Crossing.Contact

theorem flatness {n : ℕ} (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v)
    {g : Model.X n → ℝ} (hg : Model.potential g)
    {K : Set (Model.X n)} (hk : Model.body K) (hK : Model.minimizer g v K)
    {m : ℝ} (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    let h := modulusResidual g m (Model.center K)
    let A := flatTranslations h K
    A = (⋂ x ∈ K, {a | h (x+a) ≤ h x}) ∧
      ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
        (Model.energy g E < ⊤ →
          (Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E ↔
            Model.translate K E) ∧
          (0 < m →
            (Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
              = Model.energy g E ↔ ∃ a ∈ A, E =ᵐ[volume] ((fun z => z+a) '' K)))) ∧
        (m = 0 →
          (Model.minimizer g v E ↔ ∃ a ∈ A, E =ᵐ[volume] ((fun z => z+a) '' K))) := by
  intro h A
  refine ⟨modulus_flat_intersection hn hv hg (convexMin_of_body_minimizer hk hK) hm hc,?_⟩
  intro E he hvol
  refine ⟨fun hf => ⟨(measurable_bregman_and_equality hn hg hk hK he hvol).2 hf,
    fun _ => (measurable_modulus_and_equality hn hg hk hK hm hc he hvol).2 hf⟩,?_⟩
  intro hz
  have hid : h = g := by funext x; simp [h,modulusResidual,hz]
  unfold A
  rw [hid]
  constructor
  · intro hmin
    exact (minimizer_iff_flat_translation hn hv hg hk hK hmin.1).mp hmin
  rintro ⟨a,ha,hE⟩
  have hf : Model.perimeter E < ⊤ := by
    rw [perimeter_congr_ae hE,perimeter_translation]
    exact hK.1.2.1.2
  exact (minimizer_iff_flat_translation hn hv hg hk hK
    (show Model.adm v E from ⟨hv,⟨he,hf⟩,hvol⟩)).mpr ⟨a,ha,hE⟩

end Crossing.Papers.EuclideanDrops
end
