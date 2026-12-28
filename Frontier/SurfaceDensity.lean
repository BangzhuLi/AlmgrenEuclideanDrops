import Frontier.ReducedCone
import Frontier.LayerSurface
import Frontier.ConeProjection
import Frontier.ChartDensityLimit

/-! The Euclidean normalization of Hausdorff measure has exact unit
ball density on the reduced boundary, including ambient dimension one. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open LiMath.Measure.FlatHausdorff
variable {n : ℕ} {E : Set (Model.X n)}

theorem reduced_surface_density (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) :
    ∀ᵐ x ∂reducedSurface E,
      Tendsto (fun r : ℝ => (reducedSurface E).real (closedBall x r) / r^(n-1))
        (𝓝[>] 0) (𝓝 (volume.real (closedBall (0 : Model.X (n-1)) 1))) := by
  let d := n-1
  have hh := (isPerimeterNormal_outerNormal hn he hv).borel he
  have hdef : reducedSurface E =
      (ENNReal.ofReal (factor d) • hausdorffMeasure (d:ℝ)).restrict (reducedBoundary E) := by
    rw [Measure.restrict_smul]; rfl
  let : IsFiniteMeasure (reducedSurface E) := by
    let : IsFiniteMeasure (rawReducedMeasure E) := rawReduced_finite hn he hv
    exact ⟨by rw [reducedSurface,Measure.smul_apply,smul_eq_mul]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  let : IsFiniteMeasure ((ENNReal.ofReal (factor d) • hausdorffMeasure (d:ℝ)).restrict
      (reducedBoundary E)) := by rw [← hdef]; infer_instance
  rw [hdef]
  apply ae_density_of_chart_covers (V := Model.X d) (d := d)
    (by simp [Model.X]) hh
  intro a ha ha'
  obtain ⟨I,K,v,hcov,hdata⟩ := reduced_compact_cone_cover hn he hv
    (show 0 < 1-a by linarith) (by linarith)
  refine ⟨Set.range K,Set.countable_range K,?_,?_⟩
  · rw [sUnion_range]
    exact (ae_restrict_mem hh).mono fun _ hx => hcov hx
  rintro _ ⟨i,rfl⟩
  obtain ⟨hk,hu,hcone⟩ := hdata i
  let e : tangentSpace (v i) ≃ₗᵢ[ℝ] Model.X d :=
    ((stdOrthonormalBasis ℝ _).reindex (finCongr (tangentSpace_dim hu))).repr
  refine ⟨hk,e ∘ chartCoordinate hu,?_,?_⟩
  · have hl := e.isometry.lipschitzWith.comp (chartCoordinate_nonexpanding hu)
    simpa using hl.lipschitzOnWith (s := K i)
  intro x hx y hy
  simp only [Function.comp_apply,e.isometry.dist_eq]
  have hle : a ≤ Real.sqrt (1-(1-a)^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine (mul_le_mul_of_nonneg_right hle dist_nonneg).trans
    (chartCoordinate_cone_lower hu (by linarith : 0 ≤ 1-a) (by linarith) ?_)
  rw [← dist_eq_norm,dist_comm x y]
  exact hcone y hy x hx

end Crossing.Contact
end
