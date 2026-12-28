import Frontier.StationaryPair
import Frontier.LayerGraphIntegral

/-! The exact original loss gives an inverse excess with no free majorant. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p : Model.X n → Model.X n}
  {φ Φ ψ β J τ σ g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L R L₀ : ℝ≥0} {A B C a δ c : ℝ} {x y z t : Model.X n}

theorem ZeroScalePair.exact_defect
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (h : ZeroScalePair K E (slope (envelope K) u 0) φ H U)
    (hi : IntegrableOn (weightedInverseTrace (slope (envelope K) u 0) H
      (fun x => (radius (envelope K) u x)⁻¹)) K volume) :
    let p := slope (envelope K) u 0
    let b := fun x => (radius (envelope K) u x)⁻¹
    TransportDefect K E p φ (dualValue φ) H U b (weightedInverseTrace p H b) := by
  intro p b
  obtain ⟨_,hp,ha,_,hg⟩ := interior_slope_geometry hn hk hu hl
  have hh := h.forward_hessian.filter_mono ha.ae_le
  have hd := hh
  rw [← h.backward] at hd
  have hm := ae_of_ae_map (gradient_measurable _).aemeasurable hd
  have hy := (hm.and h.right).mono fun _ h' => And.intro h'.1.1 h'.2
  obtain ⟨hiE,_,hpos⟩ := paired_inverse_perimeter hn he hv h.convex hy h.inverse_hessian
  have ht : ∀ᵐ x ∂volume.restrict K,
      0 ≤ weightedInverseTrace p H b x ∧
      InverseExcess (fderiv ℝ p x).toLinearMap (H (p x)).toLinearMap
        (U (gradient φ (p x))).toLinearMap (b x) (weightedInverseTrace p H b x) := by
    have hi' : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
      rw [← interior_body_volume_eq hk]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [hi',hg,h.jacobians,ae_of_ae_map hp hh] with x hx hG hJ hH
    obtain ⟨hR,heq,_⟩ := interior_radius_normal hn hk hu hl hx
    have hlow := hG.2.2.2.2
    rw [heq] at hlow
    have happ := exact_applied_of_pair hG.1 hG.2.2.1 hG.2.1 hH hJ.1 hJ.2
      (inv_pos.mpr hR) hlow le_rfl
    obtain ⟨_,⟨N,h₁,h₂,h₃,_,h₄⟩,_⟩ := happ
    have h5 := h₄.inverse
    refine ⟨?_,N,h₁,h₂,h₃,h5,?_⟩
    · unfold weightedInverseTrace
      rw [adjTrace_eq_inverse hJ.1 h₂]
      simpa only [Model.X,finrank_euclideanSpace_fin] using h5
    · unfold weightedInverseTrace
      rw [adjTrace_eq_inverse hJ.1 h₂]
      simp only [Model.X,finrank_euclideanSpace_fin,le_refl]
  exact ⟨hiE,hpos,hi,ht.mono fun _ h' => h'.1,ht.mono fun _ h' => h'.2⟩

end Crossing.Contact
end
