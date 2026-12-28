import Frontier.OriginalUniformSequence
import Frontier.OriginalTotalFamily

/-! The variational boundary version of the common alignment estimate.
The geometric constants are uniform properties of the source family.
No competitor or choice of translation enters the constant. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ}

structure OriginalFamily (K : Set (Model.X n)) (v c M r R : ℝ)
    (S : ℕ → Set (Model.X n)) (f : ℕ → Model.X n → ℝ) (b : ℕ → ℝ) (e : ℕ → ℝ) : Prop where
  limit_body : Model.body K
  limit_normal : ∃ N : Model.X n → Model.X n, ∀ y w, Outer K y w → N y = w
  limit_mass : volume K = ENNReal.ofReal v
  convergence : Tendsto e atTop (𝓝 0)
  stationarity : ∀ j, StationaryGeometry (f j) (S j) (b j)
  smooth : ∀ j, ContDiff ℝ 2 (f j)
  convex : ∀ j, ConvexOn ℝ (S j) (f j)
  bound : ∀ j x, x ∈ S j → b j - f j x ≤ M
  chord : ∀ j, QuadraticSupport (S j) c
  lower : ∀ j, {z | signedSupport K z ≤ -e j} ⊆ S j
  upper : ∀ j, S j ⊆ {z | signedSupport K z ≤ e j}
  mass : ∀ j, volume (S j) = ENNReal.ofReal v
  inner : ∀ j, ∃ x, closedBall x r ⊆ S j
  rolling : ∀ j, InnerSpheres (S j) r
  outer : ∀ j, S j ⊆ closedBall 0 R

namespace OriginalFamily
variable {K : Set (Model.X n)} {v c M r R : ℝ}
  {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ} {b e : ℕ → ℝ}

theorem aligned_perimeter (h : OriginalFamily K v c M r R S f b e)
    (hn : 1 ≤ n) (hv : 0 < v)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 < R) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ∀ E : Set (Model.X n), Model.finitePerimeter E →
      volume E = volume (S j) → IntegrableOn id E →
      (∃! μ, IsPerimeterMeasure E μ) ∧
      ∀ (u : Model.X n → Model.X n) (L : ℝ≥0),
        Supports (envelope (S j)) u (S j) → LipschitzOnWith L u (S j) →
        let p := slope (envelope (S j)) u 0
        (∃ φ H U, ZeroScalePair (S j) E p φ H U) ∧
          ∀ φ H U, ZeroScalePair (S j) E p φ H U →
            let Y := gradient φ ∘ p
            let d := reducedInverseDeficit (S j) E p (dualValue φ) H U
              (fun z => (radius (envelope (S j)) u z)⁻¹)
            (∃ t, ∀ z, Alignment.cost (S j) Y t ≤ Alignment.cost (S j) Y z) ∧
            ∀ t, (∀ z, Alignment.cost (S j) Y t ≤ Alignment.cost (S j) Y z) →
              let F := (fun y => y-t) '' E
              (∀ μ, IsPerimeterMeasure E μ → Alignment.total (S j) E Y μ t ≤ C * d) ∧
              ∃ ν, IsPerimeterMeasure F ν ∧
                Alignment.cost (S j) Y t + volume.real (symmDiff F (S j)) ^ 2 +
                  (∫ y, (min 1 (infDist y (frontier (S j)))) ^ 2 ∂ν) +
                  (∫ y in symmDiff F (S j), min 1 (infDist y (frontier (S j)))) ≤ C * d := by
  obtain ⟨N,hN⟩ := h.limit_normal
  obtain ⟨A,hA,hmin⟩ := OriginalNearby.uniform_sequence hn hv
    h.limit_body hN h.limit_mass hc M h.convergence S
  obtain ⟨B,hB,htot⟩ := original_total_family hn hv hr hr' hR hc M
  refine ⟨B*(A+1),by positivity,?_⟩
  intro j E he hvol hE
  have hk := (h.stationarity j).1
  have hfin := hvol.trans_ne hk.1.measure_ne_top
  have hper := exists_unique_perimeterMeasure hn he hfin
  refine ⟨hper,?_⟩
  intro u L hu hl p
  have hsc := strict_of_support_gap hk.1.isClosed hk.2.1 hk.2.2 hc (h.chord j)
  refine ⟨exists_zero_scale_pair hn hk hu hl hsc he.1 hvol,?_⟩
  intro φ H U ht Y d
  let w : OriginalNearby K v c M (e j) :=
    ⟨S j,E,f j,b j,h.smooth j,h.stationarity j,h.convex j,h.bound j,h.chord j,
      h.lower j,h.upper j,h.mass j,⟨hv,he,hvol.trans (h.mass j)⟩,hE,u,L,hu,hl,φ,H,U,ht⟩
  refine ⟨w.trunc_min hn,?_⟩
  intro t hm F
  have hbound : Alignment.cost (S j) Y t ≤ A * d := hmin j w rfl t hm
  obtain ⟨μ,hμ,huμ⟩ := hper
  obtain ⟨x,hx⟩ := h.inner j
  have hv' : volume.real (S j) = v := by
    rw [measureReal_def,h.mass,ENNReal.toReal_ofReal hv.le]
  have ha := htot (h.stationarity j) hv' (h.smooth j) (h.convex j) (h.bound j)
    hu hl hx (h.rolling j) (h.outer j) (h.chord j) he hvol hE ht hμ t
  have ht' : Alignment.total (S j) E Y μ t ≤ B*(A+1)*d := by
    refine ha.trans ?_
    change B * (Alignment.cost (S j) Y t+d) ≤ B*(A+1)*d
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) hB.le
  obtain ⟨ν,hν,hs⟩ := Alignment.centered_perimeter hn hk he hμ Y t
  refine ⟨?_,ν,hν,hs.ge.trans ht'⟩
  intro μ' hμ'
  rw [huμ μ' hμ']
  exact ht'

end OriginalFamily
end Crossing.Contact
end
