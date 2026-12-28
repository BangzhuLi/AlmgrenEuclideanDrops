import Frontier.DropApproximants
import Frontier.VaryingMin

/-! Selection for the exact penalized mollification in Paper I.
The energy assertions hold on the full sequence. All geometric
assertions concern a single subsequence chosen before specifying E. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g k : Model.X n → ℝ} {v : ℝ}

structure SelectedBodies (g : Model.X n → ℝ) (v : ℝ) (f : ℕ → Model.X n → ℝ)
    (S : ℕ → Set (Model.X n)) (φ : ℕ → ℕ) (K : Set (Model.X n)) (R : ℝ) : Prop where
  smoothing : DropSmoothing g f
  approximants : ∀ j, Model.convexMin (f j) v (S j) ∧
    Model.stationary (f j) (S j) (surfacePressure (S j) (f j))
  radius : 0 < R
  outer : ∀ j, S j ⊆ closedBall 0 R
  subsequence : StrictMono φ
  minimal : Model.convexMin g v K
  enclosed : K ⊆ closedBall 0 R
  hausdorff : Tendsto (fun j => hausdorffDist (S (φ j)) K) atTop (𝓝 0)
  difference : Tendsto (fun j => volume (symmDiff (S (φ j)) K)) atTop (𝓝 0)
  movingEnergy : Tendsto (fun j => Model.energy (f j) (S j)) atTop (𝓝 (Model.energy g K))
  fixedEnergy : Tendsto (fun j => Model.energy g (S j)) atTop (𝓝 (Model.energy g K))
  perimeter : Tendsto (fun j => Model.perimeter (S (φ j))) atTop (𝓝 (Model.perimeter K))

theorem dropApprox_selection (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : DropKernel k) :
    ∃ S φ K R, SelectedBodies g v (dropApprox k g) S φ K R := by
  have hs := dropApprox_smoothing hg.1 hk
  obtain ⟨S,hm⟩ := smooth_minimizing_bodies hn hv hs
  obtain ⟨R,φ,K,hR,hsub,hφ,hK,hb,hd,hd',he,he',hp⟩ :=
    varying_min_selection hv hg (fun j => uniform_potential (hs.uniform j)) hs.majorant
      hs.values (fun j => (hm j).1)
  exact ⟨S,φ,K,R,hs,hm,hR,hsub,hφ,hK,hb,hd,hd',he,he',hp⟩

end Crossing.Contact
end
