import Frontier.OriginalTransport
import Frontier.InteriorUpper
import Frontier.WeakInverse

/-! Uniform interior constants for the actual unregularized graph.
The support field need not have a uniform Lipschitz constant. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

theorem original_height_bound (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    {x : Model.X n} (hx : x ∈ K) :
    height (envelope K) 0 x ≤ Real.sqrt (1 + r^2) := by
  have hf : -(r^2) / 2 ≤ envelope K x := by
    refine envelope_greatest hk.1 (convexOn_const (-(r^2) / 2) hk.2.1) ?_ hx
    intro z hz
    have hzR := hr hz
    rw [mem_closedBall, dist_zero_right] at hzR
    nlinarith [norm_nonneg z]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x‖])

theorem original_radius_of_slope (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r) (hu : Supports (envelope K) u K)
    (hl : LipschitzOnWith L u K) {x : Model.X n} (hx : x ∈ interior K)
    (hp : ‖slope (envelope K) u 0 x‖ ≤ b) :
    0 < radius (envelope K) u x ∧ radius (envelope K) u x ≤ slopeFactor r b := by
  obtain ⟨hR,hr',_⟩ := interior_radius_normal hn hk hu hl hx
  refine ⟨hR,?_⟩
  rw [← hr']
  exact mul_le_mul (original_height_bound hk hr (interior_subset hx))
    (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (slope (envelope K) u 0 x)]))
    (W_pos _).le (Real.sqrt_nonneg _)

theorem original_roof_support (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r) (hu : Supports (envelope K) u K)
    (hl : LipschitzOnWith L u K) :
    let s := height (envelope K) 0
    let p := slope (envelope K) u 0
    let c := (Real.sqrt (1 + r^2))⁻¹
    Supports (fun z => -s z - c / 2 * ‖z‖^2) (fun z => p z - c • z) (interior K) := by
  intro s p c
  obtain ⟨hs,hsq,hp,_,_⟩ := interior_height_data hn hk hu hl
  have hu' : Supports (envelope K) u (interior K) :=
    fun x hx y hy => hu x (interior_subset hx) y (interior_subset hy)
  refine roof_support hu' hsq hs ?_ hp
  intro z hz
  unfold c
  rw [inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt (1 + r^2)),mul_one]
  exact original_height_bound hk hr (interior_subset hz)

theorem original_slope_strong (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r) (hu : Supports (envelope K) u K)
    (hl : LipschitzOnWith L u K) {x y : Model.X n} (hx : x ∈ interior K)
    (hy : y ∈ interior K) :
    let p := slope (envelope K) u 0
    (Real.sqrt (1 + r^2))⁻¹ * ‖x-y‖^2 ≤ ⟪p x - p y, x-y⟫ := by
  have h := slope_monotone (original_roof_support hn hk hr hu hl) hx hy
  rw [sub_sub_sub_comm, ← smul_sub, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  exact sub_nonneg.mp h

theorem OriginalTransport.inverse_lip_height (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r) (hu : Supports (envelope K) u K)
    (hl : LipschitzOnWith L u K)
    (ht : OriginalTransport K E (slope (envelope K) u 0) T φ H U) :
    LipschitzWith (heightScale r) T := by
  let p := slope (envelope K) u 0
  have ha : AntilipschitzWith (heightScale r) (fun x : interior K => p x) := by
    simpa only [inv_inv,sub_add_cancel,heightScale] using
      slope_antilipschitz (original_roof_support hn hk hr hu hl)
        (by positivity : 0 < (Real.sqrt (1+r^2))⁻¹)
  intro z w
  have h := ha ⟨T z,ht.inverse_range z⟩ ⟨T w,ht.inverse_range w⟩
  change edist (T z) (T w) ≤ _ * edist (p (T z)) (p (T w)) at h
  rw [show p (T z) = z from ht.inverse_right z,
    show p (T w) = w from ht.inverse_right w] at h
  exact h

end Crossing.Contact
end
