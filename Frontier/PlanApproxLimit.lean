import Frontier.PlanTail

/-! Convergence via a two-parameter family of bounded tests. First fix
a target cutoff, then freeze one approximating gradient. -/
open Filter Metric
open scoped Topology
namespace Crossing.Contact

theorem plan_approx_limit {l : Filter ℕ} {u e d A : ℕ → ℝ} {v : ℝ}
    {w : ℕ → ℕ → ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (hl : l ≤ atTop)
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hw : ∀ m k, Tendsto (w m k) l (𝓝 (z m k)))
    (hu : ∀ m k j, |u j-w m k j| ≤ A m*(e j+e k)+d m)
    (hv : ∀ m k, |v-z m k| ≤ A m*e k+d m) :
    Tendsto u l (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := (hd.eventually (gt_mem_nhds
    (show (0 : ℝ) < ε/7 by positivity))).exists
  have ha : Tendsto (fun j => A m*e j) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (A m)
  have ht := ha.eventually (gt_mem_nhds (show (0 : ℝ) < ε/7 by positivity))
  obtain ⟨k,hk⟩ := ht.exists
  filter_upwards [ht.filter_mono hl,Metric.tendsto_nhds.mp (hw m k) (ε/7)
    (by positivity)] with j hj hj'
  rw [Real.dist_eq] at hj' ⊢
  have h₁ := hu m k j
  rw [mul_add] at h₁
  change d m < ε/7 at hm
  change A m*e j < ε/7 at hj
  change A m*e k < ε/7 at hk
  linarith only [abs_sub_le (u j) (w m k j) v, abs_sub_le (w m k j) (z m k) v,
    abs_sub_comm v (z m k), h₁, hv m k, hm,hj,hk,hj',hε]

end Crossing.Contact
