import Frontier.PressureFamily
import Frontier.ChartSeqPressure
import Frontier.RollingChartLimit

/-! Pressure convergence is a consequence of convergence in a single
tangent chart. Neither a pressure subsequence nor a pressure bound
is an input to the family theorem. -/
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r M R : ℝ} {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}
  {L : ℝ≥0} {p : Model.X n} {q : ℕ → Model.X n}

theorem potential_value_moving_point (hg : Model.potential g)
    (hlim : TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hq : ∀ j, q j ∈ closedBall 0 R) (ht : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun j => f j (q j)) atTop (𝓝 (g p)) := by
  have h := (hg.1.locallyLipschitz.continuous.tendsto p).comp ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)] with j hj hj'
  have ha := hj _ (hq j)
  change dist (g (q j)) (g p) < ε/2 at hj'
  have hb := dist_comm (g (q j)) (f j (q j))
  linarith [dist_triangle (f j (q j)) (g (q j)) (g p)]

theorem convex_min_pressure_convergence (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (hlim : TendstoUniformlyOn f g atTop (closedBall 0 R)) :
    Tendsto (fun j => surfacePressure (S j) (f j)) atTop (𝓝 (surfacePressure K g)) := by
  have hs := fun j => (hm' j).1
  have hn' : 1 ≤ n := by omega
  have hi := convex_min_limit_spheres hn hv hg hm hs hi' hd
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  obtain ⟨u,hw⟩ := signedSupport_max hn' hm.1 0
  have hp := signedMax_outer hm.1 hw
  obtain ⟨q,ho,ht,hh⟩ := fixed_normal_charts hm.1 hs hr hi hi' hc hq hd hp
  have hv' := potential_value_moving_point hg hlim (fun j => hsub j (ho j).1) ht
  have hH := (chart_sequence_C2_tendsto hn' hv hg hm hf hm' hr hi' ho
    hM hL hi hp hh (show r/8 < r/4 by linarith)).2
  exact chart_sequence_pressure_tendsto hn' hv hg hm hf hm' hr hi' ho hi hp hv'
    (by positivity) hH

end Crossing.Contact
end
