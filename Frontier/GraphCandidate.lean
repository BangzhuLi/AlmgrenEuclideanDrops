module

public import Frontier.GraphShape
public import Frontier.GraphSmooth

@[expose] public section

/-! A smooth finite convex coercive potential suffices for full
stationarity on the actual convex-class minimizer. -/
open Set Metric LiMath.Analysis
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}

theorem convex_min_stationary (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) (hg' : ContDiff ℝ ∞ g) :
    Model.stationary g K (surfacePressure K g) := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨c,hc,hq⟩ := convex_min_quadratic_support hn hv hg hm
  obtain ⟨r,hr,hi,hall⟩ := convex_min_charts hn' hv hg hm
  refine ⟨hm.1,⟨hm.1.1.measurableSet,body_perimeter_lt_top hm.1⟩,?_⟩
  intro x hx
  obtain ⟨u,hp,_⟩ := hall x hx
  obtain ⟨hN,_,he⟩ := convex_min_shape_pressure hn' hv hg hm hr hi hp
  refine ⟨ball x (r/4),ambientGraphLevel K x hp.2.1,isOpen_ball,
    mem_ball_self (by positivity),ambientGraphLevel_regular hp.2.1
    (convex_min_graph_smooth_of_radius hn' hv hg hm hr hi hp hg').1,
    (ambientGraphLevel_center hm.1 hr hi hp).1,
    fun _ hy => ⟨ambientGraphLevel_region hm.1 hr hi hp hy,
      ambientGraphLevel_nonzero hm.1 hr hi hp hy⟩,?_,he⟩
  intro w hw ht
  rw [hN] at ht
  exact (mul_pos (by positivity : 0 < 2*c) (pow_pos (norm_pos_iff.mpr hw) _)).trans_le
    (convex_min_shape_lower hn' hv hg hm hr hi hp hc hq w ht)

theorem all_dim_candidate (n : ℕ) : Model.candidate n := by
  intro hn g m v hu hv
  have hg := uniform_potential hu
  obtain ⟨K,hK,_⟩ := exists_convex_min (by omega : 1 ≤ n) hv hg
  exact ⟨⟨K,hK⟩,fun _ hm => ⟨_,convex_min_stationary hn hv hg hm hu.2.1⟩⟩

end Crossing.Contact
end
