module

public import Frontier.CompactGraph
public import LiMath.Analysis.RayDerivatives

@[expose] public section

/-! A uniform tangent graph from the original local equations alone. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}
   {V : Model.X n → Model.X n} {x : Model.X n}

/-- The patch is centred at x. A single smaller radius covers all moving
base points y in this patch and all unit-ball tangent directions at y. -/
theorem geometric_graph_patch (h : StationaryGeometry g K a)
    (ho : ∀ y v, Outer K y v → V y = v) (hx : x ∈ skin K) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ∀ᶠ y in 𝓝[skin K] x, TangentGraph K V y ρ B := by
  obtain ⟨G,hG,hout,hrec,hbase⟩ := geometric_graph h ho hx
  obtain ⟨r,B,hr,hd⟩ := LiMath.Analysis.uniform_ray_derivatives hG
  obtain ⟨s,hs,ho'⟩ := Metric.eventually_nhds_iff.mp hout
  obtain ⟨b,hb,hrec'⟩ := Metric.eventually_nhds_iff.mp hrec
  let ρ := min r (min (s/2) (b/2))
  have hp : 0 < ρ := lt_min hr (lt_min (by positivity) (by positivity))
  have hpr : ρ ≤ r := min_le_left _ _
  have hps : ρ ≤ s/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hpb : ρ ≤ b/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,B,hp,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hbase,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hp)] with y hy hby hxy
  have hyx : dist y x < ρ := hxy
  obtain ⟨he,hvel⟩ := hby hy
  refine ⟨fun u => G (y,u),he,?_,?_⟩
  · intro z _ hz hzy
    have hzx : dist z x < b := by
      rw [← dist_eq_norm] at hzy
      linarith only [dist_triangle z y x,hzy,hyx,hpb]
    apply hrec' (y := (y,z)) _ hy ⟨V z,hz⟩
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by change dist y x < b; linarith only [hyx,hpb,hb],hzx⟩
  · intro e hte hbe
    obtain ⟨W,A,J,L,hh⟩ := hd y (by rw [← dist_eq_norm]; exact hyx.trans_le hpr) e hbe
    have hw := (hh 0 (by rw [abs_zero]; positivity)).1.unique (hvel e hte)
    refine ⟨W,A,J,L,hw,fun t ht => ⟨?_,hh t (ht.trans_le (by linarith only [hpr]))⟩⟩
    apply ho' (y := (y,t • e))
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨by change dist y x < s; linarith only [hyx,hps,hs],?_⟩
    change dist (t • e) 0 < s
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg t) hbe).trans_lt
      (ht.trans_le (by linarith only [hps]))

theorem geometric_tangent_graphs (h : StationaryGeometry g K a)
    (ho : ∀ y v, Outer K y v → V y = v) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ∀ y v, Outer K y v → TangentGraph K V y ρ B := by
  have hk : IsCompact (skin K) := by
    rw [skin_eq_frontier h.1.1.isClosed h.1.2.1 h.1.2.2]
    exact h.1.1.of_isClosed_subset isClosed_frontier h.1.1.isClosed.frontier_subset
  obtain ⟨ρ,B,hρ,ha⟩ := compact_tangent_graphs hk (fun _ hx => geometric_graph_patch h ho hx)
  exact ⟨ρ,B,hρ,fun y v hy => ha y ⟨v,hy⟩⟩

end Crossing.Contact
end
