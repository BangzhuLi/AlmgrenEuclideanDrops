module

public import Frontier.EnvelopeCluster

@[expose] public section

/-! Interior stability at moving points. Only uniqueness of the support
at the limiting point is needed to identify every cluster. -/
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {x v : Model.X n} {S : ℕ → Set (Model.X n)}
  {u : ℕ → Model.X n → Model.X n} {z : ℕ → Model.X n}
  {δ : ℕ → ℝ} {d : ℝ}

/-- For convergence at interior points no supporting field on the
boundary is needed. The regularization may vanish in the limit. -/
theorem moving_slope_tendsto (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hx : x ∈ interior K) (hz : Tendsto z atTop (𝓝 x))
    (hu : ∀ j, ∀ w ∈ interior (S j), ∀ y ∈ S j,
      envelope (S j) w + ⟪u j w,y-w⟫ ≤ envelope (S j) y)
    (hv : ∀ w, (∀ y ∈ K, envelope K x + ⟪w,y-x⟫ ≤ envelope K y) → w = v)
    (hδ : Tendsto δ atTop (𝓝 d)) (hpos : 0 < height (envelope K) d x) :
    Tendsto (fun j => slope (envelope (S j)) (u j) (δ j) (z j)) atTop
      (𝓝 ((height (envelope K) d x)⁻¹ • (x+v))) := by
  obtain ⟨R,_,hR⟩ := LiMath.Analysis.bounded_of_hausdorff hk.1
    (hk.2.2.mono interior_subset) (fun j => (hs j).1)
    (fun j => (hs j).2.2.mono interior_subset) hd
  obtain ⟨r,hr,hb⟩ := hausdorff_moving_inball hk hs hd hx hz
  have ha : ∀ᶠ j in atTop, ∀ y ∈ S j,
      envelope (S j) (z j) + ⟪u j (z j), y-z j⟫ ≤ envelope (S j) y := by
    filter_upwards [hb] with j hj
    exact hu j _ (mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (closedBall_mem_nhds _ hr) hj))
  have hub : ∀ᶠ j in atTop, u j (z j) ∈ closedBall 0 (R^2 / (2*r)) := by
    filter_upwards [hb,ha] with j hj hj'
    exact mem_closedBall_zero_iff.mpr (envelope_support_inball_bound (hs j) (hR j) hr hj hj')
  have ht : Tendsto (fun j => u j (z j)) atTop (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    by_contra hh
    have hf := (not_eventually.mp hh).and_eventually hub
    obtain ⟨w,hw,φ,hφ,hlim⟩ := ((isCompact_closedBall (0 : Model.X n)
      (R^2/(2*r))).inter_right (isClosed_le (continuous_const (y := ε))
        (continuous_id.dist (continuous_const (y := v))))).tendsto_subseq'
      (x := fun j => u j (z j)) (hf.mono (fun _ h => ⟨h.2,not_lt.mp h.1⟩))
    have hφ' := hφ.tendsto_atTop
    have he := envelope_cluster_support (u := fun j => u (φ j)) hk
      (fun j => hs (φ j)) (hd.comp hφ') hx (hz.comp hφ') (hφ'.eventually ha) hlim
    have hne : ε ≤ dist w v := hw.2
    rw [hv w he.2,dist_self] at hne
    exact hε.not_ge hne
  have hval := (envelope_cluster_support hk hs hd hx hz ha ht).1
  have hh : Tendsto (fun j => height (envelope (S j)) (δ j) (z j)) atTop
      (𝓝 (height (envelope K) d x)) :=
    (((hval.const_mul (-2)).sub (hz.norm.pow 2)).add (hδ.pow 2)).sqrt
  exact (hh.inv₀ hpos.ne').smul (hz.add ht)

end Crossing.Contact
end