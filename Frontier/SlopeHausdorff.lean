module

public import Frontier.SlopeCluster
public import Frontier.ConvexRolling

@[expose] public section

/-! Paper I §8.3 and §10.1. Local uniform convergence of the regularized
slope maps follows from Hausdorff convergence and unique outer normals
on the limit. No convergence of curvature or uniform upper bound for
the derivatives of the approximating supports is required here. -/
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {S : ℕ → Set (Model.X n)}
  {u : ℕ → Model.X n → Model.X n} {δ : ℕ → ℝ} {d : ℝ}
  {N : Model.X n → Model.X n} {g : Model.X n → ℝ} {v : ℝ}

/-- Every regularization sequence with a limit has a corresponding
continuous locally uniform slope limit. The limit itself is identified
as a regularized slope from the unique supporting field on the interior. -/
theorem slope_locally_uniform_of_hausdorff (hn : 1 ≤ n) (hk : Model.body K)
    (hN : ∀ y w, Outer K y w → N y = w)
    (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, ∀ w ∈ interior (S j), ∀ y ∈ S j,
      envelope (S j) w + ⟪u j w,y-w⟫ ≤ envelope (S j) y)
    (hδ : Tendsto δ atTop (𝓝 d)) :
    ∃ U : Model.X n → Model.X n,
      (∀ x ∈ interior K, ∀ y ∈ K, envelope K x + ⟪U x,y-x⟫ ≤ envelope K y) ∧
      ContinuousOn (slope (envelope K) U d) (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => slope (envelope (S j)) (u j) (δ j))
        (slope (envelope K) U d) atTop (interior K) := by
  have hr : 0 < Module.finrank ℝ (Model.X n) := by
    simpa only [Model.X,finrank_euclideanSpace_fin] using (show 0 < n by omega)
  let _ : Nontrivial (Model.X n) := Module.nontrivial_of_finrank_pos (R := ℝ) hr
  have h0 (x : Model.X n) : ∃ w, x ∈ interior K →
      ∀ y ∈ K, envelope K x + ⟪w,y-x⟫ ≤ envelope K y := by
    by_cases hx : x ∈ interior K
    · obtain ⟨w,hw⟩ := envelope_support hk.1 hk.2.1 hx
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose U hU using h0
  have huniq (x : Model.X n) (hx : x ∈ interior K) (w : Model.X n)
      (hw : ∀ y ∈ K, envelope K x + ⟪w,y-x⟫ ≤ envelope K y) : w = U x :=
    (envelope_support_unique hk.1 hk.2.1 hx N hN).unique hw (hU x hx)
  have hpos (x : Model.X n) (hx : x ∈ interior K) : 0 < height (envelope K) d x := by
    have ht := envelope_strict hk.1 hk.2.1 hx
    unfold obstacle at ht
    exact Real.sqrt_pos.mpr (by linarith only [ht,sq_nonneg d])
  let p := slope (envelope K) U d
  have hp (x : Model.X n) (hx : x ∈ interior K) : ContinuousAt p x := by
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro z hz
    have hd' : Tendsto (fun _ : ℕ => hausdorffDist K K) atTop (𝓝 0) := by
      simp only [hausdorffDist_self_zero]
      exact tendsto_const_nhds
    exact moving_slope_tendsto (u := fun _ => U) (δ := fun _ => d) hk
      (fun _ => hk) hd' hx hz (fun _ => hU) (huniq x hx) tendsto_const_nhds (hpos x hx)
  refine ⟨U,hU,fun x hx => (hp x hx).continuousWithinAt,?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_interior).mpr
  intro C hC hc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hh
  obtain ⟨k,hk',hk''⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hh)
  push Not at hk''
  choose z hz he using hk''
  obtain ⟨x,hx,s,hs',hz'⟩ := hc.tendsto_subseq hz
  have hi := hC hx
  have hl := hk'.comp hs'.tendsto_atTop
  have hm := moving_slope_tendsto (u := fun i => u (k (s i))) hk
    (fun i => hs (k (s i))) (hd.comp hl) hi hz'
    (fun i => hu (k (s i))) (huniq _ hi) (hδ.comp hl) (hpos x hi)
  have hlim : Tendsto (fun i => dist (p (z (s i)))
      (slope (envelope (S (k (s i)))) (u (k (s i))) (δ (k (s i))) (z (s i))))
      atTop (𝓝 (dist (p x) (p x))) := ((hp x hi).tendsto.comp hz').dist hm
  rw [dist_self] at hlim
  exact hε.not_ge (ge_of_tendsto' hlim fun i => he (s i))

/-- For an actual convex minimizer the normal uniqueness follows from
the previously proved interior rolling ball theorem. -/
theorem convex_min_slope_locally_uniform (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hδ : Tendsto δ atTop (𝓝 d)) :
    ∃ p : Model.X n → Model.X n, ContinuousOn p (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => slope (envelope (S j)) (u j) (δ j))
        p atTop (interior K) := by
  obtain ⟨_,_,_,N,_,hN,_⟩ := convex_min_normals hn hv hg hm
  obtain ⟨U,_,hc,hl⟩ := slope_locally_uniform_of_hausdorff (N := N) (u := u) hn hm.1
    (fun y w h => (hN y w h).symm) hs hd
    (fun j x hx => hu j x (interior_subset hx)) hδ
  exact ⟨_,hc,hl⟩

/-- Only the scalar regularization needs a subsequence when it is
known merely to lie between zero and one. -/
theorem convex_min_slope_subsequence (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hδ : ∀ j, δ j ∈ Icc (0:ℝ) 1) :
    ∃ (φ : ℕ → ℕ) (p : Model.X n → Model.X n), StrictMono φ ∧
      ContinuousOn p (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => slope (envelope (S (φ j))) (u (φ j)) (δ (φ j)))
        p atTop (interior K) := by
  obtain ⟨d,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hδ
  obtain ⟨p,hp,hp'⟩ := convex_min_slope_locally_uniform hn hv hg hm (fun j => hs (φ j))
    (hd.comp hφ.tendsto_atTop) (fun j => hu (φ j)) hlim
  exact ⟨φ,p,hφ,hp,hp'⟩

end Crossing.Contact
end