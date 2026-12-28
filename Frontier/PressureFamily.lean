import Frontier.PressureChart
import Frontier.ConvexFamily
import Frontier.RollingFamily
import Frontier.VariationBody

/-! Derive the estimates for a sequence of actual convex minimizers
before fixing a chart, including bounds at the moving support points. -/
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r B R : ℝ} {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}

theorem pressure_variation_bound (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) (hb : ∀ x ∈ K, |g x| ≤ B) :
    ∀ x ∈ K, |surfacePressure K g - g x| ≤ ((n-1 : ℕ):ℝ)*(18/r) + 2*B := by
  obtain ⟨u,hw⟩ := signedSupport_max hn hm.1 0
  obtain ⟨p,hp⟩ := (show (frontier K).Nonempty from ⟨_,outer_on_frontier (signedMax_outer hm.1 hw)⟩)
  obtain ⟨w,hu⟩ := frontier_outer hm.1.1.isClosed hm.1.2.1 hm.1.2.2 hp
  intro x hx
  have ha := abs_sub_le (surfacePressure K g) (g p) (g x)
  have hb' := abs_sub_le (g p) 0 (g x)
  simp only [sub_zero,zero_sub,abs_neg] at hb'
  linarith [pressure_origin_bound hn hv hg hm hr hi hu,hb p hu.1,hb x hx]

theorem convex_min_family_estimates (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hf : ∀ j, Model.potential (f j))
    (hnn : ∀ j x, 0 ≤ f j x) (hm : ∀ j, Model.convexMin (f j) v (S j))
    (hsub : ∀ j, S j ⊆ closedBall 0 R)
    (hlim : TendstoUniformlyOn f g atTop (closedBall 0 (3*R+1))) :
    ∃ (r M : ℝ) (L : ℝ≥0), 0 < r ∧ (∀ j, InnerSpheres (S j) r) ∧
      (∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M) ∧
      ∀ j, LipschitzOnWith L (f j) (S j) := by
  obtain ⟨p,hp⟩ := (hm 0).1.2.2.mono interior_subset
  have hR := dist_nonneg.trans (mem_closedBall.mp (hsub 0 hp))
  obtain ⟨B,hB,_,hb⟩ := convex_family_bound (fun j => (hf j).1) hg.1 hlim
  obtain ⟨r,hr,hu⟩ := uniform_rolling_radius hn hv hR hB
  have hi (j) := hu 0 (f j) (S j) (hf j).1 (hnn j) (hm j) (hsub j)
    (fun x hx => (le_abs_self _).trans (hb j x
      (closedBall_subset_closedBall (by linarith) hx)))
  refine ⟨r,((n-1 : ℕ):ℝ)*(18/r)+2*B,(2*B/(1/2)).toNNReal,hr,hi,?_,?_⟩
  · exact fun j => pressure_variation_bound (by omega) hv (hf j) (hm j) hr (hi j)
      (fun x hx => hb j x (closedBall_subset_closedBall (by linarith) (hsub j hx)))
  · exact fun j => (convex_family_lipschitz hR (hf j).1 (hb j)).mono (hsub j)

end Crossing.Contact
end
