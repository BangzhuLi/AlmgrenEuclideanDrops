import Frontier.FamilySupport
import Frontier.StationaryPair
import Frontier.OuterTransfer
import Frontier.SlopeCollar

/-! A projection of the actual selected family to the geometric hypotheses
of the zero-scale comparison. The subsequence and the pressure are unchanged.
The signed error is precisely the Hausdorff distance. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K T : Set (Model.X n)} {g : Model.X n → ℝ}
    {r ρ v R : ℝ} {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}
    {χ : ℕ → ℕ}

theorem InnerSpheres.shrink (hi : InnerSpheres K ρ) (hr : r ≤ ρ) : InnerSpheres K r := by
  intro p w hp x hx
  apply hi p w hp
  rw [mem_closedBall] at hx ⊢
  apply (dist_triangle _ (p-r • w) _).trans
  rw [dist_eq_norm (p-r • w) (p-ρ • w),show p-r • w-(p-ρ • w) = (ρ-r) • w by
    rw [sub_smul]; abel,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr),hp.2.1,mul_one]
  linarith only [hx]

private theorem family_sandwich (hn : 1 ≤ n) (hk : Model.body K) (hs : Model.body T) :
    {z | signedSupport K z ≤ -hausdorffDist T K} ⊆ T ∧
    T ⊆ {z | signedSupport K z ≤ hausdorffDist T K} := by
  have outer {U V : Set (Model.X n)} (hu : Model.body U) (hv : Model.body V) :
      V ⊆ {z | signedSupport U z ≤ hausdorffDist V U} := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := body_hausdorff_near hu hv hx
    have h := (signedSupport_lipschitz hn hu).norm_sub_le x y
    rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at h
    change signedSupport U x ≤ hausdorffDist V U
    linarith only [(abs_le.mp h).2,hd,(signedSupport_nonpos_iff hn hu).mpr hy]
  refine ⟨?_,outer hk hs⟩
  intro z hz
  have h := signedSupport_of_outer_inclusion hn hs hk (outer hs hk) z
  rw [hausdorffDist_comm] at h
  change signedSupport K z ≤ -hausdorffDist T K at hz
  exact (signedSupport_nonpos_iff hn hs).mp (by linarith only [h,hz])

theorem SelectedBodies.original_geometry (h : SelectedBodies g v f S χ K R)
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    let A := S ∘ χ
    let F := f ∘ χ
    let b := fun j => surfacePressure (A j) (F j)
    let e := fun j => hausdorffDist (A j) K
    ∃ c M r : ℝ, 0 < c ∧ 0 < r ∧ r ≤ 1 ∧ 0 < R ∧
      Model.body K ∧
      (∃ N : Model.X n → Model.X n, ∀ y w, Outer K y w → N y = w) ∧
      volume K = ENNReal.ofReal v ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ j, StationaryGeometry (F j) (A j) (b j)) ∧
      (∀ j, ContDiff ℝ 2 (F j)) ∧
      (∀ j, ConvexOn ℝ (A j) (F j)) ∧
      (∀ j x, x ∈ A j → b j - F j x ≤ M) ∧
      (∀ j, QuadraticSupport (A j) c) ∧
      (∀ j, {z | signedSupport K z ≤ -e j} ⊆ A j) ∧
      (∀ j, A j ⊆ {z | signedSupport K z ≤ e j}) ∧
      (∀ j, volume (A j) = ENNReal.ofReal v) ∧
      (∀ j, ∃ x, closedBall x r ⊆ A j) ∧
      (∀ j, InnerSpheres (A j) r) ∧
      ∀ j, A j ⊆ closedBall 0 R := by
  intro A F b e
  have hn' : 1 ≤ n := by omega
  have hf (j) : Model.potential (F j) := uniform_potential (h.smoothing.uniform (χ j))
  have hm (j) : Model.convexMin (F j) v (A j) := (h.approximants (χ j)).1
  have hb (j) : A j ⊆ closedBall 0 R := h.outer (χ j)
  have hlim : TendstoUniformlyOn F g atTop (closedBall 0 (3*R+1)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact h.subsequence.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (h.smoothing.values _) ε hε)
  obtain ⟨ρ,M,L,hρ,hi,hM,hL⟩ := convex_min_signed_estimates hn hv hg hf
    (fun j => h.smoothing.majorant (χ j)) hm hb hlim
  obtain ⟨c,hc,hq⟩ := convex_min_family_support hn hv hg h.minimal hf hm hρ hi
    h.hausdorff hM hL h.radius hb
  have hi₀ := convex_min_limit_spheres hn hv hg h.minimal (fun j => (hm j).1) hi h.hausdorff
  let r := min ρ 1
  have hr : 0 < r := lt_min hρ one_pos
  have hr' (j) : InnerSpheres (A j) r := (hi j).shrink (min_le_left _ _)
  refine ⟨c,M,r,hc,hr,min_le_right _ _,h.radius,h.minimal.1,?_,h.minimal.2.1,h.hausdorff,
    fun j => stationary_geometry (h.approximants (χ j)).2,
    fun j => (h.smoothing.uniform (χ j)).2.1.of_le (by norm_num),
    fun j => (hf j).1.subset (subset_univ _) (hm j).1.2.1,
    fun j x hx => (le_abs_self _).trans (hM j x hx),hq,
    fun j => (family_sandwich hn' h.minimal.1 (hm j).1).1,
    fun j => (family_sandwich hn' h.minimal.1 (hm j).1).2,
    fun j => (hm j).2.1,?_,hr',hb⟩
  · exact ⟨gradient (signedSupport K),fun _ _ hy =>
      signedSupport_gradient_outer hn' h.minimal.1 hρ hi₀ hy⟩
  · intro j
    obtain ⟨u,hu⟩ := signedSupport_max hn' (hm j).1 0
    exact ⟨_,hr' j _ u (signedMax_outer (hm j).1 hu)⟩

end Crossing.Contact
end
