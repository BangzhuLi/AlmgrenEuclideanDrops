import Frontier.UniformShape
import Frontier.ShapeAmbient

/-! A common quantitative supporting paraboloid for every member of
a converging family of minimizers. The finite cover comes from the
limit. For finitely many initial indices we shrink the coefficient. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
    {r v a ρ R M : ℝ} {L : ℝ≥0}
    {S : ℕ → Set (Model.X n)} {f : ℕ → Model.X n → ℝ}

theorem quadratic_support_of_local (hk : Model.body K) (hR : 0 < R)
    (hb : K ⊆ closedBall 0 R) (hρ : 0 < ρ)
    (hlocal : ∀ p w, Outer K p w → ∀ y ∈ K, ‖y-p‖ < ρ →
      a*‖y-p‖^2 ≤ inner ℝ w (p-y)) :
    QuadraticSupport K (a*(ρ/(ρ+2*R))) := by
  let t := ρ/(ρ+2*R)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    exact (div_lt_one (by positivity)).mpr (by linarith)
  intro p w hp y hy
  have hb' (x) (hx : x ∈ K) : ‖x‖ ≤ R := by
    simpa only [dist_zero_right] using mem_closedBall.mp (hb hx)
  have hd : t*‖y-p‖ < ρ := by
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < ρ+2*R)]
    apply mul_lt_mul_of_pos_left _ hρ
    linarith only [hρ,norm_sub_le y p,hb' y hy,hb' p hp.1]
  have hmem : p + t • (y-p) ∈ K := by
    rw [show p + t • (y-p) = (1-t) • p + t • y by rw [sub_smul,one_smul,smul_sub]; abel]
    exact hk.2.1 hp.1 hy (sub_nonneg.mpr ht'.le) ht.le (by ring)
  have h₁ : p + t • (y-p) - p = t • (y-p) := by abel
  have h₂ : p - (p + t • (y-p)) = t • (p-y) := by rw [smul_sub,smul_sub]; abel
  have h := hlocal p w hp _ hmem (by
    rw [h₁,norm_smul,Real.norm_of_nonneg ht.le]; exact hd)
  rw [h₁,norm_smul,Real.norm_of_nonneg ht.le,h₂,real_inner_smul_right] at h
  change (a*t)*‖y-p‖^2 ≤ _
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

private theorem support_complete_prefix
    (he : ∀ᶠ j in atTop, QuadraticSupport (S j) a) (ha : 0 < a)
    (hp : ∀ j, ∃ c, 0 < c ∧ QuadraticSupport (S j) c) :
    ∃ c, 0 < c ∧ ∀ j, QuadraticSupport (S j) c := by
  have mono {j : ℕ} {b d : ℝ} (h : b ≤ d) (h' : QuadraticSupport (S j) d) :
      QuadraticSupport (S j) b :=
    fun p w hw y hy => (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (h' p w hw y hy)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have aux (m : ℕ) : ∃ c, 0 < c ∧ c ≤ a ∧ ∀ j < m, QuadraticSupport (S j) c := by
    induction m with
    | zero => exact ⟨a,ha,le_rfl,fun j hj => by omega⟩
    | succ m ih =>
        obtain ⟨c,hc,hca,hc'⟩ := ih
        obtain ⟨b,hb,hb'⟩ := hp m
        refine ⟨min c b,lt_min hc hb,(min_le_left _ _).trans hca,fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
        · exact mono (min_le_left _ _) (hc' j h)
        · exact mono (min_le_right _ _) hb'
  obtain ⟨c,hc,hca,hc'⟩ := aux N
  exact ⟨c,hc,fun j => (lt_or_ge j N).elim (hc' j) fun h => mono hca (hN j h)⟩

theorem convex_min_family_support (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hf : ∀ j, Model.potential (f j)) (hm' : ∀ j, Model.convexMin (f j) v (S j))
    (hr : 0 < r) (hi' : ∀ j, InnerSpheres (S j) r)
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hM : ∀ j, ∀ x ∈ S j, |surfacePressure (S j) (f j) - f j x| ≤ M)
    (hL : ∀ j, LipschitzOnWith L (f j) (S j))
    (hR : 0 < R) (hsub : ∀ j, S j ⊆ closedBall 0 R) :
    ∃ c, 0 < c ∧ ∀ j, QuadraticSupport (S j) c := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨c,hc,hquad⟩ := convex_min_quadratic_support hn hv hg hm
  have hs := fun j => (hm' j).1
  have hi := convex_min_limit_spheres hn hv hg hm hs hi' hd
  obtain ⟨I,u,q,h,_,hJ⟩ := convex_min_common_plane_cover hn hv hg hm hs hr hi' hd
    (show 0 < r/40 by positivity) (by linarith)
  let P := fun (i : frontier K) (j : ℕ) =>
    let V := tangentHeight (S j) (q i j) (u i)
    let D := ball (0 : tangentSpace (u i)) (r/8)
    ∀ x ∈ D, ∀ y ∈ D, V x + inner ℝ (gradient V x) (y-x) + (c/2)*‖y-x‖^2 ≤ V y
  have hq : ∀ᶠ j in atTop, ∀ i : I, P i.val j :=
    eventually_all.mpr fun i =>
      common_direction_graph_support hn' hv hg hm hf hm' hr hi' (h i.val).2.2.1 hM hL
        hi (h i.val).1 hc hquad (h i.val).2.2.2.2.1
  let a := (36/(c/2)+8*r)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hev : ∀ᶠ j in atTop, QuadraticSupport (S j) (a*((r/16)/(r/16+2*R))) := by
    filter_upwards [hJ,hq] with j hj hj'
    apply quadratic_support_of_local (a := a) (ρ := r/16) (hs j) hR (hsub j) (by positivity)
    intro p w hp y hy hd'
    obtain ⟨i,hi₀,hdp⟩ := hj.1 p (outer_on_frontier hp)
    have hqj : dist p (q i j) < r/16 := by
      apply (dist_triangle _ (i : Model.X n) _).trans_lt
      rw [dist_comm (i : Model.X n)]
      linarith only [hr,hdp,(hj.2 i).1]
    exact graph_support_ambient hn' (hs j) hr (hi' j) ((h i).2.2.1 j)
      (half_pos hc) (hj' ⟨i,hi₀⟩) hp hy hqj hd'
  exact support_complete_prefix hev (by positivity)
    (fun j => convex_min_quadratic_support hn hv (hf j) (hm' j))

end Crossing.Contact
end
