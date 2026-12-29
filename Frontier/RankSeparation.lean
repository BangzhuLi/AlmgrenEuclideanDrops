module

public import Frontier.RankFace

@[expose] public section

/-! Once segments have been excluded, compactness supplies a uniform
height gap for all chords whose projected length stays away from zero. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}


theorem RankMean.separation (h : RankMean K R M)
    (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (hR : 0 < R) (hR' : R ≤ r/16) {s : ℝ} (hs : 0 < s) :
    ∃ d : ℝ, 0 < d ∧ ∀ p u, Outer K p u → ∀ y ∈ K, s ≤ ‖y-p‖ → d ≤ inner ℝ u (p-y) := by
  let D : Set (Model.X n × Model.X n × Model.X n) :=
    ((K ×ˢ K ×ˢ sphere (0 : Model.X n) 1) ∩
      {a | bodySupport K a.2.2 = inner ℝ a.2.2 a.1}) ∩ {a | s ≤ ‖a.2.1-a.1‖}
  let F := fun a : Model.X n × Model.X n × Model.X n => inner ℝ a.2.2 (a.1-a.2.1)
  have hc : Continuous (bodySupport K) :=
    continuousOn_univ.mp ((bodySupport_convex hk).continuousOn isOpen_univ)
  have hD : IsCompact D :=
    ((hk.1.prod (hk.1.prod (isCompact_sphere _ _))).inter_right
      (isClosed_eq (hc.comp continuous_snd.snd) (continuous_snd.snd.inner continuous_fst))).inter_right
      (isClosed_le continuous_const (continuous_snd.fst.sub continuous_fst).norm)
  have hm (p u : Model.X n) (ho : Outer K p u) (y) (hy : y ∈ K) (he : s ≤ ‖y-p‖) :
      (p,y,u) ∈ D :=
    ⟨⟨⟨ho.1,hy,by simpa only [mem_sphere,dist_zero_right] using ho.2.1⟩,bodySupport_outer hk ho⟩,he⟩
  by_cases hd : D.Nonempty
  · obtain ⟨⟨x,y,w⟩,⟨⟨⟨hx,hy,hw⟩,he⟩,hle⟩,hmin⟩ := hD.exists_isMinOn hd
      (f := F) (by unfold F; fun_prop)
    have ho : Outer K x w := by
      refine ⟨hx,by simpa only [mem_sphere,dist_zero_right] using hw,?_⟩
      intro z hz
      rw [inner_sub_right]
      exact sub_nonpos.mpr ((le_bodySupport hk hz w).trans_eq he)
    have hne := sub_ne_zero.mp (norm_pos_iff.mp (hs.trans_le (show s ≤ ‖y-x‖ from hle)))
    exact ⟨F (x,y,w),h.strict_support hk hr hi hR hR' ho hy hne,
      fun p u hp y hy he => hmin (hm p u hp y hy he)⟩
  exact ⟨1,one_pos,fun p u hp y hy he => (hd ⟨_,hm p u hp y hy he⟩).elim⟩

theorem rank_surface_distance (K : Set (Model.X n)) (p : Model.X n) (a b : tangentSpace u) :
    ‖b‖ ≤ ‖chartSurface K p u (a+b) - chartSurface K p u a‖ := by
  let t := tangentHeight K p u a - tangentHeight K p u (a+b)
  have he : chartSurface K p u (a+b) - chartSurface K p u a =
      (b : Model.X n) + t • u := by
    unfold chartSurface t tangentHeight
    rw [Submodule.coe_add,sub_smul]
    abel
  rw [he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,show inner ℝ u (b : Model.X n) = 0 from b.2,
    mul_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rankDiff_gap (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hi : InnerSpheres K r) (ho : Outer K p u)
    {d s : ℝ} (hgap : ∀ p u, Outer K p u → ∀ y ∈ K, s ≤ ‖y-p‖ → d ≤ inner ℝ u (p-y))
    (hs : s ≤ ‖b‖) (ha : a ∈ ball (0 : tangentSpace u) (r/4))
    (hp : a+b ∈ ball (0 : tangentSpace u) (r/4)) (hm : a-b ∈ ball (0 : tangentSpace u) (r/4)) :
    2*d ≤ rankDiff (tangentHeight K p u) b a := by
  let X := chartSurface K p u
  have hX := (chartSurface_local hn hk hi ho hr).1
  obtain ⟨w,hw⟩ := frontier_outer hk.1.isClosed hk.2.1 hk.2.2 (hX _ ha)
  have h₁ : d ≤ inner ℝ w (X a - X (a+b)) := hgap _ _ hw _
    (hk.1.isClosed.frontier_subset (hX _ hp)) (hs.trans (rank_surface_distance K p a b))
  have h₂ : d ≤ inner ℝ w (X a - X (a-b)) := hgap _ _ hw _
    (hk.1.isClosed.frontier_subset (hX _ hm)) (hs.trans (by
      simpa only [norm_neg,← sub_eq_add_neg] using rank_surface_distance K p a (-b)))
  let t := rankDiff (tangentHeight K p u) b a
  have ht : 0 ≤ t := rankDiff_nonneg (tangentHeight_regular hk hr hi ho).1 hp hm
  have he : (X a - X (a+b)) + (X a - X (a-b)) = t • u := by
    unfold X chartSurface t rankDiff tangentHeight
    rw [Submodule.coe_add,Submodule.coe_sub]
    module
  have hle := add_le_add h₁ h₂
  rw [← two_mul,← inner_add_right,he,real_inner_smul_right] at hle
  exact hle.trans (mul_le_of_le_one_right ht ((real_inner_le_norm _ _).trans_eq
    (by rw [hw.2.1,ho.2.1,one_mul])))

end Crossing.Contact
end
