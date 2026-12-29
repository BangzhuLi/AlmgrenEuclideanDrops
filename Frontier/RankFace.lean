module

public import Frontier.RankMean

@[expose] public section

/-! A segment of zero height extends past its endpoint by testing the
mean inequality at a nearby interior point of the segment. Compactness
of the supporting face then excludes every nontrivial segment. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {U : T → ℝ} {x y z : T} {L C : ℝ≥0} {R : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p q x₀ y₀ u : Model.X n} {r M c : ℝ} {a b : tangentSpace u}


theorem RankMean.extend_face (h : RankMean K R M)
    (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (ho : Outer K p u) (hR : 0 < R) (hR' : R ≤ r/16)
    (hb : b ∈ ball (0 : tangentSpace u) (R/4))
    (hx : p - (b : Model.X n) ∈ K) (hy : p + (b : Model.X n) ∈ K) :
    p - (b : Model.X n) - (b : Model.X n) ∈ K := by
  let U := tangentHeight K p u
  have h0 : U 0 = 0 := (tangentHeight_regular hk hr hi ho).2.2.1
  have hn : -b ∈ ball (0 : tangentSpace u) (R/4) := by simpa [mem_ball] using hb
  have hs : ball (0 : tangentSpace u) (R/4) ⊆ ball 0 (r/4) := ball_subset_ball (by linarith)
  have hp : U b = 0 := (rank_fibre_mem hk hr hi ho (hs hb)).mp hy
  have hm : U (-b) = 0 := (rank_fibre_mem hk hr hi ho (hs hn)).mp
    (by rw [Submodule.coe_neg,← sub_eq_add_neg]; exact hx)
  have hz : rankDiff U b 0 = 0 := by simp [rankDiff,h0,hp,hm]
  have hn' : -b ∈ ball (0 : tangentSpace u) R := ball_subset_ball (by linarith) hn
  have hstep : rankDiff U b (-b) = 0 := h.zero hk hr hi ho hR hR' hb hz hn'
  have h₂ : -b-b ∈ ball (0 : tangentSpace u) (r/4) := by
    rw [mem_ball,dist_zero_right] at hb ⊢
    apply (norm_sub_le _ _).trans_lt
    rw [norm_neg]
    linarith
  have he : U (-b-b) = 0 := by simpa [rankDiff,h0,hm] using hstep
  have hmem := (rank_fibre_mem hk hr hi ho h₂).mpr he
  rw [Submodule.coe_sub,Submodule.coe_neg,← add_sub_assoc,← sub_eq_add_neg] at hmem
  exact hmem

theorem RankMean.strict_support (h : RankMean K R M)
    (hk : Model.body K) (hr : 0 < r) (hi : InnerSpheres K r)
    (hR : 0 < R) (hR' : R ≤ r/16)
    (ho : Outer K p u) (hy : y₀ ∈ K) (hne : y₀ ≠ p) :
    0 < inner ℝ u (p-y₀) := by
  by_contra! hle
  have he : inner ℝ u (y₀-p) = 0 := le_antisymm (ho.2.2 _ hy)
    (by rw [← neg_sub,inner_neg_right]; linarith)
  let D := K ∩ {z | inner ℝ u (z-p) = 0}
  have hD : IsCompact D := hk.1.inter_right (isClosed_eq
    (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  have hy' : y₀ ∈ D := ⟨hy,he⟩
  obtain ⟨x,hx,hmax⟩ := hD.exists_isMaxOn ⟨y₀,hy'⟩ (f := fun z => ‖z-p‖)
    (continuous_id.sub continuous_const).norm.continuousOn
  have hxp : 0 < ‖x-p‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (hmax hy')
  have hux : inner ℝ u (x-p) = 0 := hx.2
  let t := min (1/4:ℝ) (R/(8*‖x-p‖))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/4 := min_le_left _ _
  have ht'' : t * (8*‖x-p‖) ≤ R := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let b : tangentSpace u := ⟨t • (p-x),by
    change inner ℝ u (t • (p-x)) = 0
    rw [real_inner_smul_right,← neg_sub,inner_neg_right,hux]
    simp⟩
  have hb : b ∈ ball (0 : tangentSpace u) (R/4) := by
    rw [mem_ball,dist_zero_right]
    change ‖t • (p-x)‖ < _
    rw [norm_smul,Real.norm_of_nonneg ht.le,norm_sub_rev]
    linarith only [ht'',hR]
  have ha (s : ℝ) (h₁ : 0 ≤ s) (h₂ : s ≤ 1) : x + s • (p-x) ∈ K := by
    rw [show x + s • (p-x) = (1-s) • x + s • p by module]
    exact hk.2.1 hx.1 ho.1 (by linarith) h₁ (by ring)
  have hc : Outer K (x + (b : Model.X n)) u := by
    refine ⟨ha t ht.le (by linarith),ho.2.1,fun z hz => ?_⟩
    rw [← sub_sub,inner_sub_right,show inner ℝ u (b : Model.X n) = 0 from b.2,sub_zero,
      show z-x = z-p-(x-p) by abel,inner_sub_right,hux,sub_zero]
    exact ho.2.2 z hz
  have hy₂ : x + (b : Model.X n) + (b : Model.X n) ∈ K := by
    change x + t • (p-x) + t • (p-x) ∈ K
    rw [add_assoc,← add_smul]
    exact ha _ (by positivity) (by linarith)
  have hl := h.extend_face hk hr hi hc hR hR' hb (by simpa using hx.1) hy₂
  rw [add_sub_cancel_right] at hl
  have hmem : x - (b : Model.X n) ∈ D := by
    refine ⟨hl,?_⟩
    change inner ℝ u (x - (b : Model.X n) - p) = 0
    rw [sub_right_comm,inner_sub_right,hux,show inner ℝ u (b : Model.X n) = 0 from b.2,sub_zero]
  have hle' : ‖x - t • (p-x) - p‖ ≤ ‖x-p‖ := hmax hmem
  rw [show x - t • (p-x) - p = (1+t) • (x-p) by module,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1+t)] at hle'
  linarith only [hle',mul_pos ht hxp]

end Crossing.Contact
end
