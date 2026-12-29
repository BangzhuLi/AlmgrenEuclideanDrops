module

public import Frontier.VariationBody

@[expose] public section

/-! A lower barrier for the actual convex hull of the displaced boundary.
No substitution of the closed hull or regularity assumption on the new boundary. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {φ : Model.X n → ℝ}
  {r t M L A : ℝ} {x p u : Model.X n}

/-- Displacement is exactly along the prescribed outer unit normal. -/
theorem displaced_outer_mem_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (ho : Outer K p u) (φ : Model.X n → ℝ) (t : ℝ) :
    p + (t * φ p) • u ∈ normalVariation K φ t := by
  have hp := outer_on_frontier ho
  have he := signedSupport_gradient_outer hn hk hr hs ho
  unfold normalVariation
  exact subset_convexHull ℝ _ ⟨p,hp,by simp only [he]⟩

/-- A support inequality in each unit direction implies actual membership
in a nonempty closed convex set. -/
theorem mem_of_unit_support (hn : 1 ≤ n) (hc : IsClosed K) (hv : Convex ℝ K)
    (h : ∀ u : Model.X n, ‖u‖ = 1 → ∃ z ∈ K, inner ℝ u x ≤ inner ℝ u z) :
    x ∈ K := by
  have hne : K.Nonempty := by
    obtain ⟨z,hz,_⟩ := h (PiLp.single 2 (⟨0,hn⟩ : Fin n) (1 : ℝ)) (by simp)
    exact ⟨z,hz⟩
  obtain ⟨y,hy,hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv x
  by_contra hx
  have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro he
    exact hx (he.symm ▸ hy)))
  let v := ‖x-y‖⁻¹ • (x-y)
  have hv' : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨z,hz,hle⟩ := h v hv'
  have hzy : inner ℝ v (z-y) ≤ 0 := by
    unfold v
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpos).le
      ((norm_eq_iInf_iff_real_inner_le_zero hv hy).mp hm z hz)
  have hxy : inner ℝ v (x-y) = ‖x-y‖ := by
    unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ hpos.ne',one_mul]
  rw [inner_sub_right] at hzy hxy
  linarith only [hpos,hzy,hxy,hle]

/-- Deep inclusion needs only the lower bound on the speed, at arbitrary time. -/
theorem signedSupport_deep_mem_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hb : ∀ p ∈ frontier K, -M ≤ φ p) (ht : 0 ≤ t)
    (hx : signedSupport K x ≤ -(t*M)) :
    x ∈ normalVariation K φ t := by
  refine mem_of_unit_support hn ((normalVariation_compact_convex hn hk hr hs hφ.continuousOn t).1).isClosed
    (convex_convexHull ℝ _) ?_
  intro v hv
  obtain ⟨p,hp,he,hmax⟩ := bodySupport_max hk v
  have ho : Outer K p v := by
    refine ⟨hp,hv,fun y hy => ?_⟩
    rw [inner_sub_right]
    exact sub_nonpos.mpr (hmax y hy)
  refine ⟨_,displaced_outer_mem_variation hn hk hr hs ho φ t,?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  linarith only [he,hx,le_signedSupport hk hv x,
    mul_le_mul_of_nonneg_left (hb p (outer_on_frontier ho)) ht]

/-- Convexity along a single line with an arbitrary base point. -/
theorem mem_line_interval {E : Set (Model.X n)} {a b s : ℝ}
    (hc : Convex ℝ E) (ha : p + a • u ∈ E) (hb : p + b • u ∈ E)
    (has : a ≤ s) (hsb : s ≤ b) : p + s • u ∈ E := by
  have hv : Convex ℝ {c : ℝ | p + c • u ∈ E} := by
    intro d hd e he v w hv hw hsum
    have h := hc (show p + d • u ∈ E from hd) (show p + e • u ∈ E from he) hv hw hsum
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hsum,one_smul,smul_smul,
      smul_smul,← add_smul] at h
    exact h
  have hseg := hv.segment_subset (show a ∈ {c : ℝ | p + c • u ∈ E} from ha)
    (show b ∈ {c : ℝ | p + c • u ∈ E} from hb)
  rw [segment_eq_Icc (has.trans hsb)] at hseg
  exact hseg (show s ∈ Icc a b from ⟨has,hsb⟩)

/-- On a normal ray the real hull contains every point between
the centre of the inner ball and the moved boundary point. -/
theorem normal_ray_mem_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hb : ∀ p ∈ frontier K, -M ≤ φ p) (ht : 0 ≤ t) (hm : t*M ≤ r)
    (ho : Outer K p u) {s : ℝ} (hlo : -r ≤ s) (hhi : s ≤ t * φ p) :
    p + s • u ∈ normalVariation K φ t := by
  refine mem_line_interval (a := -r) (convex_convexHull ℝ _) ?_
    (displaced_outer_mem_variation hn hk hr hs ho φ t) hlo hhi
  apply signedSupport_deep_mem_variation hn hk hr hs hφ hb ht
  rw [(signedSupport_normal_ray hn hk hr hs ho (le_refl (-r))).1]
  exact neg_le_neg hm

/-- Quadratic lower barrier in the moving collar. The one-sided Lipschitz
inequality need only compare x with points of the old boundary. -/
theorem signedSupport_collar_mem_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hb : ∀ p ∈ frontier K, -M ≤ φ p) (ht : 0 ≤ t) (hm : t*M ≤ r)
    (hL : 0 ≤ L) (hA : L*M ≤ A) (hLip : ∀ p ∈ frontier K, φ x - φ p ≤ L * ‖x-p‖)
    (hd : |signedSupport K x| ≤ t*M) (hx : signedSupport K x - t * φ x ≤ -(A*t^2)) :
    x ∈ normalVariation K φ t := by
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  let p := x - signedSupport K x • u
  have ho : Outer K p u := signedMax_outer hk hu
  have xp : ‖x-p‖ = |signedSupport K x| := by
    unfold p
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,hu.1,mul_one]
  have hlow := (abs_le.mp (hd.trans hm)).1
  have hhigh : signedSupport K x ≤ t * φ p := by
    have h := (hLip p (outer_on_frontier ho)).trans
      (mul_le_mul_of_nonneg_left (xp.trans_le hd) hL)
    linarith only [hx,mul_le_mul_of_nonneg_left h ht,mul_le_mul_of_nonneg_right hA (sq_nonneg t)]
  simpa only [p,sub_add_cancel] using
    normal_ray_mem_variation hn hk hr hs hφ hb ht hm ho hlow hhigh

/-- The unscaled displaced hull is a genuine convex body for t*M < r. -/
theorem body_normalVariation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hb : ∀ p ∈ frontier K, -M ≤ φ p) (ht : 0 ≤ t) (hm : t*M < r) :
    Model.body (normalVariation K φ t) := by
  refine ⟨(normalVariation_compact_convex hn hk hr hs hφ.continuousOn t).1,convex_convexHull ℝ _,?_⟩
  have hsub : {x | signedSupport K x < -(t*M)} ⊆ normalVariation K φ t := by
    intro y hy
    exact signedSupport_deep_mem_variation hn hk hr hs hφ hb ht
      (le_of_lt (show signedSupport K y < -(t*M) from hy))
  obtain ⟨u,hu⟩ := signedSupport_max hn hk 0
  have ho := signedMax_outer hk hu
  refine ⟨(0 - signedSupport K 0 • u) + (-r) • u,interior_maximal hsub
    (isOpen_lt (continuous_signedSupport hn hk) continuous_const) ?_⟩
  exact (signedSupport_normal_ray hn hk hr hs ho (le_refl (-r))).1.trans_lt
    (neg_lt_neg hm)

/-- The lower sublevel lies in the true convex hull. Concavity allows
a one-sided growth bound from the old boundary even for distant x. -/
theorem signedSupport_sublevel_subset_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hb : ∀ p ∈ frontier K, |φ p| ≤ M) (ht : 0 ≤ t) (hm : t*M ≤ r)
    (hL : 0 ≤ L) (htL : t*L < 1) (hA : L*M ≤ A)
    (hLip : ∀ x, ∀ p ∈ frontier K, φ x - φ p ≤ L * ‖x-p‖) :
    {x | signedSupport K x - t * φ x ≤ -(A*t^2)} ⊆ normalVariation K φ t := by
  have hlo : ∀ p ∈ frontier K, -M ≤ φ p := fun p hp => (abs_le.mp (hb p hp)).1
  intro x hx
  change signedSupport K x - t * φ x ≤ -(A*t^2) at hx
  by_cases hy : signedSupport K x ≤ -(t*M)
  · exact signedSupport_deep_mem_variation hn hk hr hs hφ hlo ht hy
  apply signedSupport_collar_mem_variation hn hk hr hs hφ hlo ht hm hL hA (hLip x) _ hx
  refine abs_le.mpr ⟨(not_le.mp hy).le,?_⟩
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  let p := x - signedSupport K x • u
  have hp : p ∈ frontier K := outer_on_frontier (signedMax_outer hk hu)
  have hb' := (abs_le.mp (hb p hp)).2
  have hM := (abs_nonneg _).trans (hb p hp)
  by_contra! hgt
  have xpos := (mul_nonneg ht hM).trans_lt hgt
  have h := hLip x p hp
  have xp : ‖x-p‖ = signedSupport K x := by
    unfold p
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,hu.1,mul_one,abs_of_pos xpos]
  rw [xp] at h
  have he := mul_pos (sub_pos.mpr htL) (sub_pos.mpr hgt)
  linarith only [he,hx,mul_le_mul_of_nonneg_left hb' ht,mul_le_mul_of_nonneg_left h ht,
    mul_le_mul_of_nonneg_right hA (sq_nonneg t)]

open scoped Pointwise

/-- A global, one-sided bound based at any point in a compact body.
A unit chord on the opposite side is enough, even for points far away. -/
theorem concave_growth_of_unit_bound (hf : ConcaveOn ℝ univ φ)
    (hb : ∀ y ∈ K + closedBall (0 : Model.X n) 1, |φ y| ≤ M)
    (hp : p ∈ K) (x : Model.X n) : φ x - φ p ≤ (2*M) * ‖x-p‖ := by
  by_cases he : x = p
  · simp [he]
  let d := ‖x-p‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let u := d⁻¹ • (p-x)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),norm_sub_rev]
    exact inv_mul_cancel₀ hd.ne'
  have hy := (abs_le.mp (hb (p+u) (mem_add.mpr ⟨p,hp,u,by
    rw [mem_closedBall,dist_zero_right,hu],rfl⟩))).1
  have hb' := (abs_le.mp (hb p (mem_add.mpr ⟨p,hp,0,by simp,add_zero _⟩))).2
  let a := (1+d)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hab : a + a*d = 1 := by
    calc
      _ = a * (1+d) := by ring
      _ = 1 := inv_mul_cancel₀ (by linarith : 1 + d ≠ 0)
  have hrep : a • x + (a*d) • (p+u) = p := by
    have he' : (a*d) • u = a • (p-x) := by
      unfold u
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]
    rw [smul_add,he',add_left_comm,← smul_add,add_sub_cancel,← add_smul,add_comm (a*d),hab,
      one_smul]
  have h := hf.2 (mem_univ x) (mem_univ (p+u)) ha.le (mul_pos ha hd).le hab
  rw [hrep,smul_eq_mul,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ha
  change a * (φ x - φ p) ≤ a * (2*M*d)
  linarith only [h,congrArg (· * φ p) hab,mul_le_mul_of_nonneg_left hy (mul_pos ha hd).le,
    mul_le_mul_of_nonneg_left hb' (mul_pos ha hd).le]

/-- No extra global growth hypothesis is needed for an entire continuous
concave test. The very same M also bounds the test on the unit collar. -/
theorem exists_concave_variation_bounds (hk : Model.body K)
    (hφ : Continuous φ) (hf : ConcaveOn ℝ univ φ) :
    ∃ M : ℝ, 0 < M ∧ (∀ y ∈ K + closedBall (0 : Model.X n) 1, |φ y| ≤ M) ∧
      (∀ p ∈ frontier K, |φ p| ≤ M) ∧
      ∀ x, ∀ p ∈ frontier K, φ x - φ p ≤ (2*M) * ‖x-p‖ := by
  obtain ⟨C,hC⟩ := (hk.1.add (isCompact_closedBall (0 : Model.X n) 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hb : ∀ y ∈ K + closedBall (0 : Model.X n) 1, |φ y| ≤ max C 1 := by
    intro y hy
    rw [← Real.norm_eq_abs]
    exact (hC y hy).trans (le_max_left _ _)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),hb,?_,?_⟩
  · exact fun p hp => hb p (mem_add.mpr
      ⟨p,hk.1.isClosed.frontier_subset hp,0,by simp,add_zero _⟩)
  · exact fun x _ hp => concave_growth_of_unit_bound hf hb (hk.1.isClosed.frontier_subset hp) x

/-- A uniform lower barrier for all sufficiently small positive times and
all sufficiently large quadratic constants. -/
theorem eventually_lower_variation (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hf : ConcaveOn ℝ univ φ) :
    ∃ M : ℝ, 0 < M ∧ (∀ y ∈ K + closedBall (0 : Model.X n) 1, |φ y| ≤ M) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Model.body (normalVariation K φ t) ∧
        {x | signedSupport K x ≤ -(t*M)} ⊆ normalVariation K φ t ∧
        ∀ A : ℝ, (2*M)*M ≤ A →
          {x | signedSupport K x - t * φ x ≤ -(A*t^2)} ⊆ normalVariation K φ t := by
  obtain ⟨M,hM,hb,hp,hl⟩ := exists_concave_variation_bounds hk hφ hf
  refine ⟨M,hM,hb,?_⟩
  have htM : ∀ᶠ t in 𝓝[>] (0:ℝ), t*M < r := by
    exact (show ContinuousWithinAt (fun t : ℝ => t*M) (Ioi 0) 0 from
      (continuous_id.mul continuous_const).continuousWithinAt).eventually
        (gt_mem_nhds (show (0:ℝ)*M < r by simpa using hr))
  have htL : ∀ᶠ t in 𝓝[>] (0:ℝ), t*(2*M) < 1 := by
    exact (show ContinuousWithinAt (fun t : ℝ => t*(2*M)) (Ioi 0) 0 from
      (continuous_id.mul continuous_const).continuousWithinAt).eventually
        (gt_mem_nhds (show (0:ℝ)*(2*M) < 1 by simp))
  filter_upwards [self_mem_nhdsWithin,htM,htL] with t ht hm hL
  have ht' := (show 0 < t from ht).le
  have hb' : ∀ p ∈ frontier K, -M ≤ φ p := fun p h => (abs_le.mp (hp p h)).1
  exact ⟨body_normalVariation hn hk hr hs hφ hb' ht' hm,
    fun _ hx => signedSupport_deep_mem_variation hn hk hr hs hφ hb' ht' hx,
    fun _ hA => signedSupport_sublevel_subset_variation hn hk hr hs hφ hp ht' hm.le
      (by positivity) hL hA hl⟩

end Crossing.Contact
end
