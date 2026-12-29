module

public import Frontier.TubeGauss
public import Frontier.CylinderVolume

@[expose] public section

/-! A short prism behind a local patch of the supporting boundary.
The base need not have interior or a null relative boundary. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t a b : ℝ}

variable {A : Set (Model.X n)} {σ : Measure (Model.X n)} {N : Model.X n → Model.X n}

theorem prism_base_small (hu : ‖u‖ = 1) (ha : A ⊆ closedBall p (r/32))
    {z : tangentSpace u} (hz : z ∈ (fun x => chartCoordinate hu (x-p)) '' A) :
    ‖(z : Model.X n)‖ ≤ r/32 := by
  obtain ⟨x,hx,rfl⟩ := hz
  have h : ‖(chartCoordinate hu (x-p) : Model.X n)‖ ^ 2 ≤ ‖x-p‖ ^ 2 := P_contract_sq hu _
  have hh := ha hx
  rw [mem_closedBall,dist_eq_norm] at hh
  exact (le_of_sq_le_sq h (norm_nonneg _)).trans hh

theorem prism_inside (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    (ha : A ⊆ closedBall p (r/32)) :
    {x | chartCoordinate hp.2.1 (x-p) ∈ (fun z => chartCoordinate hp.2.1 (z-p)) '' A ∧
      inner ℝ u (x-p) ∈ Ioo (-(r/8)) (-(r/16))} ⊆ K := by
  rintro x ⟨hx,hlo,hhi⟩
  apply hs p u hp
  rw [mem_closedBall,dist_eq_norm]
  let s := inner ℝ u (x-p)
  have hbase := prism_base_small hp.2.1 ha hx
  change ‖x-p-s • u‖ ≤ r/32 at hbase
  change -(r/8) < s at hlo
  change s < -(r/16) at hhi
  rw [show x - (p-r • u) = (x-p-s • u) + (s+r) • u by rw [add_smul]; abel]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [hlo,hr] : 0 < s+r),hp.2.1,mul_one]
  linarith

theorem prism_select (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u)
    (hf : A ⊆ frontier K) (ha : A ⊆ closedBall p (r/32))
    (y : Model.X n) (hy : y ∈ skin K) :
    let C := (fun z => chartCoordinate hp.2.1 (z-p)) '' A
    C.indicator (fun _ => (1:ℝ)) (chartCoordinate hp.2.1 (y-p)) *
      slabHeight (-(r/8)) (-(r/16)) (inner ℝ u (y-p)) =
        A.indicator (fun _ => -(r/16) - -(r/8)) y := by
  intro C
  by_cases h : y ∈ A
  · have hh := ha h
    rw [mem_closedBall,dist_eq_norm] at hh
    have ht := abs_real_inner_le_norm u (y-p)
    rw [hp.2.1,one_mul,abs_le] at ht
    have hcy : chartCoordinate hp.2.1 (y-p) ∈ C := ⟨y,h,rfl⟩
    rw [indicator_of_mem h,indicator_of_mem hcy,one_mul,
      slabHeight_right (show -(r/16) ≤ inner ℝ u (y-p) by linarith)]
  rw [indicator_of_notMem h]
  by_cases hcy : chartCoordinate hp.2.1 (y-p) ∈ C
  · suffices hle : inner ℝ u (y-p) ≤ -(r/8) by
      rw [slabHeight_left (by linarith : -(r/8) < -(r/16)) hle,mul_zero]
    by_contra! hgt
    have hz := prism_base_small hp.2.1 ha hcy
    change ‖y-p-inner ℝ u (y-p) • u‖ ≤ r/32 at hz
    obtain ⟨w,hw⟩ := hy
    have hu := hp.2.2 y hw.1
    have hynear : y ∈ ball p (r/4) := by
      rw [mem_ball,dist_eq_norm]
      have htr := norm_sub_le (y-p-inner ℝ u (y-p) • u) (-(inner ℝ u (y-p) • u))
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_smul,
        Real.norm_eq_abs,abs_of_nonpos hu,hp.2.1,mul_one] at htr
      linarith
    obtain ⟨z,hz',he⟩ := hcy
    have hz'' : z ∈ ball p (r/4) := mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (ha hz')) (by linarith))
    have hz1 := (chartSurface_inverse hk hs hp hr (hf hz') hz'').2
    have hy1 := (chartSurface_inverse hk hs hp hr (outer_on_frontier hw) hynear).2
    change chartCoordinate hp.2.1 (z-p) = _ at he
    rw [he,hy1] at hz1
    exact h (hz1.symm ▸ hz')
  · rw [indicator_of_notMem hcy,zero_mul]

/-- Local projection formula, even if the patch has a large relative boundary. -/
theorem prism_flux [IsFiniteMeasure σ] (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    (hg : GaussLaw K N volume σ) (hn : ∀ y ∈ skin K, ‖N y‖ = 1)
    (hc : IsCompact A) (hf : A ⊆ frontier K) (ha : A ⊆ closedBall p (r/32)) :
    (∫ y in A, inner ℝ (N y) u ∂σ) =
      volume.real ((fun x => chartCoordinate hp.2.1 (x-p)) '' A) := by
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]
  have hab : -(r/8) < -(r/16) := by linarith
  have him := hc.image (show Continuous (fun x => chartCoordinate hp.2.1 (x-p)) by fun_prop)
  have hsub : A ⊆ skin K := by
    rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    exact hf
  have h := tube_gauss_limit hk hg hn hp.2.1 p hab him (he.image _) hc hsub
    (prism_inside hr hs hp ha) (prism_select hk hr hs hp hf ha)
  rw [cylinder_volume p hp.2.1 him hab] at h
  exact mul_left_cancel₀ (sub_pos.mpr hab).ne' h.symm

end Crossing.Contact
end
