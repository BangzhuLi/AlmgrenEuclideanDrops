module

public import Frontier.SignedTrace
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

/-- Peano's second-order limit at a point with vanishing first jet.
Rolle's theorem only needs a first derivative nearby. -/
private theorem quadratic_at_origin {F D : ℝ → ℝ} {b : ℝ} (hF : F 0 = 0) (hD : D 0 = 0)
    (hfd : ∀ᶠ u in 𝓝 0, HasDerivAt F (D u) u) (hd : HasDerivAt D (2*b) 0) :
    Tendsto (fun t => (t^2)⁻¹ * F t) (𝓝[≠] 0) (𝓝 b) := by
  have ht : Tendsto (fun u : ℝ => u⁻¹ * (D u / 2)) (𝓝[≠] 0) (𝓝 b) := by
    have h := hd.div_const 2
    rw [show 2*b/2 = b by ring] at h
    simpa only [zero_add,hD,zero_div,sub_zero,smul_eq_mul] using h.tendsto_slope_zero
  obtain ⟨r,hr,hder⟩ := Metric.eventually_nhds_iff.mp hfd
  rw [Metric.tendsto_nhdsWithin_nhds] at ht ⊢
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := ht ε hε
  refine ⟨min r δ, lt_min hr hδ,?_⟩
  intro t hne ht
  change t ≠ 0 at hne
  let c := (t^2)⁻¹ * F t
  let G := fun u : ℝ => F u - c * u^2
  let E := fun u : ℝ => D u - c * (2*u)
  have hh (u : ℝ) (hu : dist u 0 ≤ dist t 0) : HasDerivAt G (E u) u := by
    have hd' := hder (hu.trans_lt (lt_min_iff.mp ht).1)
    have hp : HasDerivAt (fun x : ℝ => c * x^2) (c * (2*u)) u := by
      simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] using
        (hasDerivAt_pow 2 u).const_mul c
    exact hd'.sub hp
  have he : G 0 = G t := by
    have he' : c * t^2 = F t := by unfold c; field_simp
    simp [G,hF,he']
  have hu : ∃ u : ℝ, u ≠ 0 ∧ dist u 0 ≤ dist t 0 ∧ E u = 0 := by
    rcases lt_or_gt_of_ne hne with ht'|ht'
    · have hm (u) (hu : u ∈ Icc t 0) : dist u (0:ℝ) ≤ dist t 0 := by
        rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonpos hu.2,abs_of_neg ht']
        exact neg_le_neg hu.1
      obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_zero (f' := E) ht'
        (fun y hy => (hh y (hm y hy)).continuousAt.continuousWithinAt) he.symm
        (fun y hy => hh y (hm y ⟨hy.1.le,hy.2.le⟩))
      exact ⟨u,hu.2.ne,hm u ⟨hu.1.le,hu.2.le⟩,heq⟩
    · have hm (u) (hu : u ∈ Icc 0 t) : dist u (0:ℝ) ≤ dist t 0 := by
        rw [Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hu.1,abs_of_pos ht']
        exact hu.2
      obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_zero (f' := E) ht'
        (fun y hy => (hh y (hm y hy)).continuousAt.continuousWithinAt) he
        (fun y hy => hh y (hm y ⟨hy.1.le,hy.2.le⟩))
      exact ⟨u,hu.1.ne',hm u ⟨hu.1.le,hu.2.le⟩,heq⟩
  obtain ⟨u,hne',hu,heq⟩ := hu
  have hb := hbound (show u ∈ ({0} : Set ℝ)ᶜ from hne') (hu.trans_lt (lt_min_iff.mp ht).2)
  have hc : u⁻¹ * (D u / 2) = c := by
    rw [show D u = c * (2*u) from sub_eq_zero.mp heq]
    field_simp
  change dist c b < ε
  rwa [hc] at hb

variable {n : ℕ} {K : Set (Model.X n)} {x : Model.X n}

private theorem distance_ray_derivs
    {A : Model.X n →L[ℝ] Model.X n}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (signedSupport K) y)
    (ha : HasFDerivAt (gradient (signedSupport K)) A x) (e : Model.X n) :
    (∀ᶠ s : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => signedSupport K (x + t • e))
      (inner ℝ (gradient (signedSupport K) (x + s • e)) e) s) ∧
    HasDerivAt (fun t : ℝ => inner ℝ (gradient (signedSupport K) (x + t • e)) e)
      (inner ℝ (A e) e) 0 := by
  let p : ℝ → Model.X n := fun t => x + t • e
  have hp (t : ℝ) : HasDerivAt p e t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const e).const_add x)
  have hz : p 0 = x := by simp [p]
  have ht : Tendsto p (𝓝 0) (𝓝 x) := by
    simpa only [hz] using (hp 0).continuousAt.tendsto
  constructor
  · filter_upwards [ht.eventually hd] with s hs
    exact hs.hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hp s)
  · have hy : HasFDerivAt (gradient (signedSupport K)) A (p 0) := by rw [hz]; exact ha
    simpa only [inner_zero_right,zero_add,Function.comp_apply,p] using
      ((hy.comp_hasDerivAt 0 (hp 0)).inner ℝ (hasDerivAt_const (0:ℝ) e))

/-- A single symmetric second difference. No neighbourhood of
twice-differentiability and no boundary Hessian are assumed. -/
theorem signedSupport_second_tendsto
    {A : Model.X n →L[ℝ] Model.X n}
    (hn : 1 ≤ n) (hk : Model.body K) (hx : x ∈ frontier K)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (signedSupport K) y)
    (ha : HasFDerivAt (gradient (signedSupport K)) A x) (e : Model.X n) :
    Tendsto (fun s : ℝ => (s^2)⁻¹ *
      (signedSupport K (x + s • e) + signedSupport K (x - s • e)))
      (𝓝[≠] 0) (𝓝 (inner ℝ (A e) e)) := by
  let d := fun (v : Model.X n) (s : ℝ) => inner ℝ (gradient (signedSupport K) (x + s • v)) v
  let F := fun s : ℝ => signedSupport K (x + s • e) + signedSupport K (x + s • (-e))
  let D := fun s : ℝ => d e s + d (-e) s
  obtain ⟨hp,hp'⟩ := distance_ray_derivs hd ha e
  obtain ⟨hm,hm'⟩ := distance_ray_derivs hd ha (-e)
  have hF : F 0 = 0 := by simp [F,signedSupport_frontier hn hk hx]
  have hD : D 0 = 0 := by simp [D,d]
  have hf : ∀ᶠ u in 𝓝 0, HasDerivAt F (D u) u := by
    filter_upwards [hp,hm] with u hu hv
    exact hu.add hv
  have hD' : HasDerivAt D (2 * inner ℝ (A e) e) 0 := by
    have hh := hp'.add hm'
    rw [map_neg,inner_neg_left,inner_neg_right,neg_neg,← two_mul] at hh
    exact hh
  simpa only [F,smul_neg,← sub_eq_add_neg] using quadratic_at_origin hF hD hf hD'

/-- Pointwise convergence of the ambient second-difference test to the
trace at every boundary point with differentiable signed gradient. -/
theorem signedTrace_tendsto
    {A : Model.X n →L[ℝ] Model.X n}
    (hn : 1 ≤ n) (hk : Model.body K) (hx : x ∈ frontier K)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (signedSupport K) y)
    (ha : HasFDerivAt (gradient (signedSupport K)) A x) :
    Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ))
      (𝓝 (∑ i : Fin n, inner ℝ (A (EuclideanSpace.single i (1:ℝ)))
          (EuclideanSpace.single i (1:ℝ)))) := by
  simp only [signedTrace,Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  exact signedSupport_second_tendsto hn hk hx hd ha (EuclideanSpace.single i (1:ℝ))

end Crossing.Contact
end
