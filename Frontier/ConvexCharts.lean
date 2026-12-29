module

public import Frontier.FibreSlopes
public import Frontier.SupportGradient
public import Frontier.ConvexRolling

@[expose] public section

/-! The defining functions use the same sign as Model.stationary. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

/-- A convex defining function with non-vanishing Lipschitz gradient.
The last clause specifies the graph in a uniform tangent cylinder. -/
def RollingChart (K : Set (Model.X n)) (r : ℝ) (p u : Model.X n)
    (φ : Model.X n → ℝ) : Prop :=
  let D := ball p (r/4)
  ConvexOn ℝ D φ ∧ ContDiffOn ℝ 1 φ D ∧ φ p = 0 ∧ gradient φ p = u ∧
  (∀ x ∈ D, (x ∈ K ↔ φ x ≤ 0) ∧ (x ∈ interior K ↔ φ x < 0) ∧
    (x ∈ frontier K ↔ φ x = 0) ∧ gradient φ x ≠ 0 ∧
    inner ℝ (gradient φ x) u = 1 ∧ ‖gradient φ x‖ ≤ 2 ∧
    Outer K (x - φ x • u) (Model.normal φ x)) ∧
  (∀ x ∈ D, ∀ y ∈ D, ‖gradient φ x - gradient φ y‖ ≤ 18/r * ‖x-y‖) ∧
  ∀ z : Model.X n, inner ℝ u z = 0 → ‖z‖ < r/4 →
    |φ (p+z)| < r/4 ∧ ∀ t : ℝ, |t| < r/4 →
    (p + z + t • u ∈ K ↔ t ≤ -φ (p+z)) ∧
    (p + z + t • u ∈ frontier K ↔ t = -φ (p+z))

theorem rolling_chart (hk : Model.body K) (h : InnerSpheres K r) (hp : Outer K p u)
    (hr : 0 < r) : RollingChart K r p u (fibreLevel K u) := by
  obtain ⟨V,hs,hsub,_,hl⟩ := fibre_slopes hk h hp hr
  obtain ⟨hg,hc,_⟩ := smooth_of_lipschitz_support isOpen_ball (by positivity : 0 ≤ 18/r) hsub hl
  let φ := fibreLevel K u
  let D := ball p (r/4)
  have hp' : p ∈ D := mem_ball_self (by positivity)
  have eq (x) (hx : x ∈ D) : gradient φ x = V x := (hg x hx).gradient
  have he (x) (hx : x ∈ D) : (x ∈ K ↔ φ x ≤ 0) ∧
      (x ∈ interior K ↔ φ x < 0) ∧ (x ∈ frontier K ↔ φ x = 0) := by
    simpa only [zero_smul,sub_zero] using fibre_region hk h hp hr hx (by positivity : 0 < r/4)
  have hz := (he p hp').2.2.mp (outer_on_frontier hp)
  change RollingChart K r p u φ
  refine ⟨?_,hc,hz,?_,?_,?_,?_⟩
  · refine ⟨convex_ball _ _,?_⟩
    intro x hx y hy a b ha hb hab
    let z := a • x + b • y
    have hm : z ∈ D := (convex_ball p (r/4)) hx hy ha hb hab
    have h₁ := mul_le_mul_of_nonneg_left (hsub z hm x hx) ha
    have h₂ := mul_le_mul_of_nonneg_left (hsub z hm y hy) hb
    have h₃ : a * inner ℝ (V z) x + b * inner ℝ (V z) y = inner ℝ (V z) z := by
      simp only [z,inner_add_right,real_inner_smul_right]
    rw [inner_sub_right] at h₁ h₂
    change fibreLevel K u z ≤ a * fibreLevel K u x + b * fibreLevel K u y
    linarith only [h₁,h₂,h₃,congrArg (fun t : ℝ => t * inner ℝ (V z) z) hab,
      congrArg (fun t : ℝ => t * fibreLevel K u z) hab]
  · obtain ⟨hunit,_,hout⟩ := hs p hp'
    change Outer K (p - φ p • u) _ at hout
    rw [hz,zero_smul,sub_zero] at hout
    obtain ⟨N,_,hu,_⟩ := inner_spheres_normal hk h hr
    have ht := (hu _ _ hout).trans (hu _ _ hp).symm
    have hn : ‖V p‖ ≠ 0 := norm_ne_zero_iff.mpr (by
      intro hz'
      rw [hz',inner_zero_left] at hunit
      exact zero_ne_one hunit)
    have hV : ‖V p‖ • u = V p := by rw [← ht,smul_inv_smul₀ hn]
    rw [← hV,real_inner_smul_left,real_inner_self_eq_norm_sq,hp.2.1,one_pow,mul_one] at hunit
    rw [eq p hp',← hV,hunit,one_smul]
  · intro x hx
    obtain ⟨hx₁,hx₂,hx₃⟩ := he x hx
    obtain ⟨hunit,hsz,hout⟩ := hs x hx
    rw [Model.normal,eq x hx]
    refine ⟨hx₁,hx₂,hx₃,?_,hunit,hsz,hout⟩
    intro hz'
    rw [hz',inner_zero_left] at hunit
    exact zero_ne_one hunit
  · intro x hx y hy
    rw [eq x hx,eq y hy]
    exact hl x hx y hy
  · intro z _ hz'
    have hx : p+z ∈ D := by simpa [D,mem_ball] using hz'
    refine ⟨(fibre_top hk h hp hr hx).1,?_⟩
    intro t ht
    obtain ⟨h₁,_,h₃⟩ := fibre_region hk h hp hr hx (t := -t)
      (by linarith only [(abs_lt.mp ht).1])
    rw [neg_smul,sub_neg_eq_add] at h₁ h₃
    exact ⟨h₁.trans (by unfold φ; constructor <;> intro h' <;> linarith only [h']),
      h₃.trans (by unfold φ; constructor <;> intro h' <;> linarith only [h'])⟩

theorem convex_min_charts {g : Model.X n → ℝ} {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ r : ℝ, 0 < r ∧ InnerSpheres K r ∧ ∀ p ∈ frontier K, ∃ u,
      Outer K p u ∧ RollingChart K r p u (fibreLevel K u) := by
  obtain ⟨r,hr,h,N,hN,_⟩ := convex_min_normals hn hv hg hm
  exact ⟨r,hr,h,fun p hp => ⟨N p,hN p hp,rolling_chart hm.1 h (hN p hp) hr⟩⟩

end Crossing.Contact
end
