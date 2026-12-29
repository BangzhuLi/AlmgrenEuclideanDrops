module

public import Frontier.CollarRadius

@[expose] public section

/-! A globally Lipschitz extension of the scaled inverse W(q) T(q). -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

def collarExtensionScale (n : ℕ) (c r : ℝ) : ℝ≥0 :=
  lipschitzExtensionConstant (Model.X n) * Real.toNNReal (2 * W (1/(2*c)) + r)

theorem collar_weighted_inverse (hn : 1 ≤ n) (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let p := slope (envelope K) u δ
    ∃ S : Model.X n → Model.X n, LipschitzWith (collarExtensionScale n c r) S ∧
      ∀ x ∈ interior K, S (p x) = W (p x) • x := by
  intro p
  have hxy : InjOn p K := by
    intro x hx y hy he
    have h : (⟨x,hx⟩ : K) = ⟨y,hy⟩ :=
      (envelope_slope_antilipschitz hk hr hu hδ hδ').injective he
    exact congrArg Subtype.val h
  have hi := hxy.leftInvOn_invFunOn
  let F := fun t => W t • Function.invFunOn p K t
  let b := Real.toNNReal (2 * W (1/(2*c)) + r)
  have hL : LipschitzOnWith b F (p '' interior K) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    have hR : ‖y‖ ≤ r := by simpa [mem_closedBall] using hr hy'
    have hR' := (norm_nonneg _).trans hR
    have hw := W_pos (1/(2*c))
    have hs := collar_scale hn hk hu hc hch hδ hδ' hx
    have ht := collar_two_point hk hu hδ hx' hy'
    have hh := (collar_W_lip n).dist_le_mul (p x) (p y)
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at hh
    unfold F b
    rw [hi hx',hi hy',Real.coe_toNNReal _ (by positivity),dist_eq_norm]
    have heq : W (p x) • x - W (p y) • y =
        W (p x) • (x-y) + (W (p x) - W (p y)) • y := by
      rw [smul_sub,sub_smul]; abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (W_pos _).le,Real.norm_eq_abs,← dist_eq_norm]
    refine (add_le_add (mul_le_mul_of_nonneg_left ht (W_pos _).le)
      (mul_le_mul hh hR (norm_nonneg _) dist_nonneg)).trans ?_
    change height (envelope K) δ x * W (p x) ≤ _ at hs
    change W (p x) * (2 * height (envelope K) δ x * dist (p x) (p y)) + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hs (dist_nonneg (x := p x) (y := p y))]
  obtain ⟨S,hS,he⟩ := hL.extend_finite_dimension
  refine ⟨S,hS,fun x hx => ?_⟩
  have h := he (mem_image_of_mem p hx)
  exact h.symm.trans (show F (p x) = W (p x) • x by unfold F; rw [hi (interior_subset hx)])


end Crossing.Contact
end
