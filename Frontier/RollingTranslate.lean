import Frontier.RollingOffset

/-! A common local upper bound and nonnegativity give a centred
coercive comparison problem with exactly the same local data. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

/-- Recentring is internal. The new problem still minimizes among
all convex bodies, including those beyond the ball of agreement. -/
theorem rolling_recenter_convex_min (hR : 0 ≤ R) (hc : ConvexOn ℝ univ g)
    (h₀ : ∀ x, 0 ≤ g x) (hm : Model.convexMin g v K) (hs : K ⊆ closedBall o R)
    (hB : ∀ x ∈ closedBall o (3*R), g x ≤ B) :
    let S := (fun x => x + -o) '' K
    S ⊆ closedBall 0 R ∧ ∃ f, Model.potential f ∧ Model.convexMin f v S ∧
      ∀ x ∈ closedBall 0 (3*R), ‖f x‖ ≤ B := by
  intro S
  have hS : Model.body S := translated_rolling_body hm.1 (-o)
  have hsub : S ⊆ closedBall 0 R := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_closedBall,dist_eq_norm,sub_eq_add_neg,neg_zero,add_zero] using hs hx
  have hvol : volume S = ENNReal.ofReal v :=
    (volume_translated hm.1.1.measurableSet (-o)).trans hm.2.1
  let f := fun x : Model.X n => max (g (x+o)) (‖x‖ - 3*R)
  have ht : ConvexOn ℝ univ (fun x => g (x+o)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have hh := hc.2 (mem_univ (x+o)) (mem_univ (y+o)) ha hb hab
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at hh
  have hf : Model.potential f := by
    have hw : ConvexOn ℝ univ (fun x : Model.X n => ‖x‖ - 3*R) :=
      convexOn_univ_norm.sub (concaveOn_const (3*R) convex_univ)
    refine ⟨ht.sup hw,?_⟩
    intro C
    exact ⟨C + 3*R,fun x hx => (le_sub_iff_add_le.mpr hx).trans (le_max_right _ _)⟩
  have he (x) (hx : x ∈ closedBall 0 (3*R)) : f x = g (x+o) := by
    rw [mem_closedBall,dist_zero_right] at hx
    exact max_eq_left ((sub_nonpos.mpr hx).trans (h₀ _))
  have hb : BddBelow (range g) := ⟨0,by rintro _ ⟨x,rfl⟩; exact h₀ _⟩
  have hback : (fun z => z+o) '' S = K := by simp only [S,image_image,neg_add_cancel_right,image_id']
  have hreal (E : Set (Model.X n)) (hE : Model.body E) := energy_eq_real_bounded
    (show Model.finitePerimeter E from ⟨hE.1.measurableSet,body_perimeter_lt_top hE⟩)
    hE.1.isBounded hf
  have hsame : Model.energy f S = Model.energy g K := by
    have hl := rolling_body_energy_translation hc hb hS o
    rw [hback] at hl
    rw [hreal S hS,hl]
    have hEq : EqOn f (fun x => g (x+o)) S :=
      fun x hx => he x (closedBall_subset_closedBall (by linarith only [hR]) (hsub hx))
    rw [setIntegral_congr_fun hS.1.measurableSet hEq]
  refine ⟨hsub,f,hf,⟨hS,hvol,?_⟩,?_⟩
  · intro E hE hV
    rw [hsame]
    refine (hm.2.2 _ (translated_rolling_body hE o)
      ((volume_translated hE.1.measurableSet o).trans hV)).trans ?_
    rw [rolling_body_energy_translation hc hb hE,hreal E hE,EReal.coe_le_coe_iff]
    have hi : IntegrableOn (fun x => g (x+o)) E :=
      ht.locallyLipschitz.continuous.continuousOn.integrableOn_compact hE.1
    have hj : IntegrableOn f E :=
      hf.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hE.1
    exact add_le_add le_rfl (integral_mono hi hj (fun _ => le_max_left _ _))
  intro x hx
  rw [he x hx,Real.norm_eq_abs,abs_of_nonneg (h₀ _)]
  exact hB _ (by simpa only [mem_closedBall,dist_zero_right,dist_add_self_left] using hx)

end Crossing.Contact
end
