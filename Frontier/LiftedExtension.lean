module

public import Frontier.LiftedCone

@[expose] public section

/-! A scalar extension on all slopes, including graphs with repeated
slopes. No open-image assumption. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem exists_lifted_extension {A : ℝ} (hA : 0 ≤ A)
    {T : Set (Model.X n)} {p : Model.X n → Model.X n} {f : Model.X n → ℝ}
    (h0 : ∀ x ∈ T, 0 ≤ f x)
    (hf : ∀ x ∈ T, f x ≤ A * reciprocalW (p x)^2)
    (hl : ∀ x ∈ T, ∀ y ∈ T,
      f x - f y ≤ A * reciprocalW (p x) * liftedDist (p x) (p y)) :
    ∃ F : Model.X n → ℝ, (∀ x ∈ T, F (p x) = f x) ∧
      (∀ q, 0 ≤ F q ∧ F q ≤ A * reciprocalW q ^ 2) ∧
      ∀ q v, F q - F v ≤ 4*A*reciprocalW q*liftedDist q v := by
  let C (q x : Model.X n) := liftedCone A (f x) (p x) q
  let B (q : Model.X n) := insert (0:ℝ) (C q '' T)
  let F := fun q => sSup (B q)
  have hB (q) (t : ℝ) (ht : t ∈ B q) : t ≤ A * reciprocalW q ^ 2 := by
    rcases ht with rfl|⟨x,hx,rfl⟩
    · positivity
    · exact liftedCone_bound hA (hf x hx) q
  have hb (q) : BddAbove (B q) := ⟨_,fun _ h => hB q _ h⟩
  have hne (q) : (B q).Nonempty := ⟨0,Or.inl rfl⟩
  have hF (q) : 0 ≤ F q := le_csSup (hb q) (Or.inl rfl)
  have hC (q x) (hx : x ∈ T) : C q x ≤ F q := le_csSup (hb q) (Or.inr ⟨x,hx,rfl⟩)
  refine ⟨F,?_,fun q => ⟨hF q, csSup_le (hne q) (hB q)⟩,?_⟩
  · intro y hy
    apply le_antisymm
    · apply csSup_le (hne _)
      rintro t (rfl|⟨x,hx,rfl⟩)
      · exact h0 y hy
      · unfold C liftedCone
        have hm := mul_nonneg (mul_nonneg hA (reciprocalW_pos (p x)).le)
          (liftedDist_nonneg (p x) (p y))
        linarith only [hl x hx y hy,hm]
    · simpa [C,liftedCone,liftedDist] using hC (p y) y hy
  · intro q v
    rw [sub_le_iff_le_add]
    refine csSup_le (hne _) ?_
    have hz : 0 ≤ 4*A*reciprocalW q*liftedDist q v :=
      mul_nonneg (mul_nonneg (by positivity) (reciprocalW_pos _).le) (liftedDist_nonneg _ _)
    rintro t (rfl|⟨x,hx,rfl⟩)
    · exact add_nonneg hz (hF v)
    rcases le_or_gt (C q x) 0 with h|h
    · exact h.trans (add_nonneg hz (hF v))
    have hi : C q x - C v x ≤ 4*A*reciprocalW q*liftedDist q v :=
      liftedCone_slope hA (hf x hx) h v
    exact (sub_le_iff_le_add.mp hi).trans (add_le_add le_rfl (hC _ _ hx))

end Crossing.Contact
end
