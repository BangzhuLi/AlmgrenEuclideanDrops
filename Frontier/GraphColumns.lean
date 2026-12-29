module

public import Frontier.GraphLevel

@[expose] public section

/-! Reassembling smoothness from directional columns, including dimension zero. -/
open Set Metric
open scoped ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {V : X → Y} {r : ℝ} {k : ℕ} {D : Set X}

def graphSlice (e : X) : Y →L[ℝ] X →L[ℝ] Y :=
  ContinuousLinearMap.smulRightL ℝ X Y (innerSL ℝ e)

theorem graphSlice_sum (A : X →L[ℝ] Y) :
    (∑ i, graphSlice (stdOrthonormalBasis ℝ X i) (A (stdOrthonormalBasis ℝ X i))) = A := by
  let B := stdOrthonormalBasis ℝ X
  ext y
  rw [sum_apply]
  change (∑ i, inner ℝ (B i) y • A (B i)) = A y
  conv_rhs => rw [← B.sum_repr' y, map_sum]
  simp only [map_smul]

theorem graph_contDiff_columns {A : X → X →L[ℝ] Y} {m : ℕ∞ω}
    (h : ∀ e, ‖e‖ ≤ 1 → ContDiffOn ℝ m (fun x => A x e) D) :
    ContDiffOn ℝ m A D := by
  let B := stdOrthonormalBasis ℝ X
  have hi (i : Fin (Module.finrank ℝ X)) :
      ContDiffOn ℝ m (fun x => graphSlice (B i) (A x (B i))) D :=
    (graphSlice (Y := Y) (B i)).contDiff.comp_contDiffOn (h (B i) (B.norm_eq_one i).le)
  apply (ContDiffOn.sum (s := Finset.univ) (fun i _ => hi i)).congr
  exact fun x _ => (graphSlice_sum (A x)).symm

theorem graph_level_columns {A : X → X →L[ℝ] Y}
    (h : ∀ e, ‖e‖ ≤ 1 → GraphLevel (fun x => A x e) r k) :
    GraphLevel A r k := by
  let B := stdOrthonormalBasis ℝ X
  have hi (i : Fin (Module.finrank ℝ X)) :
      GraphLevel (fun x => graphSlice (B i) (A x (B i))) r k :=
    (h (B i) (B.norm_eq_one i).le).post (graphSlice (Y := Y) (B i)).contDiff
  have hs (s : Finset (Fin (Module.finrank ℝ X))) :
      GraphLevel (fun x => ∑ i ∈ s, graphSlice (B i) (A x (B i))) r k := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (h 0 (by simp)).post (F := fun _ : Y => (0 : X →L[ℝ] Y)) contDiff_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hi a).add ih
  exact (hs Finset.univ).congr (fun x _ => (graphSlice_sum (A x)).symm)

theorem graph_succ {m : ℕ} (hv : ContDiffOn ℝ 1 V (ball 0 r))
    (h : ∀ e, ‖e‖ ≤ 1 → ContDiffOn ℝ m (graphColumn V e) (ball 0 r)) :
    ContDiffOn ℝ ((m : ℕ∞ω)+1) V (ball 0 r) := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨hv.differentiableOn one_ne_zero, by simp, graph_contDiff_columns h⟩

end Crossing.Contact
end
