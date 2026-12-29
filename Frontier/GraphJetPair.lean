module

public import Frontier.GraphJet

@[expose] public section

/-! Local C¹ data form a class closed under finite products. -/
open Set Metric
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D : Set X} {V : X → Y} {U : X → Z} {M N : ℝ}

theorem GraphJet.grow (h : GraphJet V D M) (hm : M ≤ N) : GraphJet V D N where
  diff := h.diff
  bound := fun x hx => (h.bound x hx).trans hm
  mod8 := fun x hx y hy t ht h1 hd => (h.mod8 x hx y hy t ht h1 hd).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  mod4 := fun x hx y hy t ht h1 hd => (h.mod4 x hx y hy t ht h1 hd).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))

private theorem graph_prod_norm {A : X →L[ℝ] Y} {B : X →L[ℝ] Z} (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M) :
    ‖A.prod B‖ ≤ M := by
  refine (A.prod B).opNorm_le_bound ((norm_nonneg A).trans ha) ?_
  intro x
  change max ‖A x‖ ‖B x‖ ≤ _
  exact max_le ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

private theorem graph_prod_sub {A C : X →L[ℝ] Y} {B D : X →L[ℝ] Z}
    (ha : ‖A-C‖ ≤ M) (hb : ‖B-D‖ ≤ M) :
    ‖A.prod B - C.prod D‖ ≤ M := by
  rw [show A.prod B - C.prod D = (A-C).prod (B-D) by ext <;> rfl]
  exact graph_prod_norm ha hb

theorem GraphJet.pair (hv : GraphJet V D M) (hu : GraphJet U D M) :
    GraphJet (fun x => (V x,U x)) D M := by
  have hd (x : X) (hx : x ∈ D) : HasFDerivAt (fun x => (V x,U x))
      ((fderiv ℝ V x).prod (fderiv ℝ U x)) x :=
    (hv.diff x hx).hasFDerivAt.prodMk (hu.diff x hx).hasFDerivAt
  refine ⟨fun x hx => (hd x hx).differentiableAt,?_,?_,?_⟩
  · intro x hx
    rw [(hd _ hx).fderiv]
    exact graph_prod_norm (hv.bound _ hx) (hu.bound _ hx)
  · intro x hx y hy t ht h1 h
    rw [(hd _ hx).fderiv,(hd _ hy).fderiv]
    exact graph_prod_sub (hv.mod8 _ hx _ hy _ ht h1 h) (hu.mod8 _ hx _ hy _ ht h1 h)
  · intro x hx y hy t ht h1 h
    rw [(hd _ hx).fderiv,(hd _ hy).fderiv]
    exact graph_prod_sub (hv.mod4 _ hx _ hy _ ht h1 h) (hu.mod4 _ hx _ hy _ ht h1 h)

def InteriorJet (V : X → Y) (r : ℝ) : Prop :=
  ContDiffOn ℝ 1 V (ball 0 r) ∧ ∀ s : ℝ, s < r → ∃ M, 0 ≤ M ∧ GraphJet V (ball 0 s) M

theorem InteriorJet.pair {r : ℝ} (hv : InteriorJet V r) (hu : InteriorJet U r) :
    InteriorJet (fun x => (V x,U x)) r := by
  refine ⟨hv.1.prodMk hu.1,?_⟩
  intro s hs
  obtain ⟨M,hM,hm⟩ := hv.2 _ hs
  obtain ⟨N,_,hn⟩ := hu.2 _ hs
  exact ⟨max M N,hM.trans (le_max_left M N),
    (hm.grow (le_max_left M N)).pair (hn.grow (le_max_right M N))⟩

end Crossing.Contact
end
