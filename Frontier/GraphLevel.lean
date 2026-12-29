module

public import Frontier.GraphJetPost
public import Frontier.GraphColumn

@[expose] public section

/-! A finite hierarchy of differentiability with local Hölder control on
the top derivatives. Directional columns allow induction without choosing
coordinates in the differential equation. -/
open Set Metric Filter
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : ℝ} {V W : X → Y} {U : X → Z} {F : Y → Z} {k : ℕ}

def GraphLevel (V : X → Y) (r : ℝ) : ℕ → Prop
  | 0 => InteriorJet V r
  | k+1 => GraphLevel V r k ∧ ∀ e, ‖e‖ ≤ 1 → GraphLevel (graphColumn V e) r k

theorem GraphLevel.first (h : GraphLevel V r k) : InteriorJet V r := by
  induction k with
  | zero => exact h
  | succ k ih => rw [GraphLevel] at h; exact ih h.1

theorem GraphLevel.cont (h : GraphLevel V r k) : ContDiffOn ℝ 1 V (ball 0 r) :=
  h.first.1

theorem GraphLevel.diff (h : GraphLevel V r k) {x : X} (hx : x ∈ ball (0:X) r) :
    DifferentiableAt ℝ V x :=
  (h.cont.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx)

theorem GraphLevel.congr (h : GraphLevel V r k) (he : EqOn W V (ball 0 r)) :
    GraphLevel W r k := by
  have hD {P Q : X → Y} (ha : EqOn P Q (ball 0 r)) (x : X) (hx : x ∈ ball (0:X) r) :
      P =ᶠ[𝓝 x] Q := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact ha hz
  induction k generalizing W V with
  | zero =>
    change InteriorJet W r
    refine ⟨h.cont.congr he,?_⟩
    intro s hs
    obtain ⟨M,hM,hv⟩ := h.first.2 s hs
    have h₁ (x) (hx : x ∈ ball (0:X) s) := hD he x (ball_subset_ball hs.le hx)
    refine ⟨M,hM,fun x hx => (hv.diff _ hx).congr_of_eventuallyEq (h₁ x hx),?_,?_,?_⟩
    · intro x hx
      rw [(h₁ x hx).fderiv_eq]
      exact hv.bound _ hx
    · intro x hx y hy
      rw [(h₁ x hx).fderiv_eq,(h₁ y hy).fderiv_eq]
      exact hv.mod8 _ hx _ hy
    intro x hx y hy
    rw [(h₁ x hx).fderiv_eq,(h₁ y hy).fderiv_eq]
    exact hv.mod4 _ hx _ hy
  | succ k ih =>
    rw [GraphLevel] at h ⊢
    refine ⟨ih h.1 he,?_⟩
    intro e he'
    apply ih (h.2 e he')
    intro x hx
    unfold graphColumn
    rw [(hD he x hx).fderiv_eq]

theorem GraphLevel.pair (hv : GraphLevel V r k) (hu : GraphLevel U r k) :
    GraphLevel (fun x => (V x,U x)) r k := by
  induction k generalizing V U with
  | zero => exact hv.first.pair hu.first
  | succ k ih =>
    rw [GraphLevel] at hv hu ⊢
    refine ⟨ih hv.1 hu.1,?_⟩
    intro e he
    apply (ih (hv.2 e he) (hu.2 e he)).congr
    intro x hx
    have hD := (hv.1.diff hx).hasFDerivAt.prodMk (hu.1.diff hx).hasFDerivAt
    unfold graphColumn
    rw [hD.fderiv]
    rfl

theorem GraphLevel.post [FiniteDimensional ℝ X] (hv : GraphLevel V r k)
    (hf : ContDiff ℝ ∞ F) : GraphLevel (F ∘ V) r k := by
  induction k generalizing Y Z with
  | zero => exact hv.first.post hf
  | succ k ih =>
    rw [GraphLevel] at hv ⊢
    refine ⟨ih hv.1 hf,?_⟩
    intro e he
    let G : Y × Y → Z := fun p => fderiv ℝ F p.1 p.2
    have hg : ContDiff ℝ ∞ G :=
      ((hf.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
    apply (ih (hv.1.pair (hv.2 e he)) hg).congr
    intro x hx
    unfold graphColumn
    rw [fderiv_comp _ (hf.differentiable (by simp) _) (hv.1.diff hx)]
    rfl

theorem GraphLevel.add [FiniteDimensional ℝ X] (hv : GraphLevel V r k)
    (hw : GraphLevel W r k) : GraphLevel (fun x => V x + W x) r k :=
  (hv.pair hw).post (F := fun p : Y × Y => p.1 + p.2) (contDiff_fst.add contDiff_snd)

theorem GraphLevel.sub [FiniteDimensional ℝ X] (hv : GraphLevel V r k)
    (hw : GraphLevel W r k) : GraphLevel (fun x => V x - W x) r k :=
  (hv.pair hw).post (F := fun p : Y × Y => p.1 - p.2) (contDiff_fst.sub contDiff_snd)

theorem GraphLevel.apply [FiniteDimensional ℝ X] {U : X → (Y →L[ℝ] Z)}
    (hu : GraphLevel U r k) (hv : GraphLevel V r k) :
    GraphLevel (fun x => U x (V x)) r k :=
  (hu.pair hv).post (F := fun p : (Y →L[ℝ] Z) × Y => p.1 p.2)
    (contDiff_fst.clm_apply contDiff_snd)

end Crossing.Contact
end
