module

public import Frontier.OuterTransfer
public import Frontier.GapObstruction

@[expose] public section

/-! A sequence of actual defects on the unmodified bounded competitors.
The small parameter simultaneously controls relative loss and source error.
No alignment or regularity of the target boundary is assumed. -/
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}

structure SquareFailure (g : Model.X n → ℝ) (v : ℝ) (K : Set (Model.X n))
    (E S : ℕ → Set (Model.X n)) (d η ε : ℕ → ℝ) : Prop where
  small : Tendsto ε atTop (𝓝 0)
  positive : ∀ j, 0 < ε j
  width : ∀ j, η j = ε j * (Model.asymmetry K (E j))^2
  limit : Tendsto η atTop (𝓝 0)
  loss : Tendsto d atTop (𝓝 0)
  target : ∀ j, Model.adm v (E j)
  bounded : ∀ j, Bornology.IsBounded (E j)
  perimeter : ∀ j, (Model.perimeter (E j)).toReal ≤
    (Model.perimeter K).toReal + Model.correlation g K K + (2*v)^2
  asymm : ∀ j, Model.asymmetry K (E j) ∈ Ioo (0:ℝ) (ε j)
  gap : ∀ j, Model.gap g K (E j) < η j
  body : ∀ j, Model.body (S j)
  mass : ∀ j, volume (S j) = volume K
  lower : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j
  upper : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j}
  realized : ∀ j, DefectRealized (S j) (E j) (d j)
  bounds : ∀ j, d j ∈ Ico (0:ℝ) (η j)

theorem square_failure_of_no_constant
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) :
    ∃ E S d η ε, SquareFailure g v K E S d η ε := by
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hε (j) : ε j ∈ Ioc (0:ℝ) 1 := by
    unfold ε
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose E S d he hb hp hpos hsmall hgap hs hm' hlo hhi hd hd0 hd' using fun j =>
    small_square_obstruction hn hv hg hm h (hε j)
  let η := fun j => ε j * (Model.asymmetry K (E j))^2
  have ha : Tendsto (fun j => Model.asymmetry K (E j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => (hpos j).le) (fun j => (hsmall j).le) ht
  have hl : Tendsto η atTop (𝓝 0) := by simpa [η] using ht.mul (ha.pow 2)
  exact ⟨E,S,d,η,ε,ht,fun j => (hε j).1,fun _ => rfl,hl,
    squeeze_zero hd0 (fun j => (hd' j).le) hl,he,hb,
    fun j => by simpa only [one_mul] using hp j,
    fun j => ⟨hpos j,hsmall j⟩,hgap,hs,hm',hlo,hhi,hd,fun j => ⟨hd0 j,hd' j⟩⟩

end Crossing.Contact
end
