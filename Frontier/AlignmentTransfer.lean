import Frontier.AlignmentLayer

/-! Paper I 11.1. A single good shift gives the simultaneous estimates at
every cost minimizer of the very same graph. The target may be unbounded.
The measure in the boundary term is an arbitrary finite spatial measure. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact.Alignment
variable {n : ℕ} {K E : Set (Model.X n)} {μ : Measure (Model.X n)}
    {Y : Model.X n → Model.X n} {p t u : Model.X n} {r v M L δ : ℝ}

def total (K E : Set (Model.X n)) (Y : Model.X n → Model.X n)
    (μ : Measure (Model.X n)) (u : Model.X n) : ℝ :=
  cost K Y u + mass K E u ^ 2 + boundary K μ u + layer K E u

def transfer (n : ℕ) (v r M L : ℝ) : ℝ :=
  let G := factor n v r
  3 * L + (2 * G^2 + G + 1) * (4 * L / v) + 2 * (1 + M * (4 * L + 1))

def full (n : ℕ) (v r L : ℝ) : ℝ := (1 + 24 * n * v / r) * L

theorem boundary_nonneg (K : Set (Model.X n)) (μ : Measure (Model.X n)) (t : Model.X n) :
    0 ≤ boundary K μ t := integral_nonneg fun _ => sq_nonneg _

theorem layer_nonneg (K E : Set (Model.X n)) (t : Model.X n) :
    0 ≤ layer K E t := integral_nonneg (weight_nonneg K t)

theorem cost_le_total (K E : Set (Model.X n)) (Y : Model.X n → Model.X n)
    (μ : Measure (Model.X n)) (t : Model.X n) :
    cost K Y t ≤ total K E Y μ t := by
  unfold total
  linarith only [sq_nonneg (mass K E t),boundary_nonneg K μ t,layer_nonneg K E t]

theorem transfer_pos (n : ℕ) (hv : 0 < v) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    0 < transfer n v r M L := by
  unfold transfer factor
  dsimp only
  positivity

/-- Individual deterministic bound before using a perimeter estimate. -/
theorem improve [IsFiniteMeasure μ] (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hb : closedBall p r ⊆ K) (he : MeasurableSet E)
    (hef : volume E ≠ ⊤) (hu : cost K Y u ≤ cost K Y t) :
    let G := factor n (volume.real K) r
    total K E Y μ u ≤ 3 * total K E Y μ t +
      (2 * G^2 + G + 1) * gap u t ^ 2 + 2 * (μ.real univ * gap u t ^ 2) := by
  intro G
  have hm := mass_le hk hr hb hef u t
  have hm' : mass K E u ^ 2 ≤ 2 * mass K E t ^ 2 + 2 * G^2 * gap u t ^ 2 := by
    change mass K E u ≤ mass K E t + G * gap u t at hm
    have h0 : 0 ≤ mass K E u := measureReal_nonneg
    nlinarith only [pow_le_pow_left₀ h0 hm 2, sq_nonneg (mass K E t - G * gap u t)]
  have hV : layer K E u ≤ layer K E t + mass K E t * gap u t +
      G * gap u t ^ 2 := layer_le hn hk hr hb he hef u t
  have hB := boundary_le (μ := μ) hn hk u t
  unfold total
  linarith only [hm',hV,hB,hu,sq_nonneg (mass K E t - gap u t),
    sq_nonneg (mass K E t),sq_nonneg (gap u t),cost_nonneg K Y t,
    boundary_nonneg K μ t,layer_nonneg K E t]

/-- The only perimeter information needed for a uniform result is
growth at most linear in the loss. No bound for the target diameter,
no regularity of the target, and no restriction on possible ties. -/
theorem improve_uniform [IsFiniteMeasure μ] (hn : 1 ≤ n) (hk : Model.body K)
    (hv : 0 < v) (hK : volume.real K = v)
    (hr : 0 < r) (hb : closedBall p r ⊆ K) (he : MeasurableSet E) (hef : volume E ≠ ⊤)
    (hy : AEMeasurable Y (volume.restrict K)) (hd : 0 ≤ δ) (hM : 0 ≤ M)
    (hμ : μ.real univ ≤ δ + M * (v + δ))
    (ht : total K E Y μ t ≤ L * δ) (hu : cost K Y u ≤ cost K Y t) :
    total K E Y μ u ≤ transfer n v r M L * δ := by
  have hg := two_costs hk.1.measure_ne_top hy u t
  rw [hK] at hg
  have hg' : v * gap u t ^ 2 ≤ 4 * (L * δ) := by
    linarith only [hg,hu,(cost_le_total K E Y μ t).trans ht]
  have hgap : gap u t ^ 2 ≤ 4 * L / v * δ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hv]
    linarith only [hg']
  have hP : μ.real univ * gap u t ^ 2 ≤ (1 + M * (4 * L + 1)) * δ := by
    have h1 := mul_le_mul_of_nonneg_left (gap_sq_le_one u t) hd
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hg' h1) hM
    linarith only [h1,h2,mul_le_mul_of_nonneg_right hμ (sq_nonneg (gap u t))]
  have hG : 0 ≤ 2 * (factor n v r)^2 + factor n v r + 1 := by
    unfold factor
    positivity
  have hi := improve (μ := μ) hn hk hr hb he hef hu
  dsimp only at hi
  rw [hK] at hi
  unfold transfer
  dsimp only
  linarith only [hi,ht,hP,mul_le_mul_of_nonneg_left hgap hG]

/-- Given only one shift with small displacement, boundary and two-sided
volume layer, recover the missing mass square at that shift. -/
theorem total_of_three (hn : 1 ≤ n) (hk : Model.body K)
    (hK : volume.real K = v) (hr : 0 < r) (hr' : r ≤ 1) (hb : closedBall p r ⊆ K)
    (he : MeasurableSet E) (hvE : volume E = volume K)
    (ht : cost K Y t + boundary K μ t + layer K E t ≤ L * δ) :
    total K E Y μ t ≤ full n v r L * δ := by
  have hm := mass_sq_le_layer hn hk hr hr' hb he hvE t
  rw [hK] at hm
  have hv : 0 ≤ v := hK ▸ measureReal_nonneg
  have h₁ : layer K E t ≤ L * δ := by
    linarith only [ht,cost_nonneg K Y t,boundary_nonneg K μ t]
  have h₂ : mass K E t ^ 2 ≤ (24 * n * v / r) * (L * δ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    rw [mul_comm _ r]
    exact hm.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  unfold total full
  linarith only [ht,h₂]

/-- Common alignment at every minimizer, with a constant fixed before
the graph, the target, the boundary measure and both translations. -/
theorem all_minimizers [IsFiniteMeasure μ] (hn : 1 ≤ n) (hk : Model.body K)
    (hv : 0 < v) (hK : volume.real K = v) (hr : 0 < r) (hr' : r ≤ 1)
    (hb : closedBall p r ⊆ K) (he : MeasurableSet E) (hvE : volume E = volume K)
    (hy : AEMeasurable Y (volume.restrict K)) (hd : 0 ≤ δ) (hM : 0 ≤ M)
    (hμ : μ.real univ ≤ δ + M * (v + δ))
    (hgood : ∃ t, cost K Y t + boundary K μ t + layer K E t ≤ L * δ)
    (u : Model.X n) (hu : ∀ z, cost K Y u ≤ cost K Y z) :
    total K E Y μ u ≤ transfer n v r M (full n v r L) * δ := by
  obtain ⟨t,ht⟩ := hgood
  exact improve_uniform hn hk hv hK hr hb he (hvE.trans_ne hk.1.measure_ne_top)
    hy hd hM hμ (total_of_three hn hk hK hr hr' hb he hvE ht) (hu t)

end Crossing.Contact.Alignment
