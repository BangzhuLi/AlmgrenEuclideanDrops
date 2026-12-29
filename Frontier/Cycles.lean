module

public import Frontier.Alexandrov

@[expose] public section

/-! A direct bounded-target form of the classical Rockafellar construction.
Each list contains an arbitrary finite sequence of points of the relation.
Returning to the first source point tests the entire cycle. -/
open Set MeasureTheory MeasureTheory.Measure OAI.WeakMTWTransport
open scoped NNReal
noncomputable section
namespace Crossing.Cycles
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Γ : Set (X × X)} {R : ℝ≥0}

/-- The sum of the oriented gains along a path, ending at the test point x. -/
def gain (a : Γ) : List Γ → X → ℝ
  | [], x => inner ℝ a.val.2 (x - a.val.1)
  | b :: l, x => inner ℝ a.val.2 (b.val.1 - a.val.1) + gain b l x

def Cyclic (Γ : Set (X × X)) : Prop := ∀ a : Γ, ∀ l : List Γ, gain a l a.val.1 ≤ 0

private theorem gain_diff (hb : ∀ w ∈ Γ, ‖w.2‖ ≤ R) (a : Γ) (l : List Γ) (x y : X) :
    gain a l x ≤ gain a l y + R * dist x y := by
  induction l generalizing a with
  | nil =>
    have hi : inner ℝ a.val.2 (x-y) ≤ R * ‖x-y‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb _ a.property) (norm_nonneg _)))
    rw [inner_sub_right] at hi
    simp only [gain, inner_sub_right, dist_eq_norm]
    linarith
  | cons b l ih =>
    simp only [gain, add_assoc]
    exact add_le_add le_rfl (ih b)

private theorem gain_affine (a : Γ) (l : List Γ) (x y : X) (s t : ℝ) (h : s + t = 1) :
    gain a l (s • x + t • y) = s * gain a l x + t * gain a l y := by
  induction l generalizing a with
  | nil =>
    simp only [gain, inner_sub_right, inner_add_right, real_inner_smul_right]
    linarith only [congrArg (fun r : ℝ => r * inner ℝ a.val.2 a.val.1) h]
  | cons b l ih =>
    simp only [gain, ih]
    linarith only [congrArg (fun r : ℝ => r * inner ℝ a.val.2 (b.val.1 - a.val.1)) h]

private theorem gain_extend (a b : Γ) (l : List Γ) (x : X) :
    gain a (l ++ [b]) x = gain a l b.val.1 + inner ℝ b.val.2 (x - b.val.1) := by
  induction l generalizing a with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append, gain, ih, add_assoc]

/-- The supremum is finite everywhere even for a nonclosed relation. -/
theorem potential (hn : Γ.Nonempty) (hcy : Cyclic Γ) (hb : ∀ w ∈ Γ, ‖w.2‖ ≤ R) :
    ∃ f : X → ℝ, ConvexOn ℝ univ f ∧ LipschitzWith R f ∧
      ∀ w ∈ Γ, IsSubgradientOn f univ w.1 w.2 := by
  obtain ⟨w, hw⟩ := hn
  let a : Γ := ⟨w, hw⟩
  have hbd (x : X) : BddAbove (range fun l : List Γ => gain a l x) := by
    refine ⟨R * dist x a.val.1, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact (gain_diff hb a l x a.val.1).trans (add_le_of_nonpos_left (hcy a l))
  let f (x : X) := ⨆ l : List Γ, gain a l x
  have hle (l : List Γ) (x : X) : gain a l x ≤ f x := le_ciSup (hbd x) l
  refine ⟨f, ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ s t hs ht h
    refine ciSup_le fun l => ?_
    rw [gain_affine a l x y s t h]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle l x) hs)
      (mul_le_mul_of_nonneg_left (hle l y) ht)
  · apply LipschitzWith.of_le_add_mul R
    intro x y
    exact ciSup_le fun l => (gain_diff hb a l x y).trans (add_le_add (hle l y) le_rfl)
  · intro z hz x _
    let b : Γ := ⟨z, hz⟩
    apply le_sub_iff_add_le.mp
    refine ciSup_le fun l => le_sub_iff_add_le.mpr ?_
    exact (gain_extend a b l x).symm.le.trans (hle (l ++ [b]) x)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A plan concentrated on a cyclically monotone bounded-slope relation
is induced by a globally Lipschitz convex gradient on its first marginal. -/
theorem forward_of_plan (μ : Measure X) [μ.IsAddHaarMeasure] {ν σ : Measure X}
    (ha : ν ≪ μ) {π : Measure (X × X)}
    (h₁ : π.map Prod.fst = ν) (h₂ : π.map Prod.snd = σ)
    (hn : Γ.Nonempty) (hcy : Cyclic Γ) (hb : ∀ w ∈ Γ, ‖w.2‖ ≤ R)
    (hπ : ∀ᵐ w ∂π, w ∈ Γ) :
    ∃ f : X → ℝ, ConvexOn ℝ univ f ∧ LipschitzWith R f ∧
      (∀ᵐ w ∂π, gradient f w.1 = w.2) ∧ ν.map (gradient f) = σ := by
  obtain ⟨f, hc, hl, hs⟩ := potential hn hcy hb
  have hd := Crossing.Alex.differentiable_ac μ ha f hc
  rw [← h₁] at hd
  have hgraph : ∀ᵐ w ∂π, gradient f w.1 = w.2 := by
    filter_upwards [hπ, ae_of_ae_map measurable_fst.aemeasurable hd] with w hw h
    exact Crossing.Alex.gradient_eq_of_support h (hs _ hw)
  refine ⟨f, hc, hl, hgraph, ?_⟩
  rw [← h₁, Measure.map_map (Crossing.Alex.gradient_measurable f) measurable_fst]
  exact (Measure.map_congr hgraph).trans h₂

end Crossing.Cycles
