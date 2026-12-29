module

public import Frontier.RankTangent
public import Frontier.RankRadial
public import Frontier.RankShrink
public import Frontier.RankFluxLip

@[expose] public section

/-! One radius and one constant work for all tangent planes and steps.
The radial test is centered where the leading coefficient equals I. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  {V : T → ℝ} {F : T → T} {A : T → T →L[ℝ] T} {x : T}
  {φ q : ℝ → ℝ} {R ε l B L M : ℝ}

variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ}
  {p u : Model.X n} {r v : ℝ} {b : tangentSpace u} {P C : ℝ≥0}

theorem rank_radius {d : ℕ} (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ R : ℝ, 0 < R ∧ R ≤ r/16 ∧ R ≤ 1 ∧ R*(2*(d:ℝ)*M+B+L) ≤ 1/16 := by
  let S := 2*(d:ℝ)*M+B+L
  have hs : 0 ≤ S := by unfold S; positivity
  let R := min (r/16) (min 1 ((1/16)/(1+S)))
  have hR : 0 < R := by unfold R; positivity
  have hh : R ≤ min 1 ((1/16)/(1+S)) := min_le_right _ _
  refine ⟨R,hR,min_le_left _ _,hh.trans (min_le_left _ _),?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < 1+S)).mp (hh.trans (min_le_right _ _))
  change R*S ≤ 1/16
  linarith only [h,hR]

set_option maxHeartbeats 700000 in
theorem convex_min_rank_mean (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hr : 0 < r) (hi : InnerSpheres K r) :
    ∃ R D : ℝ, 0 < R ∧ R ≤ r/16 ∧ 0 < D ∧ RankMean K R D := by
  obtain ⟨P,hP⟩ := hg.1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hm.1.1
  obtain ⟨C,hC⟩ := graphSlopeFlux_diff_lip (Model.X n)
  let M := (C:ℝ)*(18/r)
  let B := (C:ℝ)*(4*(18/r))
  let L := (P:ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hL : 0 ≤ L := P.coe_nonneg
  obtain ⟨R,hR,hR',hunit,hsmall⟩ := rank_radius (d := n-1) hr hM hB hL
  have hc : 0 < rankMeanCost (n-1) M B L := by unfold rankMeanCost; positivity
  refine ⟨R,rankMeanCost (n-1) M B L / (R/2)^(n-1),hR,hR',by positivity,?_⟩
  intro p u ho b hb V
  have hn' : 1 ≤ n := by omega
  obtain ⟨hcont,hI,_⟩ := rankDiff_local hm.1 hr hi ho hR hR' hb
  have hdim := tangentSpace_dim ho.2.1
  have hd : 1 ≤ Module.finrank ℝ (tangentSpace u) := by rw [hdim]; omega
  rw [← hdim] at hsmall hc ⊢
  apply rank_shrink hR hc.le hcont
  intro ε hε hε'
  obtain ⟨φ,q,hK⟩ := exists_rank_kernel hd hunit hε hε'
  have hY := rank_flux_locallyLipschitz hn' hm.1 hr hi ho hR hR' hb hK
  have ha := rank_tangent_data hn' hv hg hm hr hi ho hR hR' hP hC hb
  exact rank_integrated_barrier hd hK hε hε' hunit hsmall hL hB hM hI hY ha

/-- Positive quadratic support in every dimension at least two. No
curvature modulus, differentiability of the potential, or C² graph
regularity is assumed. -/
theorem convex_min_quadratic_support (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    ∃ c : ℝ, 0 < c ∧ QuadraticSupport K c := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨r,hr,hi⟩ := convex_min_rolling hn' hv hg hm
  obtain ⟨R,D,hR,hR',hD,h⟩ := convex_min_rank_mean hn hv hg hm hr hi
  exact h.quadratic_support hn' hm.1 hr hi hR hR' hD

end Crossing.Contact
end
