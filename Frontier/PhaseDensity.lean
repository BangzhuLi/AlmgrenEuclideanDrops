import Frontier.PhaseIteration
import Frontier.PhaseLoss
import Frontier.SmallBallFlux

/-! Uniform lower volume densities in both phases at every reduced
point. The local growth scale may depend on the point and set. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E J : Set (Model.X n)} {x : Model.X n} {r : ℝ}

theorem volume_ball_power (hn : 1 ≤ n) (x : Model.X n) (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : Model.X n) 1) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [Measure.real,Measure.addHaar_ball volume x hr.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Model.X,Measure.real]

theorem phase_volume_density (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Set (Model.X n)}, Model.finitePerimeter E → volume E ≠ ⊤ →
      ∀ x ∈ reducedBoundary E, ∃ R : ℝ, 0 < R ∧
        ∀ r : ℝ, 0 < r → r < R → ∀ J ∈ ({E,Eᶜ} : Set (Set (Model.X n))),
          c * r ^ n < volume.real (J ∩ ball x r) := by
  let α := (1/2:ℝ)^n / 64
  have ha : 0 < α := by unfold α; positivity
  have ht : α < 1/2 := by
    unfold α
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)]
  let ω := volume.real (ball (0 : Model.X n) 1)
  have hw : 0 < ω := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Model.X n) zero_lt_one).ne' measure_ball_ne_top
  let C := α^n * ω / 2
  refine ⟨C * (1/4)^n,by unfold C; positivity,?_⟩
  intro E he hv x hx
  have hN := isPerimeterNormal_outerNormal hn he hv
  let μ := perimeterMeasure E
  let : IsFiniteMeasure μ := ⟨hN.localMass.total.trans_lt he.2⟩
  obtain ⟨R,hR,hg⟩ := small_ball_flux_control_of_normal hn he hN hx
  refine ⟨R,hR,?_⟩
  intro r hr hr' J hJ
  let m (s : ℝ) := volume.real (J ∩ ball x s)
  have hm : Monotone m := fun i j hij => measureReal_mono
    (fun _ hz => ⟨hz.1,ball_subset_ball hij hz.2⟩)
    (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_right))
  have hp (s) (hs : 0 < s) (hs' : s ≤ r) : 0 < m s := by
    have h₀ := half_pos hs
    have h₁ := half_lt_self hs
    have hq : 0 < μ.real (ball x (s/2)) :=
      ENNReal.toReal_pos (hx.1 _ h₀).ne' (measure_ne_top μ _)
    have hh : μ.real (ball x (s/2)) * (s-s/2) ≤ 16*m s :=
      hg _ _ h₀ h₁ (hs'.trans_lt hr') J hJ
    linarith [mul_pos hq (sub_pos.mpr h₁)]
  have hstep (s b : ℝ) (hb : 0 < b) (hbs : 2*b ≤ s) (hs : s ≤ r)
      (hh : m s ≤ C * b^n) : m (s-b) ≤ (1/2:ℝ)^n * m s := by
    have hab := mul_pos ha hb
    have hj : J = E ∨ J = Eᶜ := by simpa only [mem_insert_iff,mem_singleton_iff] using hJ
    have hsmall : m (s-b/2) ≤ volume.real (ball (0 : Model.X n) (α*b)) / 2 := by
      refine (hm (show s-b/2 ≤ s by linarith)).trans (hh.trans_eq ?_)
      rw [volume_ball_power hn _ hab,mul_pow]
      unfold C ω
      ring
    have ht' : (s-b) + α*b < s-b/2 := by nlinarith
    have htr : m (s-b) ≤ 2*(α*b)*μ.real (ball x (s-b/2)) :=
      small_phase_volume hv he hN.localMass hj hab ht' hsmall
    have hflux : μ.real (ball x (s-b/2)) * (s-(s-b/2)) ≤ 16*m s :=
      hg _ _ (by linarith) (by linarith) (hs.trans_lt hr') J hJ
    refine htr.trans ?_
    have heq : (1/2:ℝ)^n = 64*α := by unfold α; ring
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left hflux ha.le]
  have h₀ := phase_iteration hn hr hp hm hstep
  change _ < m r
  convert h₀ using 1
  rw [mul_assoc,← mul_pow]
  ring

end Crossing.Contact
end
