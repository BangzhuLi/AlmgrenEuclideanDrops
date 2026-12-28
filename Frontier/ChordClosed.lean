import Frontier.ChordData

/-! The common chord estimate for arbitrarily close inner and outer
sandwiches forces the same chord estimate on the limiting body. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


private theorem chord_variance (x y p : Model.X n) (t : ℝ) :
    t * (1-t) * ‖y-x‖ ^ 2 ≤ (1-t)*‖x-p‖^2 + t*‖y-p‖^2 := by
  have h := sq_nonneg ‖(1-t) • (x-p) + t • (y-p)‖
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at h
  rw [show y-x = (y-p)-(x-p) by abel,norm_sub_sq_real,real_inner_comm (x-p) (y-p)]
  linarith only [h]

theorem QuadraticSupport.chord_midpoint (hk : Model.body K)
    (hq : QuadraticSupport K c) (hc : 0 < c) (hx : x ∈ K) (hy : y ∈ K)
    (hu : ‖u‖ = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    c * (t * (1-t) * ‖y-x‖^2) ≤
      bodySupport K u - ((1-t)*inner ℝ u x + t*inner ℝ u y) := by
  obtain ⟨p,hp,he,hmax⟩ := bodySupport_max hk u
  have ho : Outer K p u := by
    refine ⟨hp,hu,fun z hz => ?_⟩
    rw [inner_sub_right]
    exact sub_nonpos.mpr (hmax z hz)
  have h₁ := mul_le_mul_of_nonneg_left (hq p u ho x hx) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (hq p u ho y hy) ht.1
  rw [inner_sub_right] at h₁ h₂
  rw [he]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (chord_variance x y p t) hc.le]

theorem quadratic_support_of_sandwich (hn : 1 ≤ n) (hk : Model.body K)
    (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S : Set (Model.X n), Model.body S ∧
      {x | signedSupport K x ≤ -ε} ⊆ S ∧ S ⊆ {x | signedSupport K x ≤ ε} ∧
      QuadraticSupport S c) : QuadraticSupport K c := by
  intro p u hp y hy
  have hi (x : Model.X n) (hx : x ∈ interior K) : signedSupport K x < 0 :=
    lt_of_le_of_ne ((signedSupport_nonpos_iff hn hk).mpr (interior_subset hx))
      (fun he => ((signedSupport_zero_iff hn hk).mp he).2 hx)
  have hclos : closure (interior K) = K := by
    rw [hk.2.1.closure_interior_eq_closure_of_nonempty_interior hk.2.2,hk.1.isClosed.closure_eq]
  have hmid (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      c * (t * (1-t) * ‖y-p‖^2) ≤
        bodySupport K u - ((1-t)*inner ℝ u p + t*inner ℝ u y) := by
    let F (w z : Model.X n) := c * (t * (1-t) * ‖z-w‖^2)
    let G (w z : Model.X n) := bodySupport K u - ((1-t)*inner ℝ u w + t*inner ℝ u z)
    have hlocal (w) (hw : w ∈ interior K) (z) (hz : z ∈ interior K) : F w z ≤ G w z := by
      by_contra! hbad
      obtain ⟨ε,hε,hsmall⟩ := exists_between
        (lt_min (sub_pos.mpr hbad) (lt_min (neg_pos.mpr (hi w hw)) (neg_pos.mpr (hi z hz))))
      obtain ⟨S,hs,hlo,hhi,hq⟩ := h ε hε
      obtain ⟨he,hsmall⟩ := lt_min_iff.mp hsmall
      obtain ⟨hw',hz'⟩ := lt_min_iff.mp hsmall
      have h₁ := hq.chord_midpoint hs hc (x := w) (y := z)
        (hlo (show signedSupport K w ≤ -ε by linarith only [hw']))
        (hlo (show signedSupport K z ≤ -ε by linarith only [hz'])) hp.2.1 ⟨ht.1.le,ht.2⟩
      obtain ⟨q,hq',heq,-⟩ := bodySupport_max hs u
      have h₂ := (le_signedSupport hk hp.2.1 q).trans (show signedSupport K q ≤ ε from hhi hq')
      unfold F G at he
      linarith only [he,h₁,h₂,heq]
    have he (w) (hw : w ∈ interior K) : F w y ≤ G w y := by
      have h₁ : Continuous (F w) := by unfold F; fun_prop
      have h₂ : Continuous (G w) := by unfold G; fun_prop
      have h₃ := closure_minimal (show interior K ⊆ {z | F w z ≤ G w z} from fun z hz => hlocal w hw z hz)
        (isClosed_le h₁ h₂)
      exact h₃ (show y ∈ closure (interior K) by rw [hclos]; exact hy)
    have h₁ : Continuous (fun w => F w y) := by unfold F; fun_prop
    have h₂ : Continuous (fun w => G w y) := by unfold G; fun_prop
    have h₃ := closure_minimal (show interior K ⊆ {w | F w y ≤ G w y} from fun w hw => he w hw)
      (isClosed_le h₁ h₂)
    exact h₃ (show p ∈ closure (interior K) by rw [hclos]; exact hp.1)
  have hl : Tendsto (fun t : ℝ => c * ((1-t) * ‖y-p‖^2)) (𝓝[>] 0) (𝓝 (c*‖y-p‖^2)) := by
    have hi' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hi').mul_const (‖y-p‖^2)).const_mul c
  refine le_of_tendsto hl ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  apply le_of_mul_le_mul_left _ ht.1
  rw [inner_sub_right]
  have h₁ := hmid t ht
  rw [bodySupport_outer hk hp] at h₁
  linarith only [h₁]

theorem ChordApproximation.quadratic_support (hn : 1 ≤ n) (hk : Model.body K)
    (hc : 0 < c) (h : ChordApproximation g K c M) : QuadraticSupport K c := by
  refine quadratic_support_of_sandwich hn hk hc ?_
  intro ε hε
  obtain ⟨S,_,hb,_,hlo,hhi,_,_,_,hq,_⟩ := h ε hε
  exact ⟨S,hb,hlo,hhi,hq⟩

theorem convex_min_uniform_chords_iff {v : ℝ} (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K) :
    (∃ c : ℝ, 0 < c ∧ QuadraticSupport K c) ↔
      ∃ C M : ℝ, 0 < C ∧ ChordApproximation g K C M := by
  constructor
  · rintro ⟨c,hc,hq⟩
    exact convex_min_chord_approximation hn hv hg hm hc hq
  · rintro ⟨C,M,hC,h⟩
    exact ⟨C,hC,h.quadratic_support hn hm.1 hC⟩

end Crossing.Contact
end
