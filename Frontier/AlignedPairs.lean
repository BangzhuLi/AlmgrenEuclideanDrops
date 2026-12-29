module

public import Frontier.AlignedCost

@[expose] public section

/-! Paper I, §10.1. Approximate a prescribed diagonal pair along the
entire sequence on any prescribed full-measure graphs. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {a x : Model.X n}
  {ι : Type*} {l : Filter ι} {A : ι → Set (Model.X n)}
  {T : ι → Model.X n → Model.X n} {P : ι → Model.X n → Prop}

/-- Every product of neighborhoods of the limiting source point and
the limiting displacement meets the prescribed good pairs eventually. -/
theorem DisplacementProductLimit.eventually_pair (h : DisplacementProductLimit A T l K a)
    (hx : x ∈ interior K) (hp : ∀ j, ∀ᵐ z ∂volume.restrict (A j), P j z)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in l, ∃ z, P j z ∧ dist z x < r ∧ dist (T j z - z) a < r := by
  let U := interior K ∩ ball x r
  obtain ⟨f,hf,hf0,hfc,hf'⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x))
      (isOpen_interior.inter isOpen_ball : IsOpen U).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr ⟨hx,mem_ball_self hr⟩))
  obtain ⟨g,hg,hg0,hgc,_⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := a))
      (isOpen_ball (x := a) (ε := r)).isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr (mem_ball_self hr)))
  have hpos : 0 < ∫ z in K, f z * g a := by
    have he : g a = 1 := hg (mem_singleton a)
    simp only [he,mul_one]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      exact hf0 (show z ∈ Uᶜ from fun h' => hz (interior_subset h'.1)))]
    have hfx : f x = 1 := hf (mem_singleton x)
    exact f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc
      (fun y => (hf' y).1) (ne_of_eq_of_ne hfx one_ne_zero)
  filter_upwards [(h f g f.continuous hfc g.continuous hgc).eventually
    (lt_mem_nhds hpos)] with j hj
  by_contra! hno
  apply (ne_of_gt hj)
  apply integral_eq_zero_of_ae
  filter_upwards [hp j] with z hz
  by_cases hu : z ∈ U
  · have hb : T j z - z ∈ (ball a r)ᶜ := not_lt.mpr (hno z hz hu.2)
    have he : g (T j z - z) = 0 := hg0 hb
    simp [he]
  · have he : f z = 0 := hf0 hu
    simp [he]

/-- No further subsequence is needed, including when the chosen good
sets vary with the index. The limit in target coordinates is translated. -/
theorem DisplacementProductLimit.paired_sequence
    {S : ℕ → Set (Model.X n)} {Y : ℕ → Model.X n → Model.X n}
    {Q : ℕ → Model.X n → Prop}
    (h : DisplacementProductLimit S Y atTop K a)
    (hx : x ∈ interior K) (hv : ∀ j, 0 < volume (S j))
    (hp : ∀ j, ∀ᵐ z ∂volume.restrict (S j), Q j z) :
    ∃ z : ℕ → Model.X n, (∀ j, Q j (z j)) ∧ Tendsto z atTop (𝓝 x) ∧
      Tendsto (fun j => Y j (z j)) atTop (𝓝 (x+a)) := by
  let R := fun j => (fun t => (t, Y j t - t)) '' {t | Q j t}
  have hR (j : ℕ) : (R j).Nonempty := by
    have : NeZero (volume.restrict (S j)) :=
      ⟨fun h' => (hv j).ne' (Measure.restrict_eq_zero.mp h')⟩
    obtain ⟨z,hz⟩ := (hp j).exists
    exact ⟨_,z,hz,rfl⟩
  let d := fun j => infDist (x,a) (R j)
  have hd : Tendsto d atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ hr => Eventually.of_forall (fun _ => hr.trans_le infDist_nonneg),?_⟩
    intro r hr
    filter_upwards [h.eventually_pair hx hp hr] with j hj
    obtain ⟨z,hz,hzx,hza⟩ := hj
    apply (infDist_lt_iff (hR j)).mpr
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    rw [dist_comm,Prod.dist_eq]
    exact max_lt hzx hza
  let ε : ℕ → ℝ := fun j => 1 / ((j:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc (j : ℕ) : ∃ z, Q j z ∧ dist (z, Y j z - z) (x,a) < d j + ε j := by
    obtain ⟨_,⟨z,hz,rfl⟩,hl⟩ := (infDist_lt_iff (x := (x,a)) (hR j)).mp
      (lt_add_of_pos_right (d j) (show 0 < ε j by unfold ε; positivity))
    exact ⟨z,hz,by rwa [dist_comm]⟩
  choose z hz hl using hc
  have ht : Tendsto (fun j => (z j, Y j (z j) - z j)) atTop (𝓝 (x,a)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht' := hd.add he
    rw [zero_add] at ht'
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hl j).le) ht'
  exact ⟨z,hz,ht.fst_nhds,by simpa only [sub_add_cancel,add_comm a] using ht.snd_nhds.add ht.fst_nhds⟩

end Crossing.Contact
end