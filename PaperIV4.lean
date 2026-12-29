module

public import Crossing.Papers.EuclideanClassical
public import Crossing.Papers.EuclideanSharp
public import Crossing.Papers.EuclideanEquality
public import Crossing.Papers.EuclideanStationary
public import Frontier.ConvexFirstMoment
public import Frontier.AsymTransfer

@[expose] public section

/-! Paper I v4.0. Statements and changes of convention used in the text. -/
open Set Filter MeasureTheory Crossing Crossing.Contact
open scoped ENNReal ContDiff
noncomputable section
namespace PaperIV4
variable {n : ℕ} {v m a : ℝ} {g : Model.X n → ℝ} {K E F : Set (Model.X n)}

theorem representatives (he : NullMeasurableSet E volume) :
    ∃ B : Set (Model.X n), MeasurableSet B ∧ B =ᵐ[volume] E ∧
      volume.restrict B = volume.restrict E ∧ volume B = volume E :=
  ⟨toMeasurable volume E, measurableSet_toMeasurable _ _, he.toMeasurable_ae_eq,
   Measure.restrict_congr_set he.toMeasurable_ae_eq, measure_congr he.toMeasurable_ae_eq⟩

theorem alpha_congr (K : Set (Model.X n)) (h : E =ᵐ[volume] F) :
    Model.asymmetry K E = Model.asymmetry K F := by
  unfold Model.asymmetry
  apply iInf_congr
  intro t
  rw [measure_congr (ae_eq_set_symmDiff h
    (show ((fun x => x + t) '' K) =ᵐ[volume] ((fun x => x + t) '' K) from EventuallyEqSet.rfl))]

theorem zero_shift (K E : Set (Model.X n)) :
    Model.asymmetry K E ≤ volume.real (symmDiff E K) := by
  simpa using asymmetry_le_shift K E 0

theorem gamma_congr (g : Model.X n → ℝ) (K : Set (Model.X n)) (h : E =ᵐ[volume] F) :
    Model.gap g K E = Model.gap g K F := by
  unfold Model.gap Model.correlation Model.coupling
  simp only [perimeter_congr_ae h, Measure.restrict_congr_set h]

theorem translate_congr (K : Set (Model.X n)) (h : E =ᵐ[volume] F) :
    Model.translate K E ↔ Model.translate K F := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,h.symm.trans ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,h.trans ht⟩

theorem gamma_max (hc : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hm : volume E = volume K) (hi : IntegrableOn id E) :
    (∀ π, Model.coupling K E π → Integrable (Model.linearCost g) π) ∧
    IsGreatest {d : ℝ | ∃ π, Model.coupling K E π ∧
        d = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          ∫ z, Model.linearCost g z ∂π} (Model.gap g K E) := by
  obtain ⟨π,hπ,_,hw⟩ := gap_attained_first_moment hc hk he hm hi
  refine ⟨fun _ hp => (coupling_linear_identity hc hk he hi hp).1,⟨π,hπ,hw⟩,?_⟩
  rintro d ⟨ρ,hρ,rfl⟩
  exact (gap_le_iff_forall_couplings hc hk he hm hi).mp le_rfl ρ hρ

theorem profile_all (hv : 0 < v) (g : Model.X n → ℝ) :
    Model.profile g v =
      ⨅ E : Set (Model.X n), ⨅ _ : NullMeasurableSet E volume,
        ⨅ _ : volume E = ENNReal.ofReal v, Model.energy g E := by
  unfold Model.profile
  refine le_antisymm (le_iInf fun E => le_iInf fun he => le_iInf fun hvol => ?_) ?_
  · by_cases ht : Model.energy g E = ⊤
    · rw [ht]; exact le_top
    obtain ⟨B,hB,h,_,hb⟩ := representatives he
    rw [← energy_congr_ae g h]
    exact iInf₂_le B (show Model.adm v B from ⟨hv,⟨hB,(perimeter_congr_ae h).trans_lt
      (perimeter_lt_top_of_energy_lt_top (lt_top_iff_ne_top.mpr ht))⟩,hb.trans hvol⟩)
  · exact le_iInf₂ fun E h => iInf_le_of_le E (iInf_le_of_le h.2.1.1.nullMeasurableSet
      (iInf_le _ h.2.2))

theorem min_iff (hk : Model.minimizer g v K) (he : MeasurableSet E)
    (hvol : volume E = ENNReal.ofReal v) :
    Model.energy g E = Model.profile g v ↔ Model.minimizer g v E := by
  refine ⟨fun h => ?_, fun h => (minimizer_profile h).symm⟩
  have eq := h.trans (minimizer_profile hk)
  have ht := eq.trans_lt hk.2.1
  exact ⟨⟨hk.1.1,⟨he,perimeter_lt_top_of_energy_lt_top ht⟩,hvol⟩,ht,
    hk.2.2.1.trans_eq eq.symm,fun _ hF => eq.trans_le (hk.2.2.2 _ hF)⟩

/-- Theorem 1.1. All competitors, including sets of infinite perimeter. -/
theorem drops (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) :
    ∃ K : Set (Model.X n), Model.body K ∧ Model.minimizer g v K ∧
      Model.profile g v = Model.energy g K ∧ dropBoundary g K ∧
      (0 ∈ flatTranslations g K ∧ Convex ℝ (flatTranslations g K) ∧
        IsClosed (flatTranslations g K) ∧ IsCompact (flatTranslations g K)) ∧
      ∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        Model.energy g K + (Model.bregman g K E : EReal) ≤ Model.energy g E ∧
        (Model.energy g E < ⊤ → (Model.energy g K + (Model.bregman g K E : EReal) =
          Model.energy g E ↔ Model.translate K E)) ∧
        (Model.energy g E = Model.profile g v ↔
          ∃ t ∈ flatTranslations g K, E =ᵐ[volume] ((fun x => x+t) '' K)) ∧
        (StrictConvexOn ℝ univ g → Model.energy g E = Model.profile g v → E =ᵐ[volume] K) := by
  obtain ⟨S,hS,hmin,hval,comp,flat,strict,reg⟩ := Papers.EuclideanDrops.drops hn hv hg
  refine ⟨S,hS,hmin,hval,reg,flat,?_⟩
  intro E he hvol
  obtain ⟨B,hB,h,_,hb⟩ := representatives he
  have hve := hb.trans hvol
  obtain ⟨ineq,eq,cl⟩ := comp B hB hve
  rw [← energy_congr_ae g h, ← bregman_target_congr_ae g S h, ← translate_congr S h]
  refine ⟨ineq,eq,?_,fun hs h0 => h.symm.trans (strict hs B ((min_iff hmin hB hve).mp h0))⟩
  rw [min_iff hmin hB hve,cl]
  constructor
  · rintro ⟨t,ht,hE⟩
    exact ⟨t,ht,h.symm.trans hE⟩
  · rintro ⟨t,ht,hE⟩
    exact ⟨t,ht,h.trans hE⟩

/-- Theorem 1.2. The same constant works in both estimates, for each minimizer.
The witness for sharpness is a body and works for both deficits. -/
theorem shape (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K) :
    ∃ C : ℝ, 0 < C ∧
      (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        Model.perimeter E < ⊤ → IntegrableOn id E volume →
          C * (Model.asymmetry K E)^2 ≤ Model.gap g K E) ∧
      (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
          Model.energy g K + (Model.bregman g K E : EReal) +
            ((C * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ∧
      ∀ p b ε : ℝ, 0 < p → p < 2 → 0 < b → 0 < ε →
        ∃ E, Model.body E ∧ Model.adm v E ∧ IntegrableOn id E volume ∧
          Model.energy g E < ⊤ ∧ 0 < Model.asymmetry K E ∧
          Model.asymmetry K E ≤ volume.real (symmDiff E K) ∧ volume.real (symmDiff E K) < ε ∧
          Model.energy g E < Model.energy g K + (Model.bregman g K E : EReal) +
            ((b * Real.rpow (Model.asymmetry K E) p : ℝ) : EReal) ∧
          Model.gap g K E < b * Real.rpow (Model.asymmetry K E) p := by
  obtain ⟨C,hC,hgap,henergy,hsharp⟩ := Papers.EuclideanDrops.shape hn hv hg hk hm
  refine ⟨C,hC,?_,?_,?_⟩
  · intro E he hvol hf hi
    obtain ⟨B,hB,h,_,hb⟩ := representatives he
    rw [← alpha_congr K h, ← gamma_congr g K h]
    exact hgap B ⟨hv,⟨hB,(perimeter_congr_ae h).trans_lt hf⟩,hb.trans hvol⟩ (hi.congr_set_ae h)
  · intro E he hvol
    obtain ⟨B,hB,h,_,hb⟩ := representatives he
    rw [← energy_congr_ae g h, ← bregman_target_congr_ae g K h, ← alpha_congr K h]
    exact henergy B hB (hb.trans hvol)
  · intro p b ε hp hp2 hb hε
    obtain ⟨E,hE,ha,hd,hi,hf,hpos,he,hg'⟩ := hsharp p b ε hp hp2 hb hε
    exact ⟨E,hE,ha,hi,hf,hpos,zero_shift K E,hd,he,hg'⟩

/-- Theorem 1.3. Convex residual, exact equality locus and uniform sharpness. -/
theorem quadratic_cost (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hk : Model.body K) (hK : Model.minimizer g v K)
    (hm : 0 < m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
      Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
        ≤ Model.energy g E ∧
      (Model.energy g E < ⊤ →
        (Model.profile g v + ((ENNReal.ofReal (m/2) * Model.squareCost K E : ℝ≥0∞) : EReal)
          = Model.energy g E ↔
        ∃ t ∈ flatTranslations (modulusResidual g m (Model.center K)) K,
          E =ᵐ[volume] ((fun z => z+t) '' K)))) ∧
    (∀ b : ℝ, m / 2 < b →
      ∃ (f : Model.X n → ℝ) (A F : Set (Model.X n)), Model.uniform f m ∧
        Model.body A ∧ Model.minimizer f v A ∧ Model.adm v F ∧
        Model.energy f F <
          Model.profile f v + ((ENNReal.ofReal b * Model.squareCost A F : ℝ≥0∞) : EReal)) := by
  obtain ⟨hcost,sharp⟩ := Papers.EuclideanDrops.quadratic_cost hn hv hg hk hK hm hc
  refine ⟨?_,sharp⟩
  intro E he hvol
  obtain ⟨B,hB,h,_,hb⟩ := representatives he
  obtain ⟨ineq,eq⟩ := hcost B hB (hb.trans hvol)
  rw [← energy_congr_ae g h, ← squareCost_target_congr_ae h K]
  refine ⟨ineq,?_⟩
  intro ht
  rw [eq ht]
  constructor
  · rintro ⟨t,ht',hE⟩
    exact ⟨t,ht',h.symm.trans hE⟩
  · rintro ⟨t,ht',hE⟩
    exact ⟨t,ht',h.trans hE⟩

/-- Theorem 1.4. Both bounds concern the very same map on Borel representatives. -/
theorem stationary (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    (∀ E, Bornology.IsBounded E → Model.finitePerimeter E → volume E = volume K →
      ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
        0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
          (∫ z, Model.linearCost g z ∂π)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ E, Model.finitePerimeter E → volume E = volume K →
      IntegrableOn id E → C * (Model.asymmetry K E)^2 ≤ Model.gap g K E ∧
      ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      MapsTo T K E ∧ MapsTo S E K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      IntegrableOn (fun x => inner ℝ (gradient g x) (T x - x)) K ∧
      (let D := (Model.perimeter E).toReal - (Model.perimeter K).toReal +
         (∫ x in K, inner ℝ (gradient g x) (T x - x))
       0 ≤ D ∧ C * (Model.asymmetry K E)^2 ≤ D ∧ D ≤ Model.gap g K E) :=
  Papers.EuclideanDrops.stationary hn hg hc h


/-- The same transport on an arbitrary completed-measurable target. The
pointwise range conditions hold on the chosen Borel representative B.
Both measure identities and the inverse law use the original E. -/
theorem stationary_classes (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, NullMeasurableSet E volume → Model.perimeter E < ⊤ →
      volume E = volume K → IntegrableOn id E →
      ∃ B : Set (Model.X n), MeasurableSet B ∧ B =ᵐ[volume] E ∧
      ∃ T S : Model.X n → Model.X n, Measurable T ∧ Measurable S ∧
      MapsTo T K B ∧ MapsTo S B K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      IntegrableOn (fun x => inner ℝ (gradient g x) (T x - x)) K ∧
      (let D := (Model.perimeter E).toReal - (Model.perimeter K).toReal +
         (∫ x in K, inner ℝ (gradient g x) (T x - x))
       0 ≤ D ∧ C * (Model.asymmetry K E)^2 ≤ D ∧ D ≤ Model.gap g K E) := by
  obtain ⟨C,hC,work⟩ := (stationary hn hg hc h).2
  refine ⟨C,hC,?_⟩
  intro E he hf hv hi
  obtain ⟨B,hB,heq,hr,hm⟩ := representatives he
  obtain ⟨_,T,S,hT,hS,ht,hs,h1,h2,h3,h4,h5,h6⟩ := work B
    ⟨hB,(perimeter_congr_ae heq).trans_lt hf⟩ (hm.trans hv) (hi.congr_set_ae heq)
  refine ⟨B,hB,heq,T,S,hT,hS,ht,hs,h1.trans hr,?_,h3,?_,h5,?_⟩
  · rw [← hr]; exact h2
  · rw [← hr]; exact h4
  · rw [← perimeter_congr_ae heq, ← alpha_congr K heq, ← gamma_congr g K heq]
    exact h6

end PaperIV4
end
