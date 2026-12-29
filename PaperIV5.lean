module

public import PaperIV4

@[expose] public section

/-! Paper I v5.0. Verify the conventions in the printed
statements against the actual formal endpoints. We retain the project's
chart predicates for regularity and stationarity, and expand the cost,
mass, profile, first moment, flat segment and supremum conventions. -/
open Set Filter MeasureTheory Crossing Crossing.Contact
open scoped ENNReal ContDiff
noncomputable section
namespace PaperIV5
abbrev X := Model.X
variable {n : ℕ} {v m a : ℝ} {g : X n → ℝ} {K E : Set (X n)}

def body (K : Set (X n)) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def pot (f : X n → ℝ) :=
  ConvexOn ℝ univ f ∧ ∀ c : ℝ, ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → c ≤ f x

def P (E : Set (X n)) : ENNReal := Model.perimeter E
theorem perimeter_test (E : Set (X n)) :
    P E = ⨆ Z : X n → X n, ⨆ _ : ContDiff ℝ 1 Z ∧ HasCompactSupport Z ∧ (∀ x, ‖Z x‖ ≤ 1),
      ENNReal.ofReal (∫ x in E, ∑ i : Fin n, (fderiv ℝ Z x (EuclideanSpace.single i 1)) i) := by
  simp only [P, Model.perimeter, Model.perimeterIn, Model.test, Model.divField,
    Set.subset_univ, true_and]

def energy (f : X n → ℝ) (E : Set (X n)) : EReal :=
  let c := sInf (Set.range f)
  (P E : EReal) + ((∫⁻ x in E, ENNReal.ofReal (f x - c)) : EReal) +
    ((c * (volume E).toReal : ℝ) : EReal)
def profile (f : X n → ℝ) (v : ℝ) : EReal :=
  ⨅ E : Set (X n), ⨅ _ : NullMeasurableSet E volume,
    ⨅ _ : volume E = ENNReal.ofReal v, energy f E
def plan (K E : Set (X n)) (π : Measure (X n × X n)) :=
  IsFiniteMeasure π ∧ π.map Prod.fst = volume.restrict K ∧ π.map Prod.snd = volume.restrict E
def breg (f : X n → ℝ) (K E : Set (X n)) : ENNReal :=
  ⨅ π, ⨅ _ : plan K E π, ∫⁻ z, ENNReal.ofReal
    (f z.2 - f z.1 - inner ℝ (gradient f z.1) (z.2-z.1)) ∂π
def t2 (K E : Set (X n)) : ENNReal :=
  ⨅ π, ⨅ _ : plan K E π, ∫⁻ z, ENNReal.ofReal (‖z.2-z.1‖ ^ 2) ∂π
def shifts (f : X n → ℝ) (K : Set (X n)) :=
  {u | ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, f (x + t • u) = f x}
def alpha (K E : Set (X n)) : ℝ :=
  ⨅ u : X n, (volume (symmDiff E ((fun x => x + u) '' K))).toReal
def workSet (f : X n → ℝ) (K E : Set (X n)) : Set ℝ :=
  {d | ∃ π, plan K E π ∧ d = (P E).toReal - (P K).toReal +
    ∫ z, inner ℝ (gradient f z.1) (z.2-z.1) ∂π}
def gamma (f : X n → ℝ) (K E : Set (X n)) : ℝ := sSup (workSet f K E)
def moment (E : Set (X n)) : Prop := IntegrableOn (fun x => ‖x‖) E volume

theorem moment_iff (E : Set (X n)) : moment E ↔ IntegrableOn id E volume :=
  integrable_norm_iff (f := @id (X n)) measurable_id.aestronglyMeasurable

theorem gamma_check (cg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : NullMeasurableSet E volume) (hvol : volume E = volume K) (hi : moment E) :
    IsGreatest (workSet g K E) (Model.gap g K E) ∧ gamma g K E = Model.gap g K E ∧
    ∀ π, plan K E π → Integrable (fun z => inner ℝ (gradient g z.1) (z.2-z.1)) π := by
  obtain ⟨B,hB,h,hr,hv⟩ := PaperIV4.representatives he
  obtain ⟨hint,hmax⟩ := PaperIV4.gamma_max cg hk hB (hv.trans hvol)
    (((moment_iff E).mp hi).congr_set_ae h)
  have H : IsGreatest (workSet g K B) (Model.gap g K B) := hmax
  have hc : workSet g K B = workSet g K E := by
    unfold workSet P plan
    simp only [hr, perimeter_congr_ae h]
  rw [hc, PaperIV4.gamma_congr g K h] at H
  refine ⟨H,H.csSup_eq,?_⟩
  unfold Model.coupling at hint
  rw [hr] at hint
  exact hint

theorem drops_check (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) :
    ∃ K : Set (X n), body K ∧ volume K = ENNReal.ofReal v ∧ energy g K = profile g v ∧
      dropBoundary g K ∧ IsCompact (shifts g K) ∧ Convex ℝ (shifts g K) ∧
      ∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        energy g K + (breg g K E : EReal) ≤ energy g E ∧
        (energy g E < ⊤ → (energy g K + (breg g K E : EReal) = energy g E ↔
          ∃ u, E =ᵐ[volume] ((fun x => x+u) '' K))) ∧
        (energy g E = profile g v ↔ ∃ u ∈ shifts g K, E =ᵐ[volume] ((fun x => x+u) '' K)) ∧
        (StrictConvexOn ℝ univ g → energy g E = profile g v → E =ᵐ[volume] K) := by
  obtain ⟨A,hA,ha,eq,reg,flat,allE⟩ := PaperIV4.drops hn hv hg
  have hp : Model.profile g v = profile g v := PaperIV4.profile_all hv g
  rw [← hp]
  exact ⟨A,hA,ha.1.2.2,eq.symm,reg,flat.2.2.2,flat.2.1,allE⟩

theorem minimizing_body (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) (hk : body K)
    (hvol : volume K = ENNReal.ofReal v) (heq : energy g K = profile g v) :
    Model.minimizer g v K := by
  obtain ⟨A,_,ha,_⟩ := PaperIV4.drops hn hv hg
  apply (PaperIV4.min_iff ha hk.1.measurableSet hvol).mp
  rw [PaperIV4.profile_all hv g]
  exact heq

theorem shape_check (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) (hk : body K)
    (hvol : volume K = ENNReal.ofReal v) (heq : energy g K = profile g v) :
    ∃ C : ℝ, 0 < C ∧
      (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        P E < ⊤ → moment E → C * (alpha K E)^2 ≤ gamma g K E) ∧
      (∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
        energy g K + (breg g K E : EReal) + ((C * (alpha K E)^2 : ℝ) : EReal) ≤ energy g E) ∧
      ∀ p b ε : ℝ, 0 < p → p < 2 → 0 < b → 0 < ε →
        ∃ E, body E ∧ volume E = ENNReal.ofReal v ∧ energy g E < ⊤ ∧
          0 < alpha K E ∧ alpha K E ≤ volume.real (symmDiff E K) ∧ volume.real (symmDiff E K) < ε ∧
          gamma g K E < b * Real.rpow (alpha K E) p := by
  obtain ⟨C,hC,ineq,eng,sharp⟩ := PaperIV4.shape hn hv hg hk
    (minimizing_body hn hv hg hk hvol heq)
  refine ⟨C,hC,?_,eng,?_⟩
  · intro E he hm hf hi
    rw [(gamma_check hg.1 hk.1 he (hm.trans hvol.symm) hi).2.1]
    exact ineq E he hm hf ((moment_iff E).mp hi)
  · intro p b ε hp hp2 hb hε
    obtain ⟨E,hE,ha,hi,hf,hpos,h0,h1,_,h2⟩ := sharp p b ε hp hp2 hb hε
    refine ⟨E,hE,ha.2.2,hf,hpos,h0,h1,?_⟩
    rw [(gamma_check hg.1 hk.1 ha.2.1.1.nullMeasurableSet (ha.2.2.trans hvol.symm)
      ((moment_iff E).mpr hi)).2.1]
    exact h2

def residual (g : X n → ℝ) (m : ℝ) (K : Set (X n)) (x : X n) :=
  g x - m/2 * ‖x - (volume K).toReal⁻¹ • (∫ y in K, y)‖^2

theorem subtract_eq (x y z : EReal) (ht : z ≠ ⊤) (hb : z ≠ ⊥) :
    x - z = y ↔ z + y = x := by
  rw [← EReal.coe_toReal ht hb]
  constructor
  · intro h
    rw [← h, add_comm, EReal.sub_add_cancel]
  · intro h
    rw [← h, EReal.add_sub_cancel_left]

theorem profile_finite (hmin : Model.minimizer g v K) :
    Model.profile g v ≠ ⊤ ∧ Model.profile g v ≠ ⊥ := by
  rw [minimizer_profile hmin]
  exact ⟨hmin.2.1.ne, hmin.2.2.1.ne'⟩

theorem quadratic_check (hn : 2 ≤ n) (hv : 0 < v) (hg : pot g) (hk : body K)
    (hvol : volume K = ENNReal.ofReal v) (heq : energy g K = profile g v)
    (hm : 0 < m) (hc : ConvexOn ℝ univ (residual g m K)) :
    ∀ E, NullMeasurableSet E volume → volume E = ENNReal.ofReal v →
      ((ENNReal.ofReal (m/2) * t2 K E : ENNReal) : EReal) ≤ energy g E - profile g v ∧
      (energy g E < ⊤ → (energy g E - profile g v =
        ((ENNReal.ofReal (m/2) * t2 K E : ENNReal) : EReal) ↔
          ∃ u ∈ shifts (residual g m K) K, E =ᵐ[volume] ((fun x => x+u) '' K))) := by
  have hmin := minimizing_body hn hv hg hk hvol heq
  obtain ⟨ht,hb⟩ := profile_finite hmin
  have hp : Model.profile g v = profile g v := PaperIV4.profile_all hv g
  rw [← hp]
  intro E he hvE
  obtain ⟨ineq,eq⟩ := (PaperIV4.quadratic_cost hn hv hg hk hmin hm hc).1 E he hvE
  constructor
  · rw [EReal.le_sub_iff_add_le (Or.inl hb) (Or.inl ht), add_comm]
    exact ineq
  · intro hfin
    rw [subtract_eq _ _ _ ht hb]
    exact eq hfin

/-- No initial g or K is needed in the sharpness assertion. -/
theorem sharp_check (hn : 2 ≤ n) (hv : 0 < v) (hm : 0 < m) (b : ℝ) (hb : m/2 < b) :
    ∃ (f : X n → ℝ) (A F : Set (X n)), pot f ∧ ContDiff ℝ ∞ f ∧
      (∀ x h : X n, m * ‖h‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) x h) h) ∧
      body A ∧ volume A = ENNReal.ofReal v ∧ energy f A = profile f v ∧
      NullMeasurableSet F volume ∧ volume F = ENNReal.ofReal v ∧
      energy f F - profile f v < ((ENNReal.ofReal b * t2 A F : ENNReal) : EReal) := by
  obtain ⟨f,A,F,hu,ha,hmin,hF,ineq⟩ := sharp_coefficient n hn m v b hm hv hb
  obtain ⟨ht,hbot⟩ := profile_finite hmin
  refine ⟨f,A,F,uniform_potential hu,hu.2.1,hu.2.2,ha,hmin.1.2.2,?_,
    hF.2.1.1.nullMeasurableSet,hF.2.2,?_⟩
  · exact (minimizer_profile hmin).symm.trans (PaperIV4.profile_all hv f)
  · have hp : Model.profile f v = profile f v := PaperIV4.profile_all hv f
    rw [← hp,EReal.sub_lt_iff (Or.inl hbot) (Or.inl ht),add_comm]
    exact ineq

theorem stationary_check (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, NullMeasurableSet E volume → P E < ⊤ →
      volume E = volume K → moment E →
      ∃ B : Set (X n), MeasurableSet B ∧ B =ᵐ[volume] E ∧
      ∃ T S : X n → X n, Measurable T ∧ Measurable S ∧ MapsTo T K B ∧ MapsTo S B K ∧
      (volume.restrict K).map T = volume.restrict E ∧
      (volume.restrict E).map S = volume.restrict K ∧
      (∀ᵐ x ∂volume.restrict K, S (T x) = x) ∧
      (∀ᵐ y ∂volume.restrict E, T (S y) = y) ∧
      IntegrableOn (fun x => inner ℝ (gradient g x) (T x - x)) K ∧
      (let D := (P E).toReal - (P K).toReal +
         (∫ x in K, inner ℝ (gradient g x) (T x - x))
       C * (alpha K E)^2 ≤ D ∧ D ≤ gamma g K E) := by
  obtain ⟨C,hC,f⟩ := PaperIV4.stationary_classes hn hg hc h
  refine ⟨C,hC,?_⟩
  intro E he hp hv hi
  obtain ⟨B,hB,heq,T,S,ht,hs,htm,hsm,h1,h2,h3,h4,h5,h6⟩ :=
    f E he hp hv ((moment_iff E).mp hi)
  refine ⟨B,hB,heq,T,S,ht,hs,htm,hsm,h1,h2,h3,h4,h5,?_⟩
  rw [(gamma_check hc h.1.1 he hv hi).2.1]
  exact h6.2

theorem bounded_target_check (hn : 2 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a)
    (he : NullMeasurableSet E volume) (hbd : Bornology.IsBounded E)
    (hp : P E < ⊤) (hv : volume E = volume K) :
    ∃ π, plan K E π ∧ Integrable (fun z => inner ℝ (gradient g z.1) (z.2-z.1)) π ∧
        0 ≤ (P E).toReal - (P K).toReal +
          ∫ z, inner ℝ (gradient g z.1) (z.2-z.1) ∂π := by
  let B := toMeasurable volume E ∩ closure E
  have e : B =ᵐ[volume] E := by
    have h' := ae_eq_set_inter he.toMeasurable_ae_eq
      (show closure E =ᵐ[volume] closure E from EventuallyEqSet.rfl)
    rw [Set.inter_eq_left.mpr (show E ⊆ closure E from subset_closure)] at h'
    exact h'
  have hB : MeasurableSet B :=
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  obtain ⟨π,hπ,hi,hnn⟩ := (PaperIV4.stationary hn hg hc h).1 B
    (hbd.closure.subset inter_subset_right) ⟨hB,(perimeter_congr_ae e).trans_lt hp⟩
    ((measure_congr e).trans hv)
  unfold Model.coupling at hπ
  rw [Measure.restrict_congr_set e] at hπ
  rw [perimeter_congr_ae e] at hnn
  exact ⟨π,hπ,hi,hnn⟩

#print axioms perimeter_test
#print axioms moment_iff
#print axioms gamma_check
#print axioms drops_check
#print axioms minimizing_body
#print axioms shape_check
#print axioms subtract_eq
#print axioms profile_finite
#print axioms quadratic_check
#print axioms sharp_check
#print axioms stationary_check
#print axioms bounded_target_check
end PaperIV5
end
