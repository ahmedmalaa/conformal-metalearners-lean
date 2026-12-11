module

public import Mathlib

@[expose] public section

/-! Milestone 1: pointwise proofs. Source: Alaa, Ahmad, van der Laan,
 arXiv:2308.14895v2, Table 1, Lemma A2 and Appendix A.4. -/
namespace ConformalMeta

/-- Individual treatment effect. -/
def ite (y0 y1 : ℝ) : ℝ := y1 - y0

/-- Treated branch of inverse propensity weighting. -/
noncomputable def ipwT (p y1 : ℝ) : ℝ := y1 / p
/-- Control branch of inverse propensity weighting. -/
noncomputable def ipwC (p y0 : ℝ) : ℝ := -y0 / (1 - p)
/-- Treated branch of the doubly robust pseudo-outcome. -/
noncomputable def drT (p y1 m0 m1 : ℝ) : ℝ := (y1 - m1) / p + (m1 - m0)
/-- Control branch of the doubly robust pseudo-outcome. -/
noncomputable def drC (p y0 m0 m1 : ℝ) : ℝ := -(y0 - m0) / (1 - p) + (m1 - m0)
/-- Treated branch of the X-learner. -/
def xT (y1 m0 : ℝ) : ℝ := y1 - m0
/-- Control branch of the X-learner. -/
def xC (y0 m1 : ℝ) : ℝ := m1 - y0

/-- Equation A.24 for IPW. -/
theorem ipw_mix (p y0 y1 : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    p * ipwT p y1 + (1 - p) * ipwC p y0 = ite y0 y1 := by
  have h0 : p ≠ 0 := ne_of_gt hp
  have h1 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  unfold ipwT ipwC ite
  field_simp [h0, h1]; ring

/-- Equation A.24 for DR, without assuming accurate nuisance estimates. -/
theorem dr_mix (p y0 y1 m0 m1 : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    p * drT p y1 m0 m1 + (1 - p) * drC p y0 m0 m1 = ite y0 y1 := by
  have h0 : p ≠ 0 := ne_of_gt hp
  have h1 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  unfold drT drC ite
  field_simp [h0, h1]; ring

/-- Two-point Jensen with a shifted absolute value. Pointwise core of A2
and the quantile-regression extension. -/
theorem shifted_abs_mix (u : ℝ → ℝ) (hu : Monotone u)
    (hc : ConvexOn ℝ Set.univ u) (p a b c : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    u (c + |p * a + (1-p) * b|) ≤
      p * u (c + |a|) + (1-p) * u (c + |b|) := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have ht : |p*a + (1-p)*b| ≤ p*|a| + (1-p)*|b| := by
    calc
      |p*a + (1-p)*b| ≤ |p*a| + |(1-p)*b| := abs_add_le _ _
      _ = p*|a| + (1-p)*|b| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  have hj := hc.2 (Set.mem_univ (c + |a|)) (Set.mem_univ (c + |b|))
    hp hq (show p + (1-p) = 1 by ring)
  simp only [smul_eq_mul] at hj
  calc
    u (c + |p*a + (1-p)*b|) ≤ u (c + (p*|a| + (1-p)*|b|)) :=
      hu (by linarith only [ht])
    _ = u (p*(c + |a|) + (1-p)*(c + |b|)) := by congr 1 <;> ring
    _ ≤ _ := hj

/-- Shared deterministic score inequality. The two branches must average
 to the true ITE; integrating this inequality remains a separate task. -/
theorem residual_mix (u : ℝ → ℝ) (hu : Monotone u)
    (hc : ConvexOn ℝ Set.univ u) (p t a b d : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : p*a + (1-p)*b = d) :
    u |t-d| ≤ p*u |t-a| + (1-p)*u |t-b| := by
  have he : p*(t-a) + (1-p)*(t-b) = t-d := by
    calc
      p*(t-a) + (1-p)*(t-b) = t - (p*a + (1-p)*b) := by ring
      _ = t-d := by rw [h]
  have hj := shifted_abs_mix u hu hc p (t-a) (t-b) 0 hp hp1
  rw [he] at hj
  simpa only [zero_add] using hj

/-- Pointwise kernel for Theorem 2(ii), IPW case. -/
theorem ipw_pointwise (u : ℝ → ℝ) (hu : Monotone u)
    (hc : ConvexOn ℝ Set.univ u) (p t y0 y1 : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    u |t-ite y0 y1| ≤ p*u |t-ipwT p y1| + (1-p)*u |t-ipwC p y0| :=
  residual_mix u hu hc p t (ipwT p y1) (ipwC p y0) (ite y0 y1)
    hp.le hp1.le (ipw_mix p y0 y1 hp hp1)

/-- Pointwise kernel for Theorem 2(ii), DR case. -/
theorem dr_pointwise (u : ℝ → ℝ) (hu : Monotone u)
    (hc : ConvexOn ℝ Set.univ u) (p t y0 y1 m0 m1 : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    u |t-ite y0 y1| ≤ p*u |t-drT p y1 m0 m1| + (1-p)*u |t-drC p y0 m0 m1| :=
  residual_mix u hu hc p t (drT p y1 m0 m1) (drC p y0 m0 m1) (ite y0 y1)
    hp.le hp1.le (dr_mix p y0 y1 m0 m1 hp hp1)

/-- Signed residual: the concave utility inequality goes in reverse. -/
theorem signed_mix (u : ℝ → ℝ) (hc : ConcaveOn ℝ Set.univ u)
    (p t a b d : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (h : p*a + (1-p)*b = d) :
    p*u (t-a) + (1-p)*u (t-b) ≤ u (t-d) := by
  have he : p*(t-a) + (1-p)*(t-b) = t-d := by
    calc
      p*(t-a) + (1-p)*(t-b) = t - (p*a + (1-p)*b) := by ring
      _ = t-d := by rw [h]
  have hj := hc.2 (Set.mem_univ (t-a)) (Set.mem_univ (t-b))
    hp (sub_nonneg.mpr hp1) (show p+(1-p)=1 by ring)
  simp only [smul_eq_mul] at hj
  rw [he] at hj
  exact hj

/-- A constant-outcome X-learner example with smaller scores than oracle. -/
theorem x_under_example :
    |(0:ℝ)-xT 1 1| < |(0:ℝ)-ite 0 1| ∧
    |(0:ℝ)-xC 0 0| < |(0:ℝ)-ite 0 1| := by
  norm_num [xT, xC, ite]

/-- A constant-outcome X-learner example with larger scores than oracle. -/
theorem x_over_example :
    |(0:ℝ)-xT 0 1| > |(0:ℝ)-ite 0 0| ∧
    |(0:ℝ)-xC 0 1| > |(0:ℝ)-ite 0 0| := by
  norm_num [xT, xC, ite]

end ConformalMeta

-- Inspect the proof dependencies after elaboration.
#print axioms ConformalMeta.ipw_mix
#print axioms ConformalMeta.dr_mix
#print axioms ConformalMeta.ipw_pointwise
#print axioms ConformalMeta.dr_pointwise
#print axioms ConformalMeta.shifted_abs_mix
#print axioms ConformalMeta.residual_mix
#print axioms ConformalMeta.signed_mix
#print axioms ConformalMeta.x_under_example
#print axioms ConformalMeta.x_over_example

/-! Milestone 2: expectation-level dominance for binary treatment assignment.
The binary assignment law is an explicit hypothesis at this stage. Its
connection to conditional independence in Section 2.1 remains to be proved.
Only finite (Bochner-integrable) utility expectations are considered here. -/

namespace ConformalMeta

open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Select the treated or control branch on the joint latent-state / treatment space. -/
def binarySelect (f g : Ω → ℝ) (z : Ω × Bool) : ℝ :=
  if z.2 = true then f z.1 else g z.1

/-- Applying a utility after branch selection equals selecting the transformed branch. -/
theorem utility_binarySelect (u : ℝ → ℝ) (f g : Ω → ℝ) (z : Ω × Bool) :
    u (binarySelect f g z) = binarySelect (fun x => u (f x)) (fun x => u (g x)) z := by
  unfold binarySelect
  split_ifs <;> rfl

/-- An integral formulation of the binary assignment law, with the latent state
containing covariates and both potential outcomes, but not treatment itself.
The joint measure is on the latent state and treatment, the marginal measure
on the latent state. A later module must derive this law from the causal model.
The law is independent of the choice of score or utility function. -/
def BinaryAssignmentLaw (μ : Measure Ω) (ν : Measure (Ω × Bool))
    (p : Ω → ℝ) : Prop :=
  ∀ (f g : Ω → ℝ), Measurable f → Measurable g →
    Integrable (fun x => p x * f x + (1 - p x) * g x) μ →
    Integrable (binarySelect f g) ν →
    (∫ z, binarySelect f g z ∂ν) =
      ∫ x, (p x * f x + (1 - p x) * g x) ∂μ

/-- A generic integration step. No convexity or causal assumptions are hidden
in this lemma: the pointwise inequality is supplied by its caller. -/
theorem expected_score_dominance
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p oracle f g : Ω → ℝ)
    (hLaw : BinaryAssignmentLaw μ ν p)
    (hf : Measurable f) (hg : Measurable g)
    (hOracle : Integrable oracle μ)
    (hMix : Integrable (fun x => p x * f x + (1 - p x) * g x) μ)
    (hObs : Integrable (binarySelect f g) ν)
    (hPoint : ∀ᵐ x ∂μ, oracle x ≤ p x * f x + (1 - p x) * g x) :
    (∫ x, oracle x ∂μ) ≤ ∫ z, binarySelect f g z ∂ν := by
  calc
    (∫ x, oracle x ∂μ) ≤ ∫ x, (p x * f x + (1 - p x) * g x) ∂μ :=
      integral_mono_ae hOracle hMix hPoint
    _ = ∫ z, binarySelect f g z ∂ν := (hLaw f g hf hg hMix hObs).symm

/-- IPW expectation inequality for any nondecreasing convex utility with
finite expectations, under the explicit binary assignment law. -/
theorem ipw_expected_dominance
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p t y0 y1 : Ω → ℝ)
    (u : ℝ → ℝ) (hu : Monotone u) (hc : ConvexOn ℝ Set.univ u)
    (hLaw : BinaryAssignmentLaw μ ν p)
    (hp : ∀ᵐ x ∂μ, 0 < p x ∧ p x < 1)
    (hf : Measurable (fun x => u |t x - ipwT (p x) (y1 x)|))
    (hg : Measurable (fun x => u |t x - ipwC (p x) (y0 x)|))
    (hOracle : Integrable (fun x => u |t x - ite (y0 x) (y1 x)|) μ)
    (hMix : Integrable (fun x =>
      p x * u |t x - ipwT (p x) (y1 x)| +
      (1 - p x) * u |t x - ipwC (p x) (y0 x)|) μ)
    (hObs : Integrable (binarySelect
      (fun x => u |t x - ipwT (p x) (y1 x)|)
      (fun x => u |t x - ipwC (p x) (y0 x)|)) ν) :
    (∫ x, u |t x - ite (y0 x) (y1 x)| ∂μ) ≤
      ∫ z, binarySelect
        (fun x => u |t x - ipwT (p x) (y1 x)|)
        (fun x => u |t x - ipwC (p x) (y0 x)|) z ∂ν := by
  apply expected_score_dominance μ ν p _ _ _ hLaw hf hg hOracle hMix hObs
  filter_upwards [hp] with x hx
  exact ipw_pointwise u hu hc (p x) (t x) (y0 x) (y1 x) hx.1 hx.2

/-- DR expectation inequality; no accuracy assumption on the nuisance estimates. -/
theorem dr_expected_dominance
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p t y0 y1 m0 m1 : Ω → ℝ)
    (u : ℝ → ℝ) (hu : Monotone u) (hc : ConvexOn ℝ Set.univ u)
    (hLaw : BinaryAssignmentLaw μ ν p)
    (hp : ∀ᵐ x ∂μ, 0 < p x ∧ p x < 1)
    (hf : Measurable (fun x => u |t x - drT (p x) (y1 x) (m0 x) (m1 x)|))
    (hg : Measurable (fun x => u |t x - drC (p x) (y0 x) (m0 x) (m1 x)|))
    (hOracle : Integrable (fun x => u |t x - ite (y0 x) (y1 x)|) μ)
    (hMix : Integrable (fun x =>
      p x * u |t x - drT (p x) (y1 x) (m0 x) (m1 x)| +
      (1 - p x) * u |t x - drC (p x) (y0 x) (m0 x) (m1 x)|) μ)
    (hObs : Integrable (binarySelect
      (fun x => u |t x - drT (p x) (y1 x) (m0 x) (m1 x)|)
      (fun x => u |t x - drC (p x) (y0 x) (m0 x) (m1 x)|)) ν) :
    (∫ x, u |t x - ite (y0 x) (y1 x)| ∂μ) ≤
      ∫ z, binarySelect
        (fun x => u |t x - drT (p x) (y1 x) (m0 x) (m1 x)|)
        (fun x => u |t x - drC (p x) (y0 x) (m0 x) (m1 x)|) z ∂ν := by
  apply expected_score_dominance μ ν p _ _ _ hLaw hf hg hOracle hMix hObs
  filter_upwards [hp] with x hx
  exact dr_pointwise u hu hc (p x) (t x) (y0 x) (y1 x) (m0 x) (m1 x) hx.1 hx.2

end ConformalMeta

#print axioms ConformalMeta.utility_binarySelect
#print axioms ConformalMeta.expected_score_dominance
#print axioms ConformalMeta.ipw_expected_dominance
#print axioms ConformalMeta.dr_expected_dominance

/-! Milestone 3: derive BinaryAssignmentLaw from a Bernoulli joint measure.
The factorization of the joint measure is the distributional assignment
model used here. Its derivation from Mathlib conditional independence
remains a separate proof obligation. -/
namespace ConformalMeta

open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint law obtained by assigning treatment with probability p(x)
conditional on latent state x. The bounds on p are required in the theorem. -/
noncomputable def bernoulliJoint (μ : Measure Ω) (p : Ω → ℝ) :
    Measure (Ω × Bool) :=
  Measure.map (fun x => (x, true)) (μ.withDensity (fun x => ENNReal.ofReal (p x))) +
  Measure.map (fun x => (x, false)) (μ.withDensity (fun x => ENNReal.ofReal (1 - p x)))

/-- Branch selection is measurable whenever both branches are measurable. -/
theorem measurable_binarySelect (f g : Ω → ℝ) (hf : Measurable f)
    (hg : Measurable g) : Measurable (binarySelect f g) := by
  unfold binarySelect
  apply Measurable.ite
  · change MeasurableSet (Prod.snd ⁻¹' ({true} : Set Bool))
    exact measurable_snd (measurableSet_singleton true)
  · exact hf.comp measurable_fst
  · exact hg.comp measurable_fst

/-- A Bernoulli joint measure satisfies the integral assignment law. In
particular, integrability of the selected branch implies integrability of
each propensity-weighted branch. No expectation identity is assumed. -/
theorem binaryAssignmentLaw_of_bernoulliJoint
    (μ : Measure Ω) (p : Ω → ℝ) (hp : Measurable p)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) :
    BinaryAssignmentLaw μ (bernoulliJoint μ p) p := by
  intro f g hf hg _hMix hObs
  let dT := fun x : Ω => ENNReal.ofReal (p x)
  let dC := fun x : Ω => ENNReal.ofReal (1 - p x)
  let μT := μ.withDensity dT
  let μC := μ.withDensity dC
  let eT : Ω → Ω × Bool := fun x => (x, true)
  let eC : Ω → Ω × Bool := fun x => (x, false)
  have hdT : Measurable dT := by
    exact hp.ennreal_ofReal
  have hdC : Measurable dC := by
    exact (measurable_const.sub hp).ennreal_ofReal
  have heT : Measurable eT := measurable_id.prodMk measurable_const
  have heC : Measurable eC := measurable_id.prodMk measurable_const
  have hdTfin : ∀ᵐ x ∂μ, dT x < ⊤ := by
    exact Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  have hdCfin : ∀ᵐ x ∂μ, dC x < ⊤ := by
    exact Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  have hdTreal : ∀ x, (dT x).toReal = p x := fun x => ENNReal.toReal_ofReal (h0 x)
  have hdCreal : ∀ x, (dC x).toReal = 1 - p x :=
    fun x => ENNReal.toReal_ofReal (sub_nonneg.mpr (h1 x))
  have hSelect : Measurable (binarySelect f g) := measurable_binarySelect f g hf hg
  change Integrable (binarySelect f g) (Measure.map eT μT + Measure.map eC μC) at hObs
  have hiT := hObs.left_of_add_measure
  have hiC := hObs.right_of_add_measure
  have hcompT : (binarySelect f g) ∘ eT = f := by
    funext x
    simp [binarySelect, eT]
  have hcompC : (binarySelect f g) ∘ eC = g := by
    funext x
    simp [binarySelect, eC]
  have hfi : Integrable f μT := by
    have h := (integrable_map_measure hSelect.aestronglyMeasurable heT.aemeasurable).mp hiT
    rwa [hcompT] at h
  have hgi : Integrable g μC := by
    have h := (integrable_map_measure hSelect.aestronglyMeasurable heC.aemeasurable).mp hiC
    rwa [hcompC] at h
  have hfWeighted : Integrable (fun x => p x * f x) μ := by
    have h := (integrable_withDensity_iff_integrable_smul' hdT hdTfin).mp hfi
    simpa only [hdTreal, smul_eq_mul] using h
  have hgWeighted : Integrable (fun x => (1 - p x) * g x) μ := by
    have h := (integrable_withDensity_iff_integrable_smul' hdC hdCfin).mp hgi
    simpa only [hdCreal, smul_eq_mul] using h
  have hIntT : (∫ z, binarySelect f g z ∂(Measure.map eT μT)) = ∫ x, f x ∂μT := by
    rw [integral_map heT.aemeasurable hSelect.aestronglyMeasurable] <;>
      simp [binarySelect, eT]
  have hIntC : (∫ z, binarySelect f g z ∂(Measure.map eC μC)) = ∫ x, g x ∂μC := by
    rw [integral_map heC.aemeasurable hSelect.aestronglyMeasurable] <;>
      simp [binarySelect, eC]
  have hWeightT : (∫ x, f x ∂μT) = ∫ x, p x * f x ∂μ := by
    simpa only [hdTreal, smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul hdT hdTfin f)
  have hWeightC : (∫ x, g x ∂μC) = ∫ x, (1 - p x) * g x ∂μ := by
    simpa only [hdCreal, smul_eq_mul] using
      (integral_withDensity_eq_integral_toReal_smul hdC hdCfin g)
  change (∫ z, binarySelect f g z ∂(Measure.map eT μT + Measure.map eC μC)) = _
  rw [integral_add_measure hiT hiC, hIntT, hIntC, hWeightT, hWeightC,
    integral_add hfWeighted hgWeighted]

/-- An observed joint law that has the Bernoulli factorization satisfies the
assignment law used in the IPW and DR dominance theorems. -/
theorem binaryAssignmentLaw_of_joint_eq
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p : Ω → ℝ)
    (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (hJoint : ν = bernoulliJoint μ p) : BinaryAssignmentLaw μ ν p := by
  rw [hJoint]
  exact binaryAssignmentLaw_of_bernoulliJoint μ p hp h0 h1

end ConformalMeta

#print axioms ConformalMeta.measurable_binarySelect
#print axioms ConformalMeta.binaryAssignmentLaw_of_bernoulliJoint
#print axioms ConformalMeta.binaryAssignmentLaw_of_joint_eq

/-! Milestone 4: conditional independence in Mathlib.
The first lemma derives a conditional event identity from CondIndepFun.
The second lemma turns it into an integral identity on every event in the
covariate sigma algebra. Together these give the rectangle identity needed
for the Bernoulli factorization. Extending from rectangles to the full joint
measure and discharging the explicit integrability hypotheses remain future
proof obligations. -/
namespace ConformalMeta

open MeasureTheory ProbabilityTheory Filter

/-- Conditional independence of potential outcomes and treatment implies
factorization for each outcome event and treatment event. Here p is the
conditional probability of the specified treatment event given m. -/
theorem condIndep_treatment_event
    {S A B : Type*} {m mS : MeasurableSpace S} [StandardBorelSpace S]
    [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure S} [IsFiniteMeasure P] {hm : m ≤ mS}
    {Y : S → A} {W : S → B}
    (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun m hm Y W P)
    (a : Set A) (b : Set B) (ha : MeasurableSet a) (hb : MeasurableSet b)
    (p : S → ℝ)
    (hProp : P[(W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) | m] =ᵐ[P] p) :
    P[(Y ⁻¹' a ∩ W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) | m] =ᵐ[P]
      fun s => p s * P[(Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ)) | m] s := by
  have h := (condIndepFun_iff_condExp_inter_preimage_eq_mul hY hW).mp hInd a b ha hb
  filter_upwards [h, hProp] with s hs ht
  rw [hs, ht, mul_comm]

/-- Pull a propensity (measurable with respect to the covariate sigma
algebra) out of a conditional expectation and integrate on a covariate event. -/
theorem weighted_condExp_setIntegral
    {S : Type*} {m mS : MeasurableSpace S}
    {P : Measure S} (hm : m ≤ mS) [SigmaFinite (P.trim hm)]
    (p f : S → ℝ) (hp : StronglyMeasurable[m] p)
    (hf : Integrable f P) (hpf : Integrable (p * f) P)
    (c : Set S) (hc : MeasurableSet[m] c) :
    (∫ s in c, p s * P[f | m] s ∂P) = ∫ s in c, p s * f s ∂P := by
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := m) hp hpf hf
  calc
    (∫ s in c, p s * P[f | m] s ∂P) = ∫ s in c, P[p * f | m] s ∂P :=
      integral_congr_ae (ae_restrict_of_ae hpull.symm)
    _ = ∫ s in c, p s * f s ∂P := setIntegral_condExp hm hpf hc

/-- The weighted rectangle identity from unconfoundedness and the true
conditional propensity. For m = comap X, c can be any covariate event.
Take b = {true} for the treated branch and b = {false} for the control
branch, with their respective conditional probabilities. Integrability
of the propensity-weighted indicator is left explicit here. -/
theorem condIndep_treatment_rectangle
    {S A B : Type*} {m mS : MeasurableSpace S} [StandardBorelSpace S]
    [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure S} [IsFiniteMeasure P] {hm : m ≤ mS}
    {Y : S → A} {W : S → B}
    (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun m hm Y W P)
    (a : Set A) (b : Set B) (ha : MeasurableSet a) (hb : MeasurableSet b)
    (p : S → ℝ) (hp : StronglyMeasurable[m] p)
    (hProp : P[(W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) | m] =ᵐ[P] p)
    (hpf : Integrable (p * (Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ))) P)
    (c : Set S) (hc : MeasurableSet[m] c) :
    (∫ s in c, (Y ⁻¹' a ∩ W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) s ∂P) =
      ∫ s in c, p s * (Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ)) s ∂P := by
  have hf : Integrable ((Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hY ha)
  have hfw : Integrable ((Y ⁻¹' a ∩ W ⁻¹' b).indicator (fun _ : S => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator ((hY ha).inter (hW hb))
  have he := condIndep_treatment_event hY hW hInd a b ha hb p hProp
  calc
    (∫ s in c, (Y ⁻¹' a ∩ W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) s ∂P) =
        ∫ s in c, P[(Y ⁻¹' a ∩ W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) | m] s ∂P :=
      (setIntegral_condExp hm hfw hc).symm
    _ = ∫ s in c, p s * P[(Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ)) | m] s ∂P :=
      integral_congr_ae (ae_restrict_of_ae he)
    _ = _ := weighted_condExp_setIntegral hm p _ hp hf hpf c hc

end ConformalMeta

#print axioms ConformalMeta.condIndep_treatment_event
#print axioms ConformalMeta.weighted_condExp_setIntegral
#print axioms ConformalMeta.condIndep_treatment_rectangle

/-! Milestone 5: extend the conditional rectangle identity to measures.
The branch factorization below is for the sigma algebra generated by X.
The two conditional propensity identities are explicit in the joint-law
corollary; deriving the control identity from the treated one and packaging
all score integrability requirements are separate obligations.
New section: candidate proofs, awaiting local compilation. -/
namespace ConformalMeta

open MeasureTheory ProbabilityTheory Filter

/-- A measurable propensity taking values in [0,1] is integrable under
any finite measure. -/
theorem integrable_unit_interval {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsFiniteMeasure P] (q : S → ℝ)
    (hq : Measurable q) (h0 : ∀ s, 0 ≤ q s) (h1 : ∀ s, q s ≤ 1) :
    Integrable q P := by
  apply (integrable_const (1 : ℝ)).mono hq.aestronglyMeasurable
  filter_upwards with s
  simpa [Real.norm_eq_abs, abs_of_nonneg (h0 s)] using h1 s

/-- The real integral of a bounded nonnegative propensity on an event
is the mass of the corresponding weighted measure. -/
theorem propensity_density_apply {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsFiniteMeasure P] (q : S → ℝ)
    (hq : Measurable q) (h0 : ∀ s, 0 ≤ q s) (h1 : ∀ s, q s ≤ 1)
    (a : Set S) (ha : MeasurableSet a) :
    (P.withDensity (fun s => ENNReal.ofReal (q s))) a =
      ENNReal.ofReal (∫ s in a, q s ∂P) := by
  rw [withDensity_apply _ ha]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_unit_interval P q hq h0 h1).restrict
    (Filter.Eventually.of_forall h0)).symm

/-- Unconfoundedness gives the full propensity-weighted latent-state
measure for any specified treatment event. This is a measure equality,
not merely an equality on rectangles. -/
theorem condIndep_branch_measure
    {S C A B : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure S} [IsFiniteMeasure P]
    {X : S → C} {Y : S → A} {W : S → B}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (b : Set B) (hb : MeasurableSet b)
    (q : C → ℝ) (hq : Measurable q)
    (h0 : ∀ x, 0 ≤ q x) (h1 : ∀ x, q x ≤ 1)
    (hProp : P[(W ⁻¹' b).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => q (X s)) :
    Measure.map (fun s => (X s, Y s)) (P.restrict (W ⁻¹' b)) =
      (Measure.map (fun s => (X s, Y s)) P).withDensity
        (fun z => ENNReal.ofReal (q z.1)) := by
  let L : S → C × A := fun s => (X s, Y s)
  have hL : Measurable L := hX.prodMk hY
  have hXm : @Measurable S C (MeasurableSpace.comap X ‹MeasurableSpace C›)
      ‹MeasurableSpace C› X := Measurable.of_comap_le le_rfl
  have hqm : StronglyMeasurable[MeasurableSpace.comap X ‹MeasurableSpace C›]
      (fun s => q (X s)) :=
    (hq.comp hXm).stronglyMeasurable
  have hqX : Measurable (fun s => q (X s)) := hq.comp hX
  have hqL : Measurable (fun z : C × A => q z.1) := hq.comp measurable_fst
  change Measure.map L (P.restrict (W ⁻¹' b)) =
    (Measure.map L P).withDensity (fun z => ENNReal.ofReal (q z.1))
  apply Measure.ext_prod
  intro c a hc ha
  have hc' : MeasurableSet[MeasurableSpace.comap X ‹MeasurableSpace C›] (X ⁻¹' c) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨c, hc, rfl⟩
  have ha' : MeasurableSet (Y ⁻¹' a) := hY ha
  have hb' : MeasurableSet (W ⁻¹' b) := hW hb
  have hqBound : ∀ᵐ s ∂P, ‖q (X s)‖ ≤ (1 : ℝ) := by
    filter_upwards with s
    simpa [Real.norm_eq_abs, abs_of_nonneg (h0 (X s))] using h1 (X s)
  have hfi : Integrable ((Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator ha'
  have hpf : Integrable ((fun s => q (X s)) *
      (Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ))) P :=
    hfi.bdd_mul hqX.aestronglyMeasurable hqBound
  have he := condIndep_treatment_rectangle hY hW hInd a b ha hb
    (fun s => q (X s)) hqm hProp hpf (X ⁻¹' c) hc'
  have hfun : (fun s => q (X s) * (Y ⁻¹' a).indicator (fun _ : S => (1 : ℝ)) s) =
      (Y ⁻¹' a).indicator (fun s => q (X s)) := by
    classical
    funext s
    by_cases hs : s ∈ Y ⁻¹' a <;> simp [Set.indicator, hs]
  rw [hfun, setIntegral_indicator ha', setIntegral_indicator (ha'.inter hb')] at he
  have hpre : L ⁻¹' (c ×ˢ a) = X ⁻¹' c ∩ Y ⁻¹' a := by
    ext s
    rfl
  have hmap : (∫ z in c ×ˢ a, q z.1 ∂(Measure.map L P)) =
      ∫ s in X ⁻¹' c ∩ Y ⁻¹' a, q (X s) ∂P := by
    rw [setIntegral_map (hc.prod ha) hqL.aestronglyMeasurable hL.aemeasurable, hpre]
  rw [Measure.map_apply hL (hc.prod ha), Measure.restrict_apply (hL (hc.prod ha)), hpre,
    propensity_density_apply (Measure.map L P) (fun z => q z.1) hqL
      (fun z => h0 z.1) (fun z => h1 z.1) _ (hc.prod ha), hmap, ← he,
    ofReal_setIntegral_one, Set.inter_assoc]

/-- Reassemble a binary joint law from the two propensity-weighted
latent-state measures. -/
theorem bernoulliJoint_of_branch_measures
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Measure S) (L : S → Ω) (W : S → Bool)
    (hL : Measurable L) (hW : Measurable W) (p : Ω → ℝ)
    (hT : Measure.map L (P.restrict (W ⁻¹' {true})) =
      (Measure.map L P).withDensity (fun x => ENNReal.ofReal (p x)))
    (hC : Measure.map L (P.restrict (W ⁻¹' {false})) =
      (Measure.map L P).withDensity (fun x => ENNReal.ofReal (1 - p x))) :
    Measure.map (fun s => (L s, W s)) P = bernoulliJoint (Measure.map L P) p := by
  let J : S → Ω × Bool := fun s => (L s, W s)
  let eT : Ω → Ω × Bool := fun x => (x, true)
  let eC : Ω → Ω × Bool := fun x => (x, false)
  have hJ : Measurable J := hL.prodMk hW
  have heT : Measurable eT := measurable_id.prodMk measurable_const
  have heC : Measurable eC := measurable_id.prodMk measurable_const
  have ht : MeasurableSet (W ⁻¹' ({true} : Set Bool)) := hW (measurableSet_singleton true)
  have hc : MeasurableSet (W ⁻¹' ({false} : Set Bool)) := hW (measurableSet_singleton false)
  have hcompl : (W ⁻¹' ({true} : Set Bool))ᶜ = W ⁻¹' ({false} : Set Bool) := by
    ext s
    cases hw : W s <;> simp [hw]
  have hsplit : P.restrict (W ⁻¹' {true}) + P.restrict (W ⁻¹' {false}) = P := by
    rw [← hcompl]
    exact Measure.restrict_add_restrict_compl ht
  have hJT : Measure.map J (P.restrict (W ⁻¹' {true})) =
      Measure.map eT (Measure.map L (P.restrict (W ⁻¹' {true}))) := by
    rw [Measure.map_map heT hL]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem ht] with s hs
    have hw : W s = true := by simpa using hs
    simp [J, eT, Function.comp_def, hw]
  have hJC : Measure.map J (P.restrict (W ⁻¹' {false})) =
      Measure.map eC (Measure.map L (P.restrict (W ⁻¹' {false}))) := by
    rw [Measure.map_map heC hL]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hc] with s hs
    have hw : W s = false := by simpa using hs
    simp [J, eC, Function.comp_def, hw]
  change Measure.map J P = _
  calc
    Measure.map J P = Measure.map J
        (P.restrict (W ⁻¹' {true}) + P.restrict (W ⁻¹' {false})) := by rw [hsplit]
    _ = _ := by
      rw [Measure.map_add _ _ hJ, hJT, hJC, hT, hC] <;> rfl

/-- Full Bernoulli factorization from conditional independence and the
conditional probabilities of the two complementary treatment events. -/
theorem condIndep_bernoulliJoint
    {S C A : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace C] [MeasurableSpace A]
    {P : Measure S} [IsFiniteMeasure P]
    {X : S → C} {Y : S → A} {W : S → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (p : C → ℝ) (hp : Measurable p)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (hPropT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => p (X s))
    (hPropC : P[(W ⁻¹' ({false} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => 1 - p (X s)) :
    Measure.map (fun s => ((X s, Y s), W s)) P =
      bernoulliJoint (Measure.map (fun s => (X s, Y s)) P) (fun z => p z.1) := by
  have ht := condIndep_branch_measure hX hY hW hInd {true}
    (measurableSet_singleton true) p hp h0 h1 hPropT
  have hc := condIndep_branch_measure hX hY hW hInd {false}
    (measurableSet_singleton false) (fun x => 1 - p x) (measurable_const.sub hp)
    (fun x => sub_nonneg.mpr (h1 x)) (fun x => by linarith [h0 x]) hPropC
  exact bernoulliJoint_of_branch_measures P (fun s => (X s, Y s)) W
    (hX.prodMk hY) hW (fun z => p z.1) ht hc

end ConformalMeta

#print axioms ConformalMeta.integrable_unit_interval
#print axioms ConformalMeta.propensity_density_apply
#print axioms ConformalMeta.condIndep_branch_measure
#print axioms ConformalMeta.bernoulliJoint_of_branch_measures
#print axioms ConformalMeta.condIndep_bernoulliJoint

/-! Milestone 6: assembly of the finite-expectation version of Theorem 2(ii).
The stochastic
order defined here compares measurable increasing convex utilities whose two
expectations are finite. Extended expectations and equivalence to the paper's
integrated-tail definition are separate obligations. -/
namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-- The control propensity follows from the treated propensity. -/
theorem control_propensity_of_treated
    {S : Type*} {m mS : MeasurableSpace S}
    {P : @Measure S mS} [IsFiniteMeasure P] (hm : m ≤ mS)
    {W : S → Bool} (hW : Measurable W) (p : S → ℝ)
    (hT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) | m]
      =ᵐ[P] p) :
    P[(W ⁻¹' ({false} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) | m]
      =ᵐ[P] fun s => 1 - p s := by
  let f : S → ℝ := (W ⁻¹' ({true} : Set Bool)).indicator (fun _ => 1)
  let g : S → ℝ := (W ⁻¹' ({false} : Set Bool)).indicator (fun _ => 1)
  have hf : Integrable f P :=
    (integrable_const (1 : ℝ)).indicator (hW (measurableSet_singleton true))
  have hg : g = (fun _ : S => (1 : ℝ)) - f := by
    funext s
    cases hw : W s <;> simp [f, g, hw, Set.indicator_apply]
  change P[g | m] =ᵐ[P] _
  rw [hg]
  have he := condExp_sub (m₀ := mS) (μ := P)
    (integrable_const (μ := P) (1 : ℝ)) hf m
  rw [condExp_const (m := m) (m₀ := mS) (μ := P) hm (1 : ℝ)] at he
  change P[f | m] =ᵐ[P] p at hT
  filter_upwards [he, hT] with s hs ht
  change P[(fun _ : S => (1 : ℝ)) - f | m] s = 1 - p s
  exact hs.trans (by change 1 - P[f | m] s = 1 - p s; rw [ht])

/-- Causal assumptions imply the integral assignment law with only the
conditional treated propensity supplied explicitly. -/
theorem binaryAssignmentLaw_of_unconfoundedness
    {S C A : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace C] [MeasurableSpace A]
    {P : Measure S} [IsFiniteMeasure P]
    {X : S → C} {Y : S → A} {W : S → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (p : C → ℝ) (hp : Measurable p)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (hPropT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => p (X s)) :
    BinaryAssignmentLaw (Measure.map (fun s => (X s, Y s)) P)
      (Measure.map (fun s => ((X s, Y s), W s)) P) (fun z => p z.1) := by
  have hPropC := control_propensity_of_treated (P := P)
    (m := MeasurableSpace.comap X ‹MeasurableSpace C›)
    (mS := ‹MeasurableSpace S›) hX.comap_le hW (fun s => p (X s)) hPropT
  have hj := condIndep_bernoulliJoint hX hY hW hInd p hp h0 h1 hPropT hPropC
  exact binaryAssignmentLaw_of_joint_eq _ _ _ (hp.comp measurable_fst)
    (fun z => h0 z.1) (fun z => h1 z.1) hj

/-- Integrability of the observed branch implies integrability of the
propensity-weighted sum in the Bernoulli model. -/
theorem integrable_mix_of_bernoulliJoint
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p f g : Ω → ℝ) (hp : Measurable p)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (hf : Measurable f) (hg : Measurable g)
    (hObs : Integrable (binarySelect f g) (bernoulliJoint μ p)) :
    Integrable (fun x => p x * f x + (1 - p x) * g x) μ := by
  let dT := fun x : Ω => ENNReal.ofReal (p x)
  let dC := fun x : Ω => ENNReal.ofReal (1 - p x)
  let μT := μ.withDensity dT
  let μC := μ.withDensity dC
  let eT : Ω → Ω × Bool := fun x => (x, true)
  let eC : Ω → Ω × Bool := fun x => (x, false)
  have hdT : Measurable dT := hp.ennreal_ofReal
  have hdC : Measurable dC := (measurable_const.sub hp).ennreal_ofReal
  have heT : Measurable eT := measurable_id.prodMk measurable_const
  have heC : Measurable eC := measurable_id.prodMk measurable_const
  have hdTfin : ∀ᵐ x ∂μ, dT x < ⊤ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  have hdCfin : ∀ᵐ x ∂μ, dC x < ⊤ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  have hdTreal : ∀ x, (dT x).toReal = p x := fun x => ENNReal.toReal_ofReal (h0 x)
  have hdCreal : ∀ x, (dC x).toReal = 1 - p x :=
    fun x => ENNReal.toReal_ofReal (sub_nonneg.mpr (h1 x))
  have hSelect : Measurable (binarySelect f g) := measurable_binarySelect f g hf hg
  change Integrable (binarySelect f g) (Measure.map eT μT + Measure.map eC μC) at hObs
  have hiT := hObs.left_of_add_measure
  have hiC := hObs.right_of_add_measure
  have hcompT : (binarySelect f g) ∘ eT = f := by
    funext x
    simp [binarySelect, eT]
  have hcompC : (binarySelect f g) ∘ eC = g := by
    funext x
    simp [binarySelect, eC]
  have hfi : Integrable f μT := by
    have h := (integrable_map_measure hSelect.aestronglyMeasurable heT.aemeasurable).mp hiT
    rwa [hcompT] at h
  have hgi : Integrable g μC := by
    have h := (integrable_map_measure hSelect.aestronglyMeasurable heC.aemeasurable).mp hiC
    rwa [hcompC] at h
  have hfWeighted : Integrable (fun x => p x * f x) μ := by
    have h := (integrable_withDensity_iff_integrable_smul' hdT hdTfin).mp hfi
    simpa only [hdTreal, smul_eq_mul] using h
  have hgWeighted : Integrable (fun x => (1 - p x) * g x) μ := by
    have h := (integrable_withDensity_iff_integrable_smul' hdC hdCfin).mp hgi
    simpa only [hdCreal, smul_eq_mul] using h
  exact hfWeighted.add hgWeighted

/-- Increasing convex comparison for finite utility expectations, with the
larger score on the right. This is explicitly the finite-expectation version. -/
def FiniteIncreasingConvexLE {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConvexOn ℝ Set.univ u →
    Integrable (fun x => u (V x)) μ → Integrable (fun z => u (U z)) ν →
    (∫ x, u (V x) ∂μ) ≤ ∫ z, u (U z) ∂ν

/-- Generic increasing convex comparison for an absolute residual whose
latent value is a propensity-weighted average of the two observed branches. -/
theorem finite_mcx_of_residual_mix
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p t r a b : Ω → ℝ)
    (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (ht : Measurable t) (ha : Measurable a) (hb : Measurable b)
    (hj : ν = bernoulliJoint μ p)
    (hmix : ∀ᵐ x ∂μ, p x * a x + (1 - p x) * b x = r x) :
    FiniteIncreasingConvexLE μ ν (fun x => |t x - r x|)
      (binarySelect (fun x => |t x - a x|) (fun x => |t x - b x|)) := by
  intro u hu hmono hconv hOracle hObs
  let f := fun x => u |t x - a x|
  let g := fun x => u |t x - b x|
  have hf : Measurable f := hu.comp (ht.sub ha).abs
  have hg : Measurable g := hu.comp (ht.sub hb).abs
  have he : (fun z => u (binarySelect (fun x => |t x - a x|)
      (fun x => |t x - b x|) z)) = binarySelect f g := by
    funext z
    exact utility_binarySelect u _ _ z
  rw [he] at hObs ⊢
  have hObs' : Integrable (binarySelect f g) (bernoulliJoint μ p) := by
    rw [← hj]
    exact hObs
  have hi := integrable_mix_of_bernoulliJoint μ p f g hp h0 h1 hf hg hObs'
  have hLaw := binaryAssignmentLaw_of_joint_eq μ ν p hp h0 h1 hj
  apply expected_score_dominance μ ν p _ f g hLaw hf hg hOracle hi hObs
  filter_upwards [hmix] with x hx
  exact residual_mix u hmono hconv (p x) (t x) (a x) (b x) (r x)
    (h0 x) (h1 x) hx

end ConformalMeta

#print axioms ConformalMeta.control_propensity_of_treated
#print axioms ConformalMeta.binaryAssignmentLaw_of_unconfoundedness
#print axioms ConformalMeta.integrable_mix_of_bernoulliJoint
#print axioms ConformalMeta.finite_mcx_of_residual_mix

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-- Theorem 2(ii), finite-expectation version, for IPW and DR simultaneously.
Y carries (Y(0), Y(1)); t and m0,m1 depend only on covariates. Treatment
consistency is implemented by selecting the corresponding potential outcome.
The known propensity is the conditional probability of treatment given X.
The model uses a standard Borel sample space, a probability measure, and
pointwise strict positivity. No correctness of the nuisance estimates is
assumed. The scores are evaluated under the latent and joint pushforwards. -/
theorem theorem2ii_finite
    {S C : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace C]
    {P : Measure S} [IsProbabilityMeasure P]
    {X : S → C} {Y : S → ℝ × ℝ} {W : S → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (p t m0 m1 : C → ℝ) (hp : Measurable p) (ht : Measurable t)
    (hm0 : Measurable m0) (hm1 : Measurable m1)
    (hPos : ∀ x, 0 < p x ∧ p x < 1)
    (hPropT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => p (X s)) :
    let μ := Measure.map (fun s => (X s, Y s)) P
    let ν := Measure.map (fun s => ((X s, Y s), W s)) P
    let V := fun z : C × (ℝ × ℝ) => |t z.1 - ite z.2.1 z.2.2|
    FiniteIncreasingConvexLE μ ν V
      (binarySelect (fun z => |t z.1 - ipwT (p z.1) z.2.2|)
        (fun z => |t z.1 - ipwC (p z.1) z.2.1|)) ∧
    FiniteIncreasingConvexLE μ ν V
      (binarySelect (fun z => |t z.1 - drT (p z.1) z.2.2 (m0 z.1) (m1 z.1)|)
        (fun z => |t z.1 - drC (p z.1) z.2.1 (m0 z.1) (m1 z.1)|)) := by
  dsimp only
  let μ := Measure.map (fun s => (X s, Y s)) P
  let ν := Measure.map (fun s => ((X s, Y s), W s)) P
  let q : C × (ℝ × ℝ) → ℝ := fun z => p z.1
  let T : C × (ℝ × ℝ) → ℝ := fun z => t z.1
  let y0 : C × (ℝ × ℝ) → ℝ := fun z => z.2.1
  let y1 : C × (ℝ × ℝ) → ℝ := fun z => z.2.2
  let M0 : C × (ℝ × ℝ) → ℝ := fun z => m0 z.1
  let M1 : C × (ℝ × ℝ) → ℝ := fun z => m1 z.1
  have hq : Measurable q := hp.comp measurable_fst
  have hT : Measurable T := ht.comp measurable_fst
  have hy0 : Measurable y0 := measurable_fst.comp measurable_snd
  have hy1 : Measurable y1 := measurable_snd.comp measurable_snd
  have hM0 : Measurable M0 := hm0.comp measurable_fst
  have hM1 : Measurable M1 := hm1.comp measurable_fst
  have h0 : ∀ z, 0 ≤ q z := fun z => (hPos z.1).1.le
  have h1 : ∀ z, q z ≤ 1 := fun z => (hPos z.1).2.le
  have hPropC := control_propensity_of_treated (P := P)
    (m := MeasurableSpace.comap X ‹MeasurableSpace C›)
    (mS := ‹MeasurableSpace S›) hX.comap_le hW (fun s => p (X s)) hPropT
  have hj : ν = bernoulliJoint μ q :=
    condIndep_bernoulliJoint hX hY hW hInd p hp
      (fun x => (hPos x).1.le) (fun x => (hPos x).2.le) hPropT hPropC
  constructor
  · apply finite_mcx_of_residual_mix μ ν q T (fun z => ite (y0 z) (y1 z))
      (fun z => ipwT (q z) (y1 z)) (fun z => ipwC (q z) (y0 z)) hq h0 h1 hT
    · exact hy1.div hq
    · exact hy0.neg.div (measurable_const.sub hq)
    · exact hj
    · exact Filter.Eventually.of_forall (fun z => ipw_mix (q z) (y0 z) (y1 z)
        (hPos z.1).1 (hPos z.1).2)
  · apply finite_mcx_of_residual_mix μ ν q T (fun z => ite (y0 z) (y1 z))
      (fun z => drT (q z) (y1 z) (M0 z) (M1 z))
      (fun z => drC (q z) (y0 z) (M0 z) (M1 z)) hq h0 h1 hT
    · exact ((hy1.sub hM1).div hq).add (hM1.sub hM0)
    · exact ((hy0.sub hM0).neg.div (measurable_const.sub hq)).add (hM1.sub hM0)
    · exact hj
    · exact Filter.Eventually.of_forall (fun z => dr_mix (q z) (y0 z) (y1 z)
        (M0 z) (M1 z) (hPos z.1).1 (hPos z.1).2)

end ConformalMeta

#print axioms ConformalMeta.theorem2ii_finite

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Extended-real integral identity for the binary assignment model. No
integrability or finiteness assumptions are needed. -/
theorem lintegral_bernoulli_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p f g : Ω → ℝ) (hp : Measurable p)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, ENNReal.ofReal (binarySelect f g z) ∂(bernoulliJoint μ p)) =
      ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (f x) +
        ENNReal.ofReal (1 - p x) * ENNReal.ofReal (g x) ∂μ := by
  let dT := fun x : Ω => ENNReal.ofReal (p x)
  let dC := fun x : Ω => ENNReal.ofReal (1 - p x)
  let eT : Ω → Ω × Bool := fun x => (x, true)
  let eC : Ω → Ω × Bool := fun x => (x, false)
  have hdT : Measurable dT := hp.ennreal_ofReal
  have hdC : Measurable dC := (measurable_const.sub hp).ennreal_ofReal
  have heT : Measurable eT := measurable_id.prodMk measurable_const
  have heC : Measurable eC := measurable_id.prodMk measurable_const
  have hSelect : Measurable (fun z => ENNReal.ofReal (binarySelect f g z)) :=
    (measurable_binarySelect f g hf hg).ennreal_ofReal
  have hT : (∫⁻ z, ENNReal.ofReal (binarySelect f g z) ∂(Measure.map eT (μ.withDensity dT))) =
      ∫⁻ x, dT x * ENNReal.ofReal (f x) ∂μ := by
    rw [lintegral_map hSelect heT]
    simp only [eT, binarySelect, if_pos rfl]
    exact lintegral_withDensity_eq_lintegral_mul μ hdT hf.ennreal_ofReal
  have hC : (∫⁻ z, ENNReal.ofReal (binarySelect f g z) ∂(Measure.map eC (μ.withDensity dC))) =
      ∫⁻ x, dC x * ENNReal.ofReal (g x) ∂μ := by
    rw [lintegral_map hSelect heC]
    simp only [eC, binarySelect, Bool.false_eq_true, if_false]
    exact lintegral_withDensity_eq_lintegral_mul μ hdC hg.ennreal_ofReal
  change (∫⁻ z, ENNReal.ofReal (binarySelect f g z) ∂(Measure.map eT (μ.withDensity dT) +
    Measure.map eC (μ.withDensity dC))) = _
  rw [lintegral_add_measure, hT, hC]
  exact (lintegral_add_left (hdT.mul hf.ennreal_ofReal)
    (fun x => dC x * ENNReal.ofReal (g x))).symm

/-- Increasing convex comparison for nonnegative scores, allowing infinite
expectations. Subtracting u(0) is harmless for probability measures and makes
the utility nonnegative on the support of the scores. -/
def ExtendedIncreasingConvexLE {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConvexOn ℝ Set.univ u →
    (∫⁻ x, ENNReal.ofReal (u (V x) - u 0) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (u (U z) - u 0) ∂ν

/-- Extended-expectation version of the residual mixture comparison. -/
theorem extended_mcx_of_residual_mix
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p t r a b : Ω → ℝ)
    (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (ht : Measurable t) (ha : Measurable a) (hb : Measurable b)
    (hj : ν = bernoulliJoint μ p)
    (hmix : ∀ᵐ x ∂μ, p x * a x + (1 - p x) * b x = r x) :
    ExtendedIncreasingConvexLE μ ν (fun x => |t x - r x|)
      (binarySelect (fun x => |t x - a x|) (fun x => |t x - b x|)) := by
  intro u hu hmono hconv
  let f := fun x => u |t x - a x| - u 0
  let g := fun x => u |t x - b x| - u 0
  have hf : Measurable f := (hu.comp (ht.sub ha).abs).sub measurable_const
  have hg : Measurable g := (hu.comp (ht.sub hb).abs).sub measurable_const
  have hfn : ∀ x, 0 ≤ f x := fun x => sub_nonneg.mpr (hmono (abs_nonneg _))
  have hgn : ∀ x, 0 ≤ g x := fun x => sub_nonneg.mpr (hmono (abs_nonneg _))
  have he : (fun z => u (binarySelect (fun x => |t x - a x|)
      (fun x => |t x - b x|) z) - u 0) = binarySelect f g := by
    funext z
    exact utility_binarySelect (fun v => u v - u 0) _ _ z
  -- Establish equality of the integrals by pointwise congruence, rather
  -- than rewriting the entire function under the ofReal application.
  have hR : (∫⁻ z, ENNReal.ofReal (u (binarySelect (fun x => |t x - a x|)
      (fun x => |t x - b x|) z) - u 0) ∂ν) =
      ∫⁻ z, ENNReal.ofReal (binarySelect f g z) ∂ν := by
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall (fun z => congrArg ENNReal.ofReal (congrFun he z))
  calc
    (∫⁻ x, ENNReal.ofReal (u |t x - r x| - u 0) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (f x) +
          ENNReal.ofReal (1 - p x) * ENNReal.ofReal (g x) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hmix] with x hx
      have hq := sub_nonneg.mpr (h1 x)
      have h := residual_mix u hmono hconv (p x) (t x) (a x) (b x) (r x)
        (h0 x) (h1 x) hx
      have hshift : u |t x - r x| - u 0 ≤ p x * f x + (1 - p x) * g x := by
        calc
          u |t x - r x| - u 0 ≤
              (p x * u |t x - a x| + (1 - p x) * u |t x - b x|) - u 0 :=
            sub_le_sub_right h (u 0)
          _ = _ := by dsimp [f, g]; ring
      calc
        ENNReal.ofReal (u |t x - r x| - u 0) ≤
            ENNReal.ofReal (p x * f x + (1 - p x) * g x) := ENNReal.ofReal_le_ofReal hshift
        _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg (h0 x) (hfn x)) (mul_nonneg hq (hgn x)),
            ENNReal.ofReal_mul (h0 x), ENNReal.ofReal_mul hq]
    _ = (∫⁻ z, ENNReal.ofReal (binarySelect f g z) ∂ν) := by
      rw [hj]
      exact (lintegral_bernoulli_ofReal μ p f g hp hf hg).symm
    _ = _ := hR.symm

end ConformalMeta

#print axioms ConformalMeta.lintegral_bernoulli_ofReal
#print axioms ConformalMeta.extended_mcx_of_residual_mix

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-- Theorem 2(ii), extended-expectation version, for IPW and DR simultaneously.
Y carries (Y(0), Y(1)); t and m0,m1 depend only on covariates. Treatment
consistency is implemented by selecting the corresponding potential outcome.
The known propensity is the conditional probability of treatment given X.
The model uses a standard Borel sample space, a probability measure, and
pointwise strict positivity. No correctness of the nuisance estimates is
assumed. The scores are evaluated under the latent and joint pushforwards. -/
theorem theorem2ii_extended
    {S C : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace C]
    {P : Measure S} [IsProbabilityMeasure P]
    {X : S → C} {Y : S → ℝ × ℝ} {W : S → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (p t m0 m1 : C → ℝ) (hp : Measurable p) (ht : Measurable t)
    (hm0 : Measurable m0) (hm1 : Measurable m1)
    (hPos : ∀ x, 0 < p x ∧ p x < 1)
    (hPropT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => p (X s)) :
    let μ := Measure.map (fun s => (X s, Y s)) P
    let ν := Measure.map (fun s => ((X s, Y s), W s)) P
    let V := fun z : C × (ℝ × ℝ) => |t z.1 - ite z.2.1 z.2.2|
    ExtendedIncreasingConvexLE μ ν V
      (binarySelect (fun z => |t z.1 - ipwT (p z.1) z.2.2|)
        (fun z => |t z.1 - ipwC (p z.1) z.2.1|)) ∧
    ExtendedIncreasingConvexLE μ ν V
      (binarySelect (fun z => |t z.1 - drT (p z.1) z.2.2 (m0 z.1) (m1 z.1)|)
        (fun z => |t z.1 - drC (p z.1) z.2.1 (m0 z.1) (m1 z.1)|)) := by
  dsimp only
  let μ := Measure.map (fun s => (X s, Y s)) P
  let ν := Measure.map (fun s => ((X s, Y s), W s)) P
  let q : C × (ℝ × ℝ) → ℝ := fun z => p z.1
  let T : C × (ℝ × ℝ) → ℝ := fun z => t z.1
  let y0 : C × (ℝ × ℝ) → ℝ := fun z => z.2.1
  let y1 : C × (ℝ × ℝ) → ℝ := fun z => z.2.2
  let M0 : C × (ℝ × ℝ) → ℝ := fun z => m0 z.1
  let M1 : C × (ℝ × ℝ) → ℝ := fun z => m1 z.1
  have hq : Measurable q := hp.comp measurable_fst
  have hT : Measurable T := ht.comp measurable_fst
  have hy0 : Measurable y0 := measurable_fst.comp measurable_snd
  have hy1 : Measurable y1 := measurable_snd.comp measurable_snd
  have hM0 : Measurable M0 := hm0.comp measurable_fst
  have hM1 : Measurable M1 := hm1.comp measurable_fst
  have h0 : ∀ z, 0 ≤ q z := fun z => (hPos z.1).1.le
  have h1 : ∀ z, q z ≤ 1 := fun z => (hPos z.1).2.le
  have hPropC := control_propensity_of_treated (P := P)
    (m := MeasurableSpace.comap X ‹MeasurableSpace C›)
    (mS := ‹MeasurableSpace S›) hX.comap_le hW (fun s => p (X s)) hPropT
  have hj : ν = bernoulliJoint μ q :=
    condIndep_bernoulliJoint hX hY hW hInd p hp
      (fun x => (hPos x).1.le) (fun x => (hPos x).2.le) hPropT hPropC
  constructor
  · apply extended_mcx_of_residual_mix μ ν q T (fun z => ite (y0 z) (y1 z))
      (fun z => ipwT (q z) (y1 z)) (fun z => ipwC (q z) (y0 z)) hq h0 h1 hT
    · exact hy1.div hq
    · exact hy0.neg.div (measurable_const.sub hq)
    · exact hj
    · exact Filter.Eventually.of_forall (fun z => ipw_mix (q z) (y0 z) (y1 z)
        (hPos z.1).1 (hPos z.1).2)
  · apply extended_mcx_of_residual_mix μ ν q T (fun z => ite (y0 z) (y1 z))
      (fun z => drT (q z) (y1 z) (M0 z) (M1 z))
      (fun z => drC (q z) (y0 z) (M0 z) (M1 z)) hq h0 h1 hT
    · exact ((hy1.sub hM1).div hq).add (hM1.sub hM0)
    · exact ((hy0.sub hM0).neg.div (measurable_const.sub hq)).add (hM1.sub hM0)
    · exact hj
    · exact Filter.Eventually.of_forall (fun z => dr_mix (q z) (y0 z) (y1 z)
        (M0 z) (M1 z) (hPos z.1).1 (hPos z.1).2)

end ConformalMeta

#print axioms ConformalMeta.theorem2ii_extended

namespace ConformalMeta
open MeasureTheory Filter
open scoped ENNReal

/-- The stop-loss (positive-part) utility is measurable, increasing and convex. -/
theorem stopLoss_properties (k : ℝ) :
    Measurable (fun v : ℝ => max (v - k) 0) ∧
    Monotone (fun v : ℝ => max (v - k) 0) ∧
    ConvexOn ℝ Set.univ (fun v : ℝ => max (v - k) 0) := by
  refine ⟨(measurable_id.sub measurable_const).max measurable_const, ?_, ?_⟩
  · intro a b hab
    exact max_le_max (sub_le_sub_right hab k) le_rfl
  · refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    apply max_le
    · have hx' := le_max_left (x - k) (0 : ℝ)
      have hy' := le_max_left (y - k) (0 : ℝ)
      have hxa := mul_le_mul_of_nonneg_left hx' ha
      have hyb := mul_le_mul_of_nonneg_left hy' hb
      nlinarith only [hxa, hyb, congrArg (fun z : ℝ => z * k) hab]
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _))

/-- Stop-loss dominance for nonnegative thresholds, without finite means. -/
theorem stopLoss_of_extended_mcx {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ)
    (h : ExtendedIncreasingConvexLE μ ν V U) (k : ℝ) (hk : 0 ≤ k) :
    (∫⁻ x, ENNReal.ofReal (max (V x - k) 0) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (max (U z - k) 0) ∂ν := by
  obtain ⟨hm, hmono, hc⟩ := stopLoss_properties k
  have hzero : max ((0 : ℝ) - k) 0 = 0 := max_eq_right (by linarith)
  simpa only [hzero, sub_zero] using h (fun v => max (v - k) 0) hm hmono hc

/-- Layer-cake identity for the positive part, in shifted tail coordinates.
The restriction to positive offsets makes the maximum disappear inside the event. -/
theorem stopLoss_eq_shifted_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Ω → ℝ) (hV : Measurable V) (k : ℝ) :
    (∫⁻ x, ENNReal.ofReal (max (V x - k) 0) ∂μ) =
      ∫⁻ s in Set.Ioi (0 : ℝ), μ {x | k + s < V x} := by
  have hm : Measurable (fun x => max (V x - k) 0) :=
    (hV.sub measurable_const).max measurable_const
  have hn : 0 ≤ᵐ[μ] (fun x => max (V x - k) 0) :=
    Filter.Eventually.of_forall (fun x => le_max_right (V x - k) 0)
  rw [lintegral_eq_lintegral_meas_lt μ hn hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with s hs
  have hs' : 0 < s := hs
  have he : {x | s < max (V x - k) 0} = {x | k + s < V x} := by
    ext x
    simp only [Set.mem_setOf_eq, lt_max_iff]
    constructor
    · intro h
      rcases h with h | h
      · linarith
      · linarith
    · intro h
      exact Or.inl (by linarith)
  rw [he]

/-- The integrated upper-tail comparison, using offsets from k rather than
an integral over (k,∞). This is the translated stop-loss representation. -/
theorem shifted_tail_of_extended_mcx {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ)
    (hV : Measurable V) (hU : Measurable U)
    (h : ExtendedIncreasingConvexLE μ ν V U) (k : ℝ) (hk : 0 ≤ k) :
    (∫⁻ s in Set.Ioi (0 : ℝ), μ {x | k + s < V x}) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ν {z | k + s < U z} := by
  rw [← stopLoss_eq_shifted_tail μ V hV k, ← stopLoss_eq_shifted_tail ν U hU k]
  exact stopLoss_of_extended_mcx μ ν V U h k hk

end ConformalMeta

#print axioms ConformalMeta.stopLoss_properties
#print axioms ConformalMeta.stopLoss_of_extended_mcx
#print axioms ConformalMeta.stopLoss_eq_shifted_tail
#print axioms ConformalMeta.shifted_tail_of_extended_mcx


namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Integrated upper-tail comparison on nonnegative thresholds. -/
def ShiftedTailLE {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ) : Prop :=
  ∀ k : ℝ, 0 ≤ k →
    (∫⁻ s in Set.Ioi (0 : ℝ), μ {x | k + s < V x}) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ν {z | k + s < U z}

/-- Theorem 2(ii), expressed in shifted integrated-tail coordinates. -/
theorem theorem2ii_shifted_tail
    {S C : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace C]
    {P : Measure S} [IsProbabilityMeasure P]
    {X : S → C} {Y : S → ℝ × ℝ} {W : S → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (p t m0 m1 : C → ℝ) (hp : Measurable p) (ht : Measurable t)
    (hm0 : Measurable m0) (hm1 : Measurable m1)
    (hPos : ∀ x, 0 < p x ∧ p x < 1)
    (hPropT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => p (X s)) :
    let μ := Measure.map (fun s => (X s, Y s)) P
    let ν := Measure.map (fun s => ((X s, Y s), W s)) P
    let V := fun z : C × (ℝ × ℝ) => |t z.1 - ite z.2.1 z.2.2|
    ShiftedTailLE μ ν V
      (binarySelect (fun z => |t z.1 - ipwT (p z.1) z.2.2|)
        (fun z => |t z.1 - ipwC (p z.1) z.2.1|)) ∧
    ShiftedTailLE μ ν V
      (binarySelect (fun z => |t z.1 - drT (p z.1) z.2.2 (m0 z.1) (m1 z.1)|)
        (fun z => |t z.1 - drC (p z.1) z.2.1 (m0 z.1) (m1 z.1)|)) := by
  dsimp only
  obtain ⟨hIPW, hDR⟩ := theorem2ii_extended hX hY hW hInd p t m0 m1 hp ht hm0 hm1 hPos hPropT
  have hq : Measurable (fun z : C × (ℝ × ℝ) => p z.1) := hp.comp measurable_fst
  have hT : Measurable (fun z : C × (ℝ × ℝ) => t z.1) := ht.comp measurable_fst
  have hy0 : Measurable (fun z : C × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  have hy1 : Measurable (fun z : C × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
  have hM0 : Measurable (fun z : C × (ℝ × ℝ) => m0 z.1) := hm0.comp measurable_fst
  have hM1 : Measurable (fun z : C × (ℝ × ℝ) => m1 z.1) := hm1.comp measurable_fst
  have hV : Measurable (fun z : C × (ℝ × ℝ) => |t z.1 - ite z.2.1 z.2.2|) :=
    (hT.sub (hy1.sub hy0)).abs
  have hIPWT : Measurable (fun z : C × (ℝ × ℝ) => |t z.1 - ipwT (p z.1) z.2.2|) :=
    (hT.sub (hy1.div hq)).abs
  have hIPWC : Measurable (fun z : C × (ℝ × ℝ) => |t z.1 - ipwC (p z.1) z.2.1|) :=
    (hT.sub (hy0.neg.div (measurable_const.sub hq))).abs
  have hDRT : Measurable (fun z : C × (ℝ × ℝ) => |t z.1 - drT (p z.1) z.2.2 (m0 z.1) (m1 z.1)|) :=
    (hT.sub (((hy1.sub hM1).div hq).add (hM1.sub hM0))).abs
  have hDRC : Measurable (fun z : C × (ℝ × ℝ) => |t z.1 - drC (p z.1) z.2.1 (m0 z.1) (m1 z.1)|) :=
    (hT.sub (((hy0.sub hM0).neg.div (measurable_const.sub hq)).add (hM1.sub hM0))).abs
  constructor
  · intro k hk
    exact shifted_tail_of_extended_mcx _ _ _ _ hV
      (measurable_binarySelect _ _ hIPWT hIPWC) hIPW k hk
  · intro k hk
    exact shifted_tail_of_extended_mcx _ _ _ _ hV
      (measurable_binarySelect _ _ hDRT hDRC) hDR k hk

/-- Equation A.9: membership in the symmetric prediction interval is
 equivalent to the absolute residual being no larger than its radius. -/
theorem interval_mem_iff_abs (t y q : ℝ) :
    y ∈ Set.Icc (t - q) (t + q) ↔ |t - y| ≤ q := by
  change (t - q ≤ y ∧ y ≤ t + q) ↔ |t - y| ≤ q
  rw [abs_le]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩

/-- Probability of coverage when the threshold and test score have
 independent laws thresholdLaw and ρ. The first coordinate is the threshold. -/
noncomputable def independentCoverage (thresholdLaw ρ : Measure ℝ) : ℝ≥0∞ :=
  (thresholdLaw.prod ρ) {z : ℝ × ℝ | z.2 ≤ z.1}

/-- Conditioning on the independent threshold gives the mean test CDF. -/
theorem independentCoverage_eq_lintegral (thresholdLaw ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    independentCoverage thresholdLaw ρ = ∫⁻ q, ρ (Set.Iic q) ∂thresholdLaw := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  unfold independentCoverage
  exact Measure.prod_apply hs

/-- FOSD transfer, equation A.15. The CDF of the oracle score is above
 that of the pseudo-score. This proof applies to arbitrary atoms/ties. -/
theorem independentCoverage_fosd (thresholdLaw ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) :
    independentCoverage thresholdLaw ρPseudo ≤ independentCoverage thresholdLaw ρOracle := by
  rw [independentCoverage_eq_lintegral thresholdLaw ρPseudo, independentCoverage_eq_lintegral thresholdLaw ρOracle]
  exact lintegral_mono hF

/-- CDFs of measures on the real line are measurable. -/
theorem measure_cdf_measurable (ρ : Measure ℝ) :
    Measurable (fun q : ℝ => ρ (Set.Iic q)) := by
  have hm : Monotone (fun q : ℝ => ρ (Set.Iic q)) := by
    intro a b hab
    exact measure_mono (fun x hx => le_trans hx hab)
  exact hm.measurable

/-- Coverage transfer above a crossing threshold, as used in Theorem 1(ii).
 The deficit is bounded by the probability that calibration falls below v.
 No Hoeffding or last-crossing theorem is assumed or claimed here. -/
theorem independentCoverage_local_fosd (thresholdLaw ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (v : ℝ) (hF : ∀ q : ℝ, v ≤ q → ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) :
    independentCoverage thresholdLaw ρPseudo ≤ independentCoverage thresholdLaw ρOracle + thresholdLaw (Set.Iio v) := by
  classical
  let bad : ℝ → ℝ≥0∞ := (Set.Iio v).indicator (fun _ => 1)
  have hbad : (∫⁻ q, bad q ∂thresholdLaw) = thresholdLaw (Set.Iio v) := by
    change (∫⁻ q, (Set.Iio v).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) q ∂thresholdLaw) = _
    rw [lintegral_indicator measurableSet_Iio] <;> simp
  rw [independentCoverage_eq_lintegral thresholdLaw ρPseudo, independentCoverage_eq_lintegral thresholdLaw ρOracle]
  calc
    (∫⁻ q, ρPseudo (Set.Iic q) ∂thresholdLaw) ≤ ∫⁻ q, ρOracle (Set.Iic q) + bad q ∂thresholdLaw := by
      apply lintegral_mono
      intro q
      change ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q) + bad q
      by_cases hq : q < v
      · have hb : bad q = 1 := by simp [bad, Set.mem_Iio, hq]
        have hp : ρPseudo (Set.Iic q) ≤ 1 := by
          calc
            ρPseudo (Set.Iic q) ≤ ρPseudo Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        rw [hb]
        exact hp.trans (by simp)
      · have hb : bad q = 0 := by simp [bad, Set.mem_Iio, hq]
        rw [hb, add_zero]
        exact hF q (le_of_not_gt hq)
    _ = (∫⁻ q, ρOracle (Set.Iic q) ∂thresholdLaw) + thresholdLaw (Set.Iio v) := by
      rw [lintegral_add_left (measure_cdf_measurable ρOracle) bad, hbad]

/-- The ceiling correction gives a rank fraction at least 1 - α. -/
theorem conformal_rank_rounding (n : ℕ) (α : ℝ) :
    1 - α ≤ (Nat.ceil (((n : ℝ) + 1) * (1 - α)) : ℝ) / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hn).2
  rw [mul_comm (1 - α) ((n : ℝ) + 1)]
  exact Nat.le_ceil _

end ConformalMeta

#print axioms ConformalMeta.theorem2ii_shifted_tail
#print axioms ConformalMeta.interval_mem_iff_abs
#print axioms ConformalMeta.independentCoverage_eq_lintegral
#print axioms ConformalMeta.independentCoverage_fosd
#print axioms ConformalMeta.measure_cdf_measurable
#print axioms ConformalMeta.independentCoverage_local_fosd
#print axioms ConformalMeta.conformal_rank_rounding

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! Conformal ranks (Appendix A.3, equations A.12–A.13).
Use strictly smaller scores to obtain conservative coverage even with ties. -/

/-- Zero-based lower rank, counting all coordinates strictly below score i. -/
noncomputable def lowerRank {N : ℕ} (s : Fin N → ℝ) (i : Fin N) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => s j < s i)).card

/-- At least k coordinates have lower rank less than k, including with ties. -/
theorem lowerRank_good_card {N : ℕ} (s : Fin N → ℝ) (k : ℕ) (hk : k ≤ N) :
    k ≤ (Finset.univ.filter (fun i => lowerRank s i < k)).card := by
  classical
  let good : Finset (Fin N) := Finset.univ.filter (fun i => lowerRank s i < k)
  let bad : Finset (Fin N) := Finset.univ.filter (fun i => ¬ lowerRank s i < k)
  change k ≤ good.card
  have good_mem (j : Fin N) : j ∈ good ↔ lowerRank s j < k := by
    simp [good]
  have bad_mem (j : Fin N) : j ∈ bad ↔ ¬ lowerRank s j < k := by
    simp [bad]
  by_cases hb : bad.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image bad s hb
    have hi' : k ≤ lowerRank s i := le_of_not_gt ((bad_mem i).mp hi)
    have hsub : (Finset.univ.filter (fun j => s j < s i)) ⊆ good := by
      intro j hj
      have hji : s j < s i := (Finset.mem_filter.mp hj).2
      apply (good_mem j).mpr
      by_contra hnot
      have hjbad : j ∈ bad := (bad_mem j).mpr hnot
      exact (not_lt_of_ge (hmin j hjbad)) hji
    have hcard : lowerRank s i ≤ good.card := by
      unfold lowerRank
      exact Finset.card_le_card hsub
    exact le_trans hi' hcard
  · have hg : good = Finset.univ := by
      ext j
      constructor
      · intro _
        exact Finset.mem_univ j
      · intro _
        apply (good_mem j).mpr
        by_contra hnot
        exact hb ⟨j, (bad_mem j).mpr hnot⟩
    rw [hg]
    simpa using hk

/-- Lower ranks are invariant under relabeling the coordinates. -/
theorem lowerRank_perm {N : ℕ} (s : Fin N → ℝ) (e : Equiv.Perm (Fin N)) (i : Fin N) :
    lowerRank (fun j => s (e j)) i = lowerRank s (e i) := by
  classical
  unfold lowerRank
  have hmap : (Finset.univ.filter (fun j => s (e j) < s (e i))).map e.toEmbedding =
      Finset.univ.filter (fun j => s j < s (e i)) := by
    ext j
    constructor
    · intro hj
      obtain ⟨a, ha, haj⟩ := Finset.mem_map.mp hj
      have ha' := (Finset.mem_filter.mp ha).2
      change e a = j at haj
      subst j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩
    · intro hj
      refine Finset.mem_map.mpr ⟨e.symm j, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩
      · exact e.apply_symm_apply j
  rw [← hmap, Finset.card_map]

/-- The rank is a measurable natural-valued function on the score vector. -/
theorem measurable_lowerRank {N : ℕ} (i : Fin N) :
    Measurable (fun s : Fin N → ℝ => lowerRank s i) := by
  classical
  have hsum : ∀ t : Finset (Fin N),
      Measurable (fun s : Fin N → ℝ => ∑ j ∈ t, if s j < s i then (1 : ℕ) else 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Fin N → ℝ => (0 : ℕ)))
    | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      have hm : Measurable (fun s : Fin N → ℝ => if s j < s i then (1 : ℕ) else 0) :=
        Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const measurable_const
      exact hm.add ih
  have heq : (fun s : Fin N → ℝ => lowerRank s i) =
      (fun s : Fin N → ℝ => ∑ j ∈ Finset.univ, if s j < s i then (1 : ℕ) else 0) := by
    funext s
    unfold lowerRank
    rw [← Finset.sum_filter (fun j : Fin N => s j < s i) (fun _ => (1 : ℕ))]
    simp
  rw [heq]
  exact hsum _

/-- The event that the lower rank is below the conformal index k. -/
def lowerRankEvent {N : ℕ} (k : ℕ) (i : Fin N) : Set (Fin N → ℝ) :=
  {s | lowerRank s i < k}

theorem measurableSet_lowerRankEvent {N : ℕ} (k : ℕ) (i : Fin N) :
    MeasurableSet (lowerRankEvent k i) := by
  exact measurableSet_lt (measurable_lowerRank i) measurable_const

/-- Exchangeability as permutation invariance of the joint score law. -/
def ExchangeableScoreLaw {N : ℕ} (P : Measure (Fin N → ℝ)) : Prop :=
  ∀ e : Equiv.Perm (Fin N), Measure.map (fun (s : Fin N → ℝ) j => s (e j)) P = P

/-- Under exchangeability all lower-rank events have the same probability. -/
theorem exchangeable_lowerRankEvent_eq {N : ℕ} (P : Measure (Fin N → ℝ))
    (hEx : ExchangeableScoreLaw P) (k : ℕ) (i j : Fin N) :
    P (lowerRankEvent k i) = P (lowerRankEvent k j) := by
  classical
  let e : Equiv.Perm (Fin N) := Equiv.swap i j
  let T : (Fin N → ℝ) → (Fin N → ℝ) := fun s a => s (e a)
  have hT : Measurable T := by
    apply measurable_pi_lambda
    intro a
    exact measurable_pi_apply (e a)
  have he : e i = j := by simp [e]
  have hpre : T ⁻¹' (lowerRankEvent k i) = lowerRankEvent k j := by
    ext s
    change lowerRank (fun a => s (e a)) i < k ↔ lowerRank s j < k
    rw [lowerRank_perm, he]
  calc
    P (lowerRankEvent k i) = (Measure.map T P) (lowerRankEvent k i) := by rw [show Measure.map T P = P from hEx e]
    _ = P (T ⁻¹' (lowerRankEvent k i)) := Measure.map_apply hT (measurableSet_lowerRankEvent k i)
    _ = P (lowerRankEvent k j) := by rw [hpre]

/-- Rank probability lower bound in multiplication form (avoids division at N=0). -/
theorem exchangeable_rank_bound_mul {N : ℕ} (P : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P] (hEx : ExchangeableScoreLaw P) (k : ℕ) (hk : k ≤ N) (i : Fin N) :
    (k : ℝ≥0∞) ≤ (N : ℝ≥0∞) * P (lowerRankEvent k i) := by
  classical
  let f : Fin N → (Fin N → ℝ) → ℝ≥0∞ :=
    fun j => (lowerRankEvent k j).indicator (fun _ => 1)
  have hf : ∀ j, Measurable (f j) := fun j => measurable_const.indicator (measurableSet_lowerRankEvent k j)
  have hpoint : ∀ s : Fin N → ℝ, (k : ℝ≥0∞) ≤ ∑ j ∈ Finset.univ, f j s := by
    intro s
    have heq : (∑ j ∈ Finset.univ, f j s) =
        ((Finset.univ.filter (fun j => lowerRank s j < k)).card : ℝ≥0∞) := by
      simp only [f, Set.indicator_apply, lowerRankEvent, Set.mem_setOf_eq]
      rw [← Finset.sum_filter (fun j : Fin N => lowerRank s j < k) (fun _ => (1 : ℝ≥0∞))]
      simp
    rw [heq]
    exact_mod_cast lowerRank_good_card s k hk
  have hmass : ∀ j, (∫⁻ s, f j s ∂P) = P (lowerRankEvent k j) := by
    intro j
    change (∫⁻ s, (lowerRankEvent k j).indicator (fun _ => (1 : ℝ≥0∞)) s ∂P) = _
    rw [lintegral_indicator (measurableSet_lowerRankEvent k j)]
    simp
  calc
    (k : ℝ≥0∞) = ∫⁻ _s, (k : ℝ≥0∞) ∂P := by simp
    _ ≤ ∫⁻ s, ∑ j ∈ Finset.univ, f j s ∂P := lintegral_mono hpoint
    _ = ∑ j ∈ Finset.univ, ∫⁻ s, f j s ∂P := lintegral_finsetSum _ (fun j _ => hf j)
    _ = ∑ j ∈ Finset.univ, P (lowerRankEvent k i) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmass j, exchangeable_lowerRankEvent_eq P hEx k j i]
    _ = (N : ℝ≥0∞) * P (lowerRankEvent k i) := by simp [nsmul_eq_mul]

/-- The lower rank counts the same strictly smaller values after removing the test coordinate. -/
theorem lowerRank_erase_self {N : ℕ} (s : Fin N → ℝ) (i : Fin N) :
    lowerRank s i = ((Finset.univ.erase i).filter (fun j => s j < s i)).card := by
  classical
  unfold lowerRank
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · intro hj
    refine ⟨?_, hj⟩
    intro hji
    subst j
    exact (lt_irrefl _) hj
  · exact fun hj => hj.2

end ConformalMeta

#print axioms ConformalMeta.lowerRank_good_card
#print axioms ConformalMeta.lowerRank_perm
#print axioms ConformalMeta.measurable_lowerRank
#print axioms ConformalMeta.measurableSet_lowerRankEvent
#print axioms ConformalMeta.exchangeable_lowerRankEvent_eq
#print axioms ConformalMeta.exchangeable_rank_bound_mul
#print axioms ConformalMeta.lowerRank_erase_self

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! Empirical order statistics, including ties and the infinite-radius case.
The index k is one-based. The case k = 0 is not used in conformal prediction
with 0 ≤ α < 1. -/

/-- The smallest observed score at or below which at least k observations lie.
The minimum of an empty set is +∞, so k greater than the calibration size
produces the usual infinite conformal radius. Multiplicities are counted on
indices before taking the image of qualifying score values. -/
noncomputable def empiricalOrder {ι : Type*} (t : Finset ι) (s : ι → ℝ)
    (k : ℕ) : WithTop ℝ := by
  classical
  exact ((t.filter (fun i => k ≤ (t.filter (fun j => s j ≤ s i)).card)).image s).min

/-- A score is no greater than the kth order statistic iff fewer than k
calibration scores are strictly below it. This remains valid with ties and
when the order statistic is +∞. -/
theorem le_empiricalOrder_iff {ι : Type*} (t : Finset ι) (s : ι → ℝ)
    (k : ℕ) (hk : 0 < k) (q : ℝ) :
    (q : WithTop ℝ) ≤ empiricalOrder t s k ↔
      (t.filter (fun j => s j < q)).card < k := by
  classical
  unfold empiricalOrder
  rw [Finset.le_min_iff]
  constructor
  · intro h
    by_contra hn
    have hc : k ≤ (t.filter (fun j => s j < q)).card := le_of_not_gt hn
    have hne : (t.filter (fun j => s j < q)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hk hc)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (t.filter (fun j => s j < q)) s hne
    have hi' := Finset.mem_filter.mp hi
    have hsub : t.filter (fun j => s j < q) ⊆ t.filter (fun j => s j ≤ s i) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmax j hj⟩
    have hmem : s i ∈ (t.filter (fun i => k ≤ (t.filter (fun j => s j ≤ s i)).card)).image s :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi'.1, hc.trans (Finset.card_le_card hsub)⟩, rfl⟩
    have hqi : q ≤ s i := by simpa only [WithTop.coe_le_coe] using h (s i) hmem
    exact (not_lt_of_ge hqi) hi'.2
  · intro hc a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hi' := Finset.mem_filter.mp hi
    have hqi : q ≤ s i := by
      by_contra hn
      have hlt : s i < q := lt_of_not_ge hn
      have hsub : t.filter (fun j => s j ≤ s i) ⊆ t.filter (fun j => s j < q) := by
        intro j hj
        have hj' := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj'.1, lt_of_le_of_lt hj'.2 hlt⟩
      exact (not_le_of_gt hc) (hi'.2.trans (Finset.card_le_card hsub))
    simpa only [WithTop.coe_le_coe] using hqi

/-- The strict lower-tail event for the calibration threshold is precisely
 the event that at least k calibration observations lie strictly below q. -/
theorem empiricalOrder_lt_iff {ι : Type*} (t : Finset ι) (s : ι → ℝ)
    (k : ℕ) (hk : 0 < k) (q : ℝ) :
    empiricalOrder t s k < (q : WithTop ℝ) ↔
      k ≤ (t.filter (fun j => s j < q)).card := by
  rw [lt_iff_not_ge, le_empiricalOrder_iff t s k hk q]
  exact not_lt

/-- If k exceeds the calibration size, the radius is infinite. Conversely,
 if 1 ≤ k ≤ the calibration size, some qualifying observation exists. -/
theorem empiricalOrder_eq_top_iff {ι : Type*} (t : Finset ι) (s : ι → ℝ)
    (k : ℕ) (hk : 0 < k) : empiricalOrder t s k = ⊤ ↔ t.card < k := by
  classical
  unfold empiricalOrder
  rw [Finset.min_eq_top]
  constructor
  · intro hempty
    by_contra hn
    have hc : k ≤ t.card := le_of_not_gt hn
    have hne : t.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hk hc)
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image t s hne
    have hfilter : t.filter (fun j => s j ≤ s i) = t := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun hj => hj.1, fun hj => ⟨hj, hmax j hj⟩⟩
    have hmem : s i ∈ (t.filter (fun i => k ≤ (t.filter (fun j => s j ≤ s i)).card)).image s := by
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, by simpa only [hfilter] using hc⟩, rfl⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  · intro hc
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ha
      have hi' := (Finset.mem_filter.mp hi).2
      exact ((not_le_of_gt hc) (hi'.trans (Finset.card_le_card (Finset.filter_subset _ _)))).elim
    · intro ha
      exact (Finset.notMem_empty _ ha).elim

/-- The conformal threshold is computed only from the calibration coordinates,
 excluding the test coordinate i. -/
noncomputable def calibrationCoverageEvent {N : ℕ} (k : ℕ) (i : Fin N) :
    Set (Fin N → ℝ) := by
  classical
  exact {s | (s i : WithTop ℝ) ≤ empiricalOrder (Finset.univ.erase i) s k}

/-- Exact equivalence of the threshold event and the strict lower-rank event. -/
theorem calibrationCoverageEvent_eq {N : ℕ} (k : ℕ) (hk : 0 < k) (i : Fin N) :
    calibrationCoverageEvent k i = lowerRankEvent k i := by
  classical
  ext s
  change ((s i : WithTop ℝ) ≤ empiricalOrder (Finset.univ.erase i) s k) ↔ lowerRank s i < k
  rw [le_empiricalOrder_iff _ _ _ hk, lowerRank_erase_self]

/-- Measurability of the conformal coverage event, including an infinite radius. -/
theorem measurableSet_calibrationCoverageEvent {N : ℕ} (k : ℕ) (hk : 0 < k) (i : Fin N) :
    MeasurableSet (calibrationCoverageEvent k i) := by
  rw [calibrationCoverageEvent_eq k hk i]
  exact measurableSet_lowerRankEvent k i

/-- Split-conformal score coverage under exchangeability, in fractional form. -/
theorem exchangeable_calibrationCoverage_bound {N : ℕ} (P : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P] (hEx : ExchangeableScoreLaw P) (k : ℕ)
    (hk : 0 < k) (hkN : k ≤ N) (i : Fin N) :
    (k : ℝ≥0∞) / (N : ℝ≥0∞) ≤ P (calibrationCoverageEvent k i) := by
  have hN : 0 < N := hk.trans_le hkN
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := by simp
  rw [calibrationCoverageEvent_eq k hk i]
  apply (ENNReal.div_le_iff' hN0 hNtop).2
  exact exchangeable_rank_bound_mul P hEx k hkN i

/-- Nominal split-conformal coverage for n calibration scores and one test
 observation, for any exchangeable score law, including ties. -/
theorem exchangeable_conformal_nominal {n : ℕ} (P : Measure (Fin (n + 1) → ℝ))
    [IsProbabilityMeasure P] (hEx : ExchangeableScoreLaw P) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i : Fin (n + 1)) :
    1 - α ≤ (P (calibrationCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))) i)).toReal := by
  let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos hN (sub_pos.mpr hα1))
  have hkN : k ≤ n + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    calc
      ((n : ℝ) + 1) * (1 - α) ≤ ((n : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hN.le
      _ = (n : ℝ) + 1 := mul_one _
  have hprob := exchangeable_calibrationCoverage_bound P hEx k hk hkN i
  have hreal := ENNReal.toReal_mono (measure_ne_top P (calibrationCoverageEvent k i)) hprob
  have hfrac : (k : ℝ) / ((n : ℝ) + 1) ≤ (P (calibrationCoverageEvent k i)).toReal := by
    have hden : ((n : ℝ≥0∞) + 1).toReal = (n : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)] <;> simp
    simpa [ENNReal.toReal_div, hden] using hreal
  exact (conformal_rank_rounding n α).trans hfrac

end ConformalMeta

#print axioms ConformalMeta.le_empiricalOrder_iff
#print axioms ConformalMeta.empiricalOrder_lt_iff
#print axioms ConformalMeta.empiricalOrder_eq_top_iff
#print axioms ConformalMeta.calibrationCoverageEvent_eq
#print axioms ConformalMeta.measurableSet_calibrationCoverageEvent
#print axioms ConformalMeta.exchangeable_calibrationCoverage_bound
#print axioms ConformalMeta.exchangeable_conformal_nominal

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The finite product of identical score laws is exchangeable. -/
theorem iid_exchangeable {N : ℕ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ExchangeableScoreLaw (Measure.pi (fun _ : Fin N => ρ)) := by
  intro e
  have h := (measurePreserving_piCongrLeft (fun _ : Fin N => ρ) e.symm).map_eq
  have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) e.symm)) =
      (fun (s : Fin N → ℝ) j => s (e j)) := by
    funext s j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin N => ℝ) e.symm s (e j)
    simpa only [Equiv.symm_apply_apply] using hh
  rw [he] at h
  exact h

/-- Coverage event with the test coordinate first and n calibration coordinates. -/
noncomputable def splitCoverageEvent {n : ℕ} (k : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  {z | (z.1 : WithTop ℝ) ≤ empiricalOrder Finset.univ z.2 k}

/-- Inserting the test coordinate into the sample gives its rank as the
number of strictly smaller calibration scores. -/
theorem lowerRank_insertNth {n : ℕ} (i : Fin (n + 1)) (x : ℝ) (s : Fin n → ℝ) :
    lowerRank (i.insertNth x s) i = (Finset.univ.filter (fun j => s j < x)).card := by
  classical
  have hc {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = ∑ j : Fin m, if p j then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter p (fun _ => (1 : ℕ))]
    simp
  unfold lowerRank
  rw [hc, hc, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, lt_self_iff_false,
    if_false, zero_add]

/-- The split event is exactly the preimage of the exchangeable coverage
 event under the measurable equivalence inserting the test observation. -/
theorem splitCoverageEvent_eq_preimage {n : ℕ} (k : ℕ) (hk : 0 < k)
    (i : Fin (n + 1)) :
    splitCoverageEvent (n := n) k =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm ⁻¹'
        calibrationCoverageEvent k i := by
  ext z
  rw [calibrationCoverageEvent_eq k hk i]
  change ((z.1 : WithTop ℝ) ≤ empiricalOrder Finset.univ z.2 k) ↔
    lowerRank ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm z) i < k
  rw [le_empiricalOrder_iff _ _ _ hk]
  change (Finset.univ.filter (fun j : Fin n => z.2 j < z.1)).card < k ↔
    lowerRank (i.insertNth z.1 z.2) i < k
  rw [lowerRank_insertNth]

theorem measurableSet_splitCoverageEvent {n : ℕ} (k : ℕ) (hk : 0 < k) :
    MeasurableSet (splitCoverageEvent (n := n) k) := by
  rw [splitCoverageEvent_eq_preimage k hk (0 : Fin (n + 1))]
  exact (measurableSet_calibrationCoverageEvent k hk _).preimage
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable

/-- IID split-conformal coverage with the calibration vector and the test
 score written as independent random objects. -/
theorem iid_split_conformal_nominal (n : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    1 - α ≤ ((ρ.prod (Measure.pi (fun _ : Fin n => ρ)))
      (splitCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))))).toReal := by
  let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  let i : Fin (n + 1) := 0
  let P : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ => ρ)
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e P (ρ.prod (Measure.pi (fun _ : Fin n => ρ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ρ) i
  have hmap : Measure.map e.symm (ρ.prod (Measure.pi (fun _ : Fin n => ρ))) = P := by
    have h := (e.measurePreserving_symm P).map_eq
    rwa [hp.map_eq] at h
  have hmass : (ρ.prod (Measure.pi (fun _ : Fin n => ρ))) (splitCoverageEvent k) =
      P (calibrationCoverageEvent k i) := by
    rw [splitCoverageEvent_eq_preimage k hk i]
    change (ρ.prod (Measure.pi (fun _ : Fin n => ρ))) (e.symm ⁻¹' calibrationCoverageEvent k i) = _
    rw [← Measure.map_apply e.symm.measurable (measurableSet_calibrationCoverageEvent k hk i), hmap]
  change 1 - α ≤ ((ρ.prod (Measure.pi (fun _ : Fin n => ρ))) (splitCoverageEvent k)).toReal
  rw [hmass]
  exact exchangeable_conformal_nominal P (iid_exchangeable ρ) α hα0 hα1 i

/-- First-order stochastic dominance extends to all real cutoffs and the
 infinite cutoff, at which both probability measures have mass one. -/
theorem fosd_withTop_cutoff (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) (q : WithTop ℝ) :
    ρPseudo {x : ℝ | (x : WithTop ℝ) ≤ q} ≤ ρOracle {x : ℝ | (x : WithTop ℝ) ≤ q} := by
  induction q using WithTop.recTopCoe with
  | top =>
    have he : {x : ℝ | (x : WithTop ℝ) ≤ ⊤} = Set.univ := by ext x; simp
    rw [he, measure_univ, measure_univ]
  | coe q =>
    have he : {x : ℝ | (x : WithTop ℝ) ≤ (q : WithTop ℝ)} = Set.Iic q := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Iic, WithTop.coe_le_coe]
    rw [he]
    exact hF q

/-- Independent oracle test-score coverage dominates pseudo-score coverage
 for any common calibration law, including infinite empirical thresholds. -/
theorem splitCoverage_fosd {n : ℕ} (calLaw : Measure (Fin n → ℝ)) [IsProbabilityMeasure calLaw]
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (k : ℕ) (hk : 0 < k)
    (hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) :
    (ρPseudo.prod calLaw) (splitCoverageEvent k) ≤ (ρOracle.prod calLaw) (splitCoverageEvent k) := by
  have hs := measurableSet_splitCoverageEvent (n := n) k hk
  rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm hs]
  apply lintegral_mono
  intro s
  change ρPseudo {x : ℝ | (x : WithTop ℝ) ≤ empiricalOrder Finset.univ s k} ≤
    ρOracle {x : ℝ | (x : WithTop ℝ) ≤ empiricalOrder Finset.univ s k}
  exact fosd_withTop_cutoff ρOracle ρPseudo hF _

/-- Theorem 1(i), score-law version: IID pseudo-score calibration and an
 independent oracle test score, with first-order stochastic dominance. -/
theorem theorem1i_iid_scores (n : ℕ) (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) :
    1 - α ≤ ((ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
      (splitCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))))).toReal := by
  let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  let calLaw : Measure (Fin n → ℝ) := Measure.pi (fun _ => ρPseudo)
  haveI : IsProbabilityMeasure calLaw := by dsimp [calLaw]; infer_instance
  have h := splitCoverage_fosd calLaw ρOracle ρPseudo k hk hF
  have hreal := ENNReal.toReal_mono (measure_ne_top (ρOracle.prod calLaw) (splitCoverageEvent k)) h
  exact (iid_split_conformal_nominal n ρPseudo α hα0 hα1).trans hreal

end ConformalMeta

#print axioms ConformalMeta.iid_exchangeable
#print axioms ConformalMeta.lowerRank_insertNth
#print axioms ConformalMeta.splitCoverageEvent_eq_preimage
#print axioms ConformalMeta.measurableSet_splitCoverageEvent
#print axioms ConformalMeta.iid_split_conformal_nominal
#print axioms ConformalMeta.fosd_withTop_cutoff
#print axioms ConformalMeta.splitCoverage_fosd
#print axioms ConformalMeta.theorem1i_iid_scores

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators NNReal

/-! Corrected Theorem 1(ii): local coverage and the calibration lower tail.
Reference: Alaa, Ahmad, van der Laan, arXiv:2308.14895v2, Appendix A.3.
The last-crossing premise is explicit here; deriving it from MCX and the
paper's sign-change condition is a separate mathematical obligation. -/

/-- Number of calibration observations strictly below the crossing cutoff. -/
noncomputable def calibrationCount {n : ℕ} (v : ℝ) (s : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter (fun j => s j < v)).card

/-- A real-valued Bernoulli indicator of a strict score cutoff. -/
noncomputable def belowIndicator (v : ℝ) (x : ℝ) : ℝ :=
  (Set.Iio v).indicator (fun _ => 1) x

theorem measurable_belowIndicator (v : ℝ) : Measurable (belowIndicator v) := by
  exact measurable_const.indicator measurableSet_Iio

theorem calibrationCount_eq_sum {n : ℕ} (v : ℝ) (s : Fin n → ℝ) :
    (calibrationCount v s : ℝ) = ∑ j : Fin n, belowIndicator v (s j) := by
  classical
  simp only [belowIndicator, Set.indicator_apply, Set.mem_Iio]
  rw [← Finset.sum_filter (fun j : Fin n => s j < v) (fun _ => (1 : ℝ))]
  simp [calibrationCount]

/-- The event that the empirical threshold is strictly below the cutoff.
The infinite-threshold case is automatically excluded. -/
noncomputable def calibrationBelowEvent {n : ℕ} (k : ℕ) (v : ℝ) : Set (Fin n → ℝ) :=
  {s | empiricalOrder Finset.univ s k < (v : WithTop ℝ)}

theorem calibrationBelowEvent_eq {n : ℕ} (k : ℕ) (hk : 0 < k) (v : ℝ) :
    calibrationBelowEvent (n := n) k v = {s | k ≤ calibrationCount v s} := by
  ext s
  exact empiricalOrder_lt_iff Finset.univ s k hk v

theorem measurableSet_calibrationBelowEvent {n : ℕ} (k : ℕ) (hk : 0 < k) (v : ℝ) :
    MeasurableSet (calibrationBelowEvent (n := n) k v) := by
  have hsum : ∀ t : Finset (Fin n),
      Measurable (fun s : Fin n → ℝ => ∑ j ∈ t, belowIndicator v (s j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
    | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((measurable_belowIndicator v).comp (measurable_pi_apply j)).add ih
  have he : calibrationBelowEvent (n := n) k v =
      {s | (k : ℝ) ≤ ∑ j : Fin n, belowIndicator v (s j)} := by
    rw [calibrationBelowEvent_eq k hk v]
    ext s
    change k ≤ calibrationCount v s ↔ (k : ℝ) ≤ ∑ j : Fin n, belowIndicator v (s j)
    rw [← calibrationCount_eq_sum]
    norm_cast
  rw [he]
  exact measurableSet_le measurable_const (hsum Finset.univ)

/-- The score CDF comparison above the crossing point gives a coverage
transfer with a deficit equal to the probability of a low threshold. -/
theorem splitCoverage_local_fosd {n : ℕ} (calLaw : Measure (Fin n → ℝ))
    [IsProbabilityMeasure calLaw] (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (k : ℕ) (hk : 0 < k) (v : ℝ)
    (hF : ∀ q : ℝ, v ≤ q → ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) :
    (ρPseudo.prod calLaw) (splitCoverageEvent k) ≤
      (ρOracle.prod calLaw) (splitCoverageEvent k) + calLaw (calibrationBelowEvent k v) := by
  classical
  let S := splitCoverageEvent (n := n) k
  let B := calibrationBelowEvent (n := n) k v
  let bad : (Fin n → ℝ) → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hs : MeasurableSet S := measurableSet_splitCoverageEvent k hk
  have hb : MeasurableSet B := measurableSet_calibrationBelowEvent k hk v
  have hbad : (∫⁻ s, bad s ∂calLaw) = calLaw B := by
    change (∫⁻ s, B.indicator (fun _ => (1 : ℝ≥0∞)) s ∂calLaw) = _
    rw [lintegral_indicator hb]
    simp
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun s => ρOracle ((fun x : ℝ => (x, s)) ⁻¹' S)
  let g : (Fin n → ℝ) → ℝ≥0∞ := fun s => ρPseudo ((fun x : ℝ => (x, s)) ⁻¹' S)
  have hf : Measurable f := by
    exact measurable_measure_prodMk_right hs
  have hpoint : ∀ s, g s ≤ f s + bad s := by
    intro s
    let q := empiricalOrder Finset.univ s k
    change ρPseudo {x : ℝ | (x : WithTop ℝ) ≤ q} ≤
      ρOracle {x : ℝ | (x : WithTop ℝ) ≤ q} + bad s
    by_cases hq : q < (v : WithTop ℝ)
    · have hb1 : bad s = 1 := by
        have hm : s ∈ B := hq
        simp [bad, hm]
      rw [hb1]
      have hp : ρPseudo {x : ℝ | (x : WithTop ℝ) ≤ q} ≤ 1 := by
        calc
          _ ≤ ρPseudo Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact hp.trans (by simp)
    · have hb0 : bad s = 0 := by
        have hm : s ∉ B := hq
        simp [bad, hm]
      rw [hb0, add_zero]
      have hlocal : ∀ r : WithTop ℝ, (v : WithTop ℝ) ≤ r →
          ρPseudo {x : ℝ | (x : WithTop ℝ) ≤ r} ≤
            ρOracle {x : ℝ | (x : WithTop ℝ) ≤ r} := by
        intro r hr
        induction r using WithTop.recTopCoe with
        | top =>
          have he : {x : ℝ | (x : WithTop ℝ) ≤ ⊤} = Set.univ := by ext x; simp
          rw [he, measure_univ, measure_univ]
        | coe r =>
          have he : {x : ℝ | (x : WithTop ℝ) ≤ (r : WithTop ℝ)} = Set.Iic r := by
            ext x
            simp only [Set.mem_setOf_eq, Set.mem_Iic, WithTop.coe_le_coe]
          rw [he]
          exact hF r (WithTop.coe_le_coe.mp hr)
      exact hlocal q (le_of_not_gt hq)
  change (ρPseudo.prod calLaw) S ≤ (ρOracle.prod calLaw) S + calLaw B
  rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm hs]
  change (∫⁻ s, g s ∂calLaw) ≤ (∫⁻ s, f s ∂calLaw) + calLaw B
  calc
    (∫⁻ s, g s ∂calLaw) ≤ ∫⁻ s, f s + bad s ∂calLaw := lintegral_mono hpoint
    _ = (∫⁻ s, f s ∂calLaw) + calLaw B := by rw [lintegral_add_left hf bad, hbad]

/-- A strict cutoff indicator has expectation equal to the strict CDF. -/
theorem belowIndicator_integral (ρ : Measure ℝ) (v : ℝ) :
    (∫ x, belowIndicator v x ∂ρ) = (ρ (Set.Iio v)).toReal := by
  simp [belowIndicator, Measure.real, integral_indicator_const, measurableSet_Iio]

/-- Hoeffding for the number of calibration scores strictly below v.
Uses Mathlib's Hoeffding lemma and concentration theorem, not an added axiom.
The margin δ is positive, and the integer cutoff is at least n(p+δ). -/
theorem iid_calibrationBelow_hoeffding (n : ℕ) (hn : 0 < n)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (k : ℕ) (hk : 0 < k)
    (v δ : ℝ) (hδ : 0 ≤ δ)
    (hmargin : (n : ℝ) * ((ρ (Set.Iio v)).toReal + δ) ≤ (k : ℝ)) :
    ((Measure.pi (fun _ : Fin n => ρ)) (calibrationBelowEvent k v)).toReal ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  classical
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ => ρ)
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let p : ℝ := (ρ (Set.Iio v)).toReal
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j s => belowIndicator v (s j)
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun j s => X j s - p
  have hX : ∀ j, Measurable (X j) := fun j =>
    (measurable_belowIndicator v).comp (measurable_pi_apply j)
  have hmean : ∀ j, (∫ s, X j s ∂P) = p := by
    intro j
    have hpj := measurePreserving_eval (fun _ : Fin n => ρ) j
    have hmap : Measure.map (fun s : Fin n → ℝ => s j) P = ρ := hpj.map_eq
    calc
      (∫ s, X j s ∂P) = ∫ x, belowIndicator v x ∂(Measure.map (fun s : Fin n → ℝ => s j) P) := by
        rw [integral_map (measurable_pi_apply j).aemeasurable (measurable_belowIndicator v).aestronglyMeasurable] <;> rfl
      _ = p := by rw [hmap, belowIndicator_integral]
  have hbound : ∀ j, ∀ᵐ s ∂P, X j s ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    filter_upwards [] with s
    by_cases h : s j < v <;> simp [X, belowIndicator, Set.indicator_apply, Set.mem_Iio, h]
  have hInd : iIndepFun Z P := by
    have hm : ∀ j : Fin n, Measurable (fun x : ℝ => belowIndicator v x - p) :=
      fun _ => (measurable_belowIndicator v).sub measurable_const
    exact iIndepFun_pi (μ := fun _ : Fin n => ρ)
      (X := fun _ : Fin n => fun x : ℝ => belowIndicator v x - p)
      (fun j => (hm j).aemeasurable)
  let c : Fin n → ℝ≥0 := fun _ => (1 / 2 : ℝ≥0) ^ 2
  have hSub : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Z j) (c j) P := by
    intro j hj
    have h := hasSubgaussianMGF_of_mem_Icc (hX j).aemeasurable (hbound j)
    rw [hmean j] at h
    simpa [Z, c] using h
  have hHoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hInd hSub
    (ε := (n : ℝ) * δ) (mul_nonneg (by positivity) hδ)
  have hsum : ∀ s : Fin n → ℝ, (∑ j ∈ Finset.univ, Z j s) =
      (calibrationCount v s : ℝ) - (n : ℝ) * p := by
    intro s
    simp only [Z, Finset.sum_sub_distrib]
    rw [calibrationCount_eq_sum]
    simp [X, nsmul_eq_mul]
  have hsubset : calibrationBelowEvent (n := n) k v ⊆
      {s | (n : ℝ) * δ ≤ ∑ j ∈ Finset.univ, Z j s} := by
    intro s hs
    have hc : k ≤ calibrationCount v s :=
      (empiricalOrder_lt_iff Finset.univ s k hk v).mp hs
    have hc' : (k : ℝ) ≤ (calibrationCount v s : ℝ) := by exact_mod_cast hc
    change (n : ℝ) * δ ≤ ∑ j ∈ Finset.univ, Z j s
    rw [hsum]
    change (n : ℝ) * (p + δ) ≤ (k : ℝ) at hmargin
    linarith
  have hmass := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (μ := P) hsubset)
  have hcSum : ((∑ j ∈ (Finset.univ : Finset (Fin n)), c j : ℝ≥0) : ℝ) = (n : ℝ) / 4 := by
    simp [c, nsmul_eq_mul] <;> ring
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hexp : -((n : ℝ) * δ) ^ 2 / (2 * ((n : ℝ) / 4)) = -2 * (n : ℝ) * δ ^ 2 := by
    field_simp [hnR] <;> ring
  have hHoeff' : (P {s | (n : ℝ) * δ ≤ ∑ j ∈ Finset.univ, Z j s}).toReal ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    change (P {s | (n : ℝ) * δ ≤ ∑ j ∈ Finset.univ, Z j s}).toReal ≤ _ at hHoeff ⊢
    rw [hcSum, hexp] at hHoeff
    exact hHoeff
  exact hmass.trans hHoeff'

/-- The score-law coverage statement of corrected Theorem 1(ii), assuming
an explicit crossing cutoff above which the local CDF comparison holds.
The nominal threshold αStar is exactly 1 minus the pseudo-score CDF at v. -/
theorem theorem1ii_iid_scores_of_local_fosd (n : ℕ) (hn : 0 < n)
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (v α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hgap : α < 1 - (ρPseudo (Set.Iic v)).toReal)
    (hF : ∀ q : ℝ, v ≤ q → ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q)) :
    1 - α - Real.exp (-2 * (n : ℝ) * (1 - (ρPseudo (Set.Iic v)).toReal - α) ^ 2) ≤
      ((ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
        (splitCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))))).toReal := by
  let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ => ρPseudo)
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let δ : ℝ := 1 - (ρPseudo (Set.Iic v)).toReal - α
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hp : (ρPseudo (Set.Iio v)).toReal ≤ (ρPseudo (Set.Iic v)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ h => le_of_lt h))
  have hkreal : ((n : ℝ) + 1) * (1 - α) ≤ (k : ℝ) := Nat.le_ceil _
  have hm : (n : ℝ) * ((ρPseudo (Set.Iio v)).toReal + δ) ≤ (k : ℝ) := by
    calc
      _ ≤ (n : ℝ) * (1 - α) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [δ]
        linarith
      _ ≤ ((n : ℝ) + 1) * (1 - α) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := hkreal
  have hbad := iid_calibrationBelow_hoeffding n hn ρPseudo k hk v δ hδ hm
  have hcov := iid_split_conformal_nominal n ρPseudo α hα0 hα1
  have htransfer := splitCoverage_local_fosd P ρOracle ρPseudo k hk v hF
  have ht := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top (ρOracle.prod P) _, measure_ne_top P _⟩) htransfer
  rw [ENNReal.toReal_add (measure_ne_top (ρOracle.prod P) _) (measure_ne_top P _)] at ht
  change 1 - α ≤ ((ρPseudo.prod P) (splitCoverageEvent k)).toReal at hcov
  change (P (calibrationBelowEvent k v)).toReal ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) at hbad
  change 1 - α - Real.exp (-2 * (n : ℝ) * δ ^ 2) ≤
    ((ρOracle.prod P) (splitCoverageEvent k)).toReal
  linarith

end ConformalMeta

#print axioms ConformalMeta.measurable_belowIndicator
#print axioms ConformalMeta.calibrationCount_eq_sum
#print axioms ConformalMeta.calibrationBelowEvent_eq
#print axioms ConformalMeta.measurableSet_calibrationBelowEvent
#print axioms ConformalMeta.splitCoverage_local_fosd
#print axioms ConformalMeta.belowIndicator_integral
#print axioms ConformalMeta.iid_calibrationBelow_hoeffding
#print axioms ConformalMeta.theorem1ii_iid_scores_of_local_fosd

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! Appendix A.1, Lemma A4: finite sign changes and the last CDF crossing.
The signed-tail integral hypothesis is the intermediate condition (*) in the
paper, not a replacement for increasing convex dominance. -/

/-- An increasing chain in s, starting at x, with n strict sign changes.
Zero values are excluded. -/
def AlternatingFrom (f : ℝ → ℝ) (s : Set ℝ) : ℕ → ℝ → Prop
  | 0, x => x ∈ s ∧ f x ≠ 0
  | n + 1, x => x ∈ s ∧ ∃ y, x < y ∧ f x * f y < 0 ∧ AlternatingFrom f s n y

/-- Uniform finite bound on the number of strict sign changes. -/
def FiniteSignChanges (f : ℝ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ x : ℝ, ¬ AlternatingFrom f Set.univ N x

/-- Alternating chains on a subset are also chains on the whole line. -/
theorem alternatingFrom_univ (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (x : ℝ)
    (h : AlternatingFrom f s n x) : AlternatingFrom f Set.univ n x := by
  induction n generalizing x with
  | zero =>
    exact ⟨Set.mem_univ x, h.2⟩
  | succ n ih =>
    obtain ⟨_, y, hxy, hsign, hy⟩ := h
    exact ⟨Set.mem_univ x, y, hxy, hsign, ih y hy⟩

/-- If both signs occur strictly above every point of s, arbitrary long
alternating chains can be constructed inside s. -/
theorem alternatingFrom_of_cofinal_signs (f : ℝ → ℝ) (s : Set ℝ)
    (hpos : ∀ x ∈ s, ∃ y ∈ s, x < y ∧ 0 < f y)
    (hneg : ∀ x ∈ s, ∃ y ∈ s, x < y ∧ f y < 0)
    (n : ℕ) (x : ℝ) (hx : x ∈ s) (hx0 : f x ≠ 0) :
    AlternatingFrom f s n x := by
  induction n generalizing x with
  | zero => exact ⟨hx, hx0⟩
  | succ n ih =>
    rcases lt_or_gt_of_ne hx0 with h | h
    · obtain ⟨y, hy, hxy, hypos⟩ := hpos x hx
      exact ⟨hx, y, hxy, mul_neg_of_neg_of_pos h hypos, ih y hy (ne_of_gt hypos)⟩
    · obtain ⟨y, hy, hxy, hyneg⟩ := hneg x hx
      exact ⟨hx, y, hxy, mul_neg_of_pos_of_neg h hyneg, ih y hy (ne_of_lt hyneg)⟩

/-- In any nonempty subset, finite sign changes imply an eventual weak sign
in the relative order. Applies both to the whole line and to a left ray. -/
theorem finiteSignChanges_eventual_sign (f : ℝ → ℝ) (s : Set ℝ)
    (hs : s.Nonempty) (hf : FiniteSignChanges f) :
    ∃ x ∈ s, (∀ y ∈ s, x < y → f y ≤ 0) ∨
      (∀ y ∈ s, x < y → 0 ≤ f y) := by
  classical
  by_contra h
  push_neg at h
  have hp : ∀ x ∈ s, ∃ y ∈ s, x < y ∧ 0 < f y := by
    intro x hx
    exact (h x hx).1
  have hn : ∀ x ∈ s, ∃ y ∈ s, x < y ∧ f y < 0 := by
    intro x hx
    exact (h x hx).2
  obtain ⟨N, hN⟩ := hf
  obtain ⟨a, ha⟩ := hs
  obtain ⟨x, hx, _, hxpos⟩ := hp a ha
  exact hN x (alternatingFrom_univ f s N x
    (alternatingFrom_of_cofinal_signs f s hp hn N x hx (ne_of_gt hxpos)))

/-- A positive value of a right-continuous function persists on an open
interval immediately to its right. -/
theorem right_positive_interval (f : ℝ → ℝ) (t : ℝ)
    (hc : ContinuousWithinAt f (Set.Ici t) t) (ht : 0 < f t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Set.Ioo t (t + δ), 0 < f u := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hc (f t) ht
  refine ⟨δ, hδ, ?_⟩
  intro u hu
  have hud : dist u t < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu.1))]
    linarith [hu.2]
  have hdist := hclose (show u ∈ Set.Ici t from le_of_lt hu.1) hud
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).1]

/-- The signed-tail inequality excludes a strictly positive starting value
followed by a nonnegative tail. The finite-integral hypothesis is essential. -/
theorem no_positive_tail (f : ℝ → ℝ)
    (hr : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (hi : ∀ t, IntegrableOn f (Set.Ioi t))
    (hint : ∀ t, (∫ u in Set.Ioi t, f u) ≤ 0)
    (t : ℝ) (ht : 0 < f t) (hn : ∀ u, t < u → 0 ≤ f u) : False := by
  obtain ⟨δ, hδ, hpos⟩ := right_positive_interval f t (hr t) ht
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi t)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi t))] with u hu
    exact hn u hu
  have hsubset : Set.Ioo t (t + δ) ⊆ Function.support f ∩ Set.Ioi t := by
    intro u hu
    exact ⟨ne_of_gt (hpos u hu), hu.1⟩
  have hvol : 0 < volume (Set.Ioo t (t + δ)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hmass : 0 < volume (Function.support f ∩ Set.Ioi t) :=
    hvol.trans_le (measure_mono hsubset)
  have hp := (setIntegral_pos_iff_support_of_nonneg_ae hae (hi t)).mpr hmass
  exact (not_lt_of_ge (hint t)) hp

/-- The last crossing lemma at the level of two real CDF functions.
The conclusion treats the no-crossing case separately; otherwise it identifies
exactly the supremum of points where F exceeds G. -/
theorem last_crossing_of_signed_tail (F G : ℝ → ℝ)
    (hFm : Monotone F) (hGm : Monotone G)
    (hF1 : ∀ t, F t ≤ 1) (hG1 : ∀ t, G t ≤ 1)
    (hr : ∀ t, ContinuousWithinAt (fun u => F u - G u) (Set.Ici t) t)
    (hi : ∀ t, IntegrableOn (fun u => F u - G u) (Set.Ioi t))
    (hint : ∀ t, (∫ u in Set.Ioi t, (F u - G u)) ≤ 0)
    (hsign : FiniteSignChanges (fun u => F u - G u)) :
    (∀ u, F u ≤ G u) ∨
      (∃ v : ℝ, v = sSup {u : ℝ | G u < F u} ∧ F v < 1 ∧
        ∀ u, v ≤ u → F u ≤ G u) := by
  let d : ℝ → ℝ := fun u => F u - G u
  have hno (t : ℝ) (ht : 0 < d t) (hn : ∀ u, t < u → 0 ≤ d u) : False :=
    no_positive_tail d hr hi hint t ht hn
  obtain ⟨w, _, hw⟩ := finiteSignChanges_eventual_sign d Set.univ ⟨0, Set.mem_univ 0⟩ hsign
  have htail : ∀ u, w < u → F u ≤ G u := by
    intro u hu
    rcases hw with hneg | hpos
    · exact sub_nonpos.mp (hneg u (Set.mem_univ u) hu)
    · by_contra h
      have hup : 0 < d u := sub_pos.mpr (lt_of_not_ge h)
      exact hno u hup (fun z hz => hpos z (Set.mem_univ z) (hu.trans hz))
  by_cases hglobal : ∀ u, F u ≤ G u
  · exact Or.inl hglobal
  right
  let B : Set ℝ := {u | G u < F u}
  have hB : B.Nonempty := by
    push_neg at hglobal
    exact hglobal
  have hbound : BddAbove B := by
    refine ⟨w, ?_⟩
    intro u hu
    exact le_of_not_gt (fun hwu => (not_lt_of_ge (htail u hwu)) hu)
  let v := sSup B
  have hafter : ∀ u, v < u → F u ≤ G u := by
    intro u hu
    by_contra h
    exact (not_le_of_gt hu) (le_csSup hbound (show u ∈ B from lt_of_not_ge h))
  have hvle : F v ≤ G v := by
    by_contra h
    have hp : 0 < d v := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨δ, hδ, hpos⟩ := right_positive_interval d v (hr v) hp
    have hz : v + δ / 2 ∈ Set.Ioo v (v + δ) := ⟨by linarith, by linarith⟩
    have hn := hafter (v + δ / 2) hz.1
    have hpos' := hpos _ hz
    change 0 < F (v + δ / 2) - G (v + δ / 2) at hpos'
    linarith
  have hclosed : ∀ u, v ≤ u → F u ≤ G u := by
    intro u hu
    rcases eq_or_lt_of_le hu with h | h
    · exact h ▸ hvle
    · exact hafter u h
  have hvlt : F v < 1 := by
    by_contra h
    have hfv : F v = 1 := le_antisymm (hF1 v) (le_of_not_gt h)
    have hgv : G v = 1 := le_antisymm (hG1 v) (by simpa only [hfv] using hvle)
    have hzero : ∀ u, v ≤ u → d u = 0 := by
      intro u hu
      have hf : F u = 1 := le_antisymm (hF1 u) (by simpa only [hfv] using hFm hu)
      have hg : G u = 1 := le_antisymm (hG1 u) (by simpa only [hgv] using hGm hu)
      simp [d, hf, hg]
    obtain ⟨x, hx, hxsign⟩ := finiteSignChanges_eventual_sign d (Set.Iio v)
      ⟨v - 1, by change v - 1 < v; linarith⟩ hsign
    have hxv : x < v := hx
    obtain ⟨t, htB, hxt⟩ := exists_lt_of_lt_csSup hB hxv
    have htlt : t < v := by
      have htv : t ≤ v := le_csSup hbound htB
      rcases eq_or_lt_of_le htv with he | hl
      · exact False.elim ((not_lt_of_ge (hclosed t (le_of_eq he.symm))) htB)
      · exact hl
    have htpos : 0 < d t := sub_pos.mpr htB
    rcases hxsign with hneg | hpos
    · exact (not_lt_of_ge (hneg t htlt hxt)) htpos
    · apply hno t htpos
      intro u hu
      by_cases huv : u < v
      · exact hpos u huv (hxt.trans hu)
      · exact le_of_eq (hzero u (le_of_not_gt huv)).symm
  exact ⟨v, rfl, hvlt, hclosed⟩

/-- CDFs inherit right continuity and the abstract crossing conclusion.
The signed-tail condition (*) is kept explicit in this intermediate theorem. -/
theorem cdf_last_crossing_of_signed_tail (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hi : ∀ t, IntegrableOn (fun u => cdf ρPseudo u - cdf ρOracle u) (Set.Ioi t))
    (hint : ∀ t, (∫ u in Set.Ioi t, (cdf ρPseudo u - cdf ρOracle u)) ≤ 0)
    (hsign : FiniteSignChanges (fun u => cdf ρPseudo u - cdf ρOracle u)) :
    (∀ u, cdf ρPseudo u ≤ cdf ρOracle u) ∨
      (∃ v : ℝ, v = sSup {u : ℝ | cdf ρOracle u < cdf ρPseudo u} ∧
        cdf ρPseudo v < 1 ∧ ∀ u, v ≤ u → cdf ρPseudo u ≤ cdf ρOracle u) := by
  have hr : ∀ t, ContinuousWithinAt (fun u => cdf ρPseudo u - cdf ρOracle u) (Set.Ici t) t := by
    intro t
    exact ((cdf ρPseudo).right_continuous t).sub ((cdf ρOracle).right_continuous t)
  exact last_crossing_of_signed_tail (cdf ρPseudo) (cdf ρOracle)
    (monotone_cdf ρPseudo) (monotone_cdf ρOracle) (cdf_le_one ρPseudo) (cdf_le_one ρOracle)
    hr hi hint hsign

end ConformalMeta

#print axioms ConformalMeta.alternatingFrom_univ
#print axioms ConformalMeta.alternatingFrom_of_cofinal_signs
#print axioms ConformalMeta.finiteSignChanges_eventual_sign
#print axioms ConformalMeta.right_positive_interval
#print axioms ConformalMeta.no_positive_tail
#print axioms ConformalMeta.last_crossing_of_signed_tail
#print axioms ConformalMeta.cdf_last_crossing_of_signed_tail

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Corrected Theorem 1(ii) for IID score laws, starting from the explicit
signed-tail integral condition in Lemma A4. The no-crossing case takes
αStar = 1 and in fact satisfies the stronger zero-slack FOSD theorem. -/
theorem theorem1ii_iid_scores_of_signed_tail (n : ℕ) (hn : 0 < n)
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hi : ∀ t, IntegrableOn (fun u => cdf ρPseudo u - cdf ρOracle u) (Set.Ioi t))
    (hint : ∀ t, (∫ u in Set.Ioi t, (cdf ρPseudo u - cdf ρOracle u)) ≤ 0)
    (hsign : FiniteSignChanges (fun u => cdf ρPseudo u - cdf ρOracle u)) :
    ∃ αStar : ℝ, 0 < αStar ∧ αStar ≤ 1 ∧ ∀ α : ℝ, 0 < α → α < αStar →
      1 - α - Real.exp (-2 * (n : ℝ) * (αStar - α) ^ 2) ≤
        ((ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
          (splitCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))))).toReal := by
  rcases cdf_last_crossing_of_signed_tail ρOracle ρPseudo hi hint hsign with h | h
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    intro α hα0 hα1
    have hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q) := by
      intro q
      rw [← ofReal_cdf ρPseudo q, ← ofReal_cdf ρOracle q]
      exact ENNReal.ofReal_le_ofReal (h q)
    have hc := theorem1i_iid_scores n ρOracle ρPseudo α (le_of_lt hα0) hα1 hF
    linarith [Real.exp_pos (-2 * (n : ℝ) * (1 - α) ^ 2)]
  · obtain ⟨v, _, hv, hlocal⟩ := h
    have he : cdf ρPseudo v = (ρPseudo (Set.Iic v)).toReal := cdf_eq_real ρPseudo v
    have hF : ∀ q : ℝ, v ≤ q → ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q) := by
      intro q hq
      rw [← ofReal_cdf ρPseudo q, ← ofReal_cdf ρOracle q]
      exact ENNReal.ofReal_le_ofReal (hlocal q hq)
    refine ⟨1 - (ρPseudo (Set.Iic v)).toReal, ?_, ?_, ?_⟩
    · linarith
    · linarith [ENNReal.toReal_nonneg (a := ρPseudo (Set.Iic v))]
    · intro α hα0 hαstar
      have hα1 : α < 1 := by
        have hn := ENNReal.toReal_nonneg (a := ρPseudo (Set.Iic v))
        linarith
      exact theorem1ii_iid_scores_of_local_fosd n hn ρOracle ρPseudo v α
        (le_of_lt hα0) hα1 hαstar hF

end ConformalMeta

#print axioms ConformalMeta.theorem1ii_iid_scores_of_signed_tail

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Finite first absolute moment implies integrability of every stop-loss payoff. -/
theorem integrable_stopLoss (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun x : ℝ => x) ρ) (k : ℝ) :
    Integrable (fun x : ℝ => max (x - k) 0) ρ := by
  have hd : Integrable (fun x : ℝ => x - k) ρ := hi.sub (integrable_const k)
  have hm := (stopLoss_properties k).1
  apply hd.abs.mono_nonneg hm.aestronglyMeasurable
  · exact Eventually.of_forall (fun x => le_max_right (x - k) 0)
  · exact Eventually.of_forall (fun x => max_le (le_abs_self (x - k)) (abs_nonneg _))

/-- The shifted layer-cake formula transported to the actual upper half-line. -/
theorem stopLoss_eq_tail_lintegral (ρ : Measure ℝ) (k : ℝ) :
    (∫⁻ x, ENNReal.ofReal (max (x - k) 0) ∂ρ) =
      ∫⁻ t in Set.Ioi k, ρ (Set.Ioi t) := by
  have hm : Measurable (fun t : ℝ => ρ (Set.Ioi t)) := by
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (fun x hx => lt_of_le_of_lt hab hx)
  have hp : MeasurePreserving (fun s : ℝ => s + k) volume volume :=
    measurePreserving_add_right volume k
  have he : (fun s : ℝ => s + k) ⁻¹' Set.Ioi k = Set.Ioi (0 : ℝ) := by
    ext s
    change (k < s + k) ↔ 0 < s
    constructor <;> intro h <;> linarith
  have ht := hp.setLIntegral_comp_preimage (s := Set.Ioi k) measurableSet_Ioi hm
  rw [he] at ht
  calc
    (∫⁻ x, ENNReal.ofReal (max (x - k) 0) ∂ρ) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ρ {x : ℝ | k + s < x} := by
      simpa only [id_eq] using (stopLoss_eq_shifted_tail ρ id measurable_id k)
    _ =
        ∫⁻ s in Set.Ioi (0 : ℝ), ρ (Set.Ioi (s + k)) := by
      apply lintegral_congr
      intro s
      rw [add_comm k s] <;> rfl
    _ = ∫⁻ t in Set.Ioi k, ρ (Set.Ioi t) := ht

/-- Real upper-tail probability is the complement of the CDF. -/
theorem real_tail_eq_one_sub_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    ρ.real (Set.Ioi t) = 1 - cdf ρ t := by
  have he : (Set.Iic t)ᶜ = Set.Ioi t := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ioi, not_le]
  rw [← he, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real] <;> rfl

/-- Under a finite first moment, upper-tail probabilities are integrable on
all upper half-lines and their integrals equal stop-loss expectations. -/
theorem integrable_tail_and_stopLoss (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun x : ℝ => x) ρ) (k : ℝ) :
    IntegrableOn (fun t : ℝ => ρ.real (Set.Ioi t)) (Set.Ioi k) ∧
      (∫ t in Set.Ioi k, ρ.real (Set.Ioi t)) = ∫ x, max (x - k) 0 ∂ρ := by
  have hstop := integrable_stopLoss ρ hi k
  have hn : 0 ≤ᵐ[ρ] (fun x : ℝ => max (x - k) 0) :=
    Eventually.of_forall (fun x => le_max_right (x - k) 0)
  have hfin := (hasFiniteIntegral_iff_ofReal hn).mp hstop.hasFiniteIntegral
  have htailfin : (∫⁻ t in Set.Ioi k, ρ (Set.Ioi t)) ≠ ⊤ := by
    rw [← stopLoss_eq_tail_lintegral ρ k]
    exact ne_of_lt hfin
  have hm : Measurable (fun t : ℝ => ρ (Set.Ioi t)) := by
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (fun x hx => lt_of_le_of_lt hab hx)
  have hti : IntegrableOn (fun t : ℝ => ρ.real (Set.Ioi t)) (Set.Ioi k) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable htailfin
  refine ⟨hti, ?_⟩
  have htn : 0 ≤ᵐ[volume.restrict (Set.Ioi k)] (fun t : ℝ => ρ.real (Set.Ioi t)) :=
    Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  rw [integral_eq_lintegral_of_nonneg_ae htn hti.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hn hstop.aestronglyMeasurable,
    stopLoss_eq_tail_lintegral ρ k]
  congr 1
  apply lintegral_congr
  intro t
  exact ofReal_measureReal

/-- Lemma A4's signed-tail hypothesis is a consequence of increasing convex
order and finite first moments. Both integrability and the sign are proved. -/
theorem signed_tail_of_finite_mcx (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id) :
    (∀ t, IntegrableOn (fun u => cdf ρPseudo u - cdf ρOracle u) (Set.Ioi t)) ∧
      (∀ t, (∫ u in Set.Ioi t, (cdf ρPseudo u - cdf ρOracle u)) ≤ 0) := by
  have he : (fun u => cdf ρPseudo u - cdf ρOracle u) =
      (fun u => ρOracle.real (Set.Ioi u) - ρPseudo.real (Set.Ioi u)) := by
    funext u
    rw [real_tail_eq_one_sub_cdf, real_tail_eq_one_sub_cdf]
    ring
  constructor
  · intro t
    rw [he]
    exact (integrable_tail_and_stopLoss ρOracle hiO t).1.sub
      (integrable_tail_and_stopLoss ρPseudo hiP t).1
  · intro t
    obtain ⟨hO, eO⟩ := integrable_tail_and_stopLoss ρOracle hiO t
    obtain ⟨hP, eP⟩ := integrable_tail_and_stopLoss ρPseudo hiP t
    obtain ⟨hm, hmono, hc⟩ := stopLoss_properties t
    have hle := hmcx (fun x => max (x - t) 0) hm hmono hc
      (integrable_stopLoss ρOracle hiO t) (integrable_stopLoss ρPseudo hiP t)
    rw [he, integral_sub hO hP, eO, eP]
    exact sub_nonpos.mpr hle

/-- Lemma A4 under finite first moments, increasing convex order and finitely
many sign changes, including the separate globally ordered case. -/
theorem cdf_last_crossing_of_mcx (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hsign : FiniteSignChanges (fun u => cdf ρPseudo u - cdf ρOracle u)) :
    (∀ u, cdf ρPseudo u ≤ cdf ρOracle u) ∨
      (∃ v : ℝ, v = sSup {u : ℝ | cdf ρOracle u < cdf ρPseudo u} ∧
        cdf ρPseudo v < 1 ∧ ∀ u, v ≤ u → cdf ρPseudo u ≤ cdf ρOracle u) := by
  obtain ⟨hi, hint⟩ := signed_tail_of_finite_mcx ρOracle ρPseudo hiO hiP hmcx
  exact cdf_last_crossing_of_signed_tail ρOracle ρPseudo hi hint hsign

/-- Corrected Theorem 1(ii) at the IID score-law level, without an assumed
signed-tail inequality or assumed local FOSD. -/
theorem theorem1ii_iid_scores_of_mcx (n : ℕ) (hn : 0 < n)
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hsign : FiniteSignChanges (fun u => cdf ρPseudo u - cdf ρOracle u)) :
    ∃ αStar : ℝ, 0 < αStar ∧ αStar ≤ 1 ∧ ∀ α : ℝ, 0 < α → α < αStar →
      1 - α - Real.exp (-2 * (n : ℝ) * (αStar - α) ^ 2) ≤
        ((ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
          (splitCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))))).toReal := by
  obtain ⟨hi, hint⟩ := signed_tail_of_finite_mcx ρOracle ρPseudo hiO hiP hmcx
  exact theorem1ii_iid_scores_of_signed_tail n hn ρOracle ρPseudo hi hint hsign

end ConformalMeta

#print axioms ConformalMeta.integrable_stopLoss
#print axioms ConformalMeta.stopLoss_eq_tail_lintegral
#print axioms ConformalMeta.real_tail_eq_one_sub_cdf
#print axioms ConformalMeta.integrable_tail_and_stopLoss
#print axioms ConformalMeta.signed_tail_of_finite_mcx
#print axioms ConformalMeta.cdf_last_crossing_of_mcx
#print axioms ConformalMeta.theorem1ii_iid_scores_of_mcx

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-! Theorem 3 (arXiv:2308.14895v2, Appendix A.5, equation A.32).
This section proves the deterministic/measure-theoretic tail bound and
Lipschitz estimates. IID strong-law consistency and the final asymptotic
integration argument are separate proof obligations. -/

noncomputable def populationStopLoss (ρ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (x - t) 0 ∂ρ

noncomputable def empiricalStopLoss {n : ℕ} (s : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin n, max (s i - t) 0) / (n : ℝ)

/-- Finite-threshold version of equation A.32. Here q is the calibration
quantile; the connection to empiricalOrder and its infinite case is separate. -/
noncomputable def superquantileRadius {n : ℕ} (s : Fin n → ℝ) (α q : ℝ) : ℝ :=
  q + empiricalStopLoss s q / α

/-- The positive-part payoff is one-sided 1-Lipschitz in its cutoff. -/
theorem stopLoss_cutoff_le (x t u : ℝ) :
    max (x - t) 0 ≤ max (x - u) 0 + |t - u| := by
  apply max_le
  · linarith [le_max_left (x - u) 0, neg_abs_le (t - u)]
  · exact add_nonneg (le_max_right (x - u) 0) (abs_nonneg _)

/-- The population stop-loss function is 1-Lipschitz for an integrable law. -/
theorem populationStopLoss_lipschitz (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun x : ℝ => x) ρ) (t u : ℝ) :
    |populationStopLoss ρ t - populationStopLoss ρ u| ≤ |t - u| := by
  have h (a b : ℝ) : populationStopLoss ρ a ≤ populationStopLoss ρ b + |a - b| := by
    have hA := integrable_stopLoss ρ hi a
    have hB := integrable_stopLoss ρ hi b
    have hC : Integrable (fun _ : ℝ => |a - b|) ρ := integrable_const _
    have hle := integral_mono_ae hA (hB.add hC)
      (Eventually.of_forall (fun x => stopLoss_cutoff_le x a b))
    change (∫ x, max (x - a) 0 ∂ρ) ≤ ∫ x, (max (x - b) 0 + |a - b|) ∂ρ at hle
    rw [integral_add hB hC] at hle
    simpa [populationStopLoss] using hle
  apply abs_le.mpr
  constructor
  · have hrev := h u t
    rw [abs_sub_comm u t] at hrev
    linarith
  · linarith [h t u]

/-- The empirical stop-loss function is 1-Lipschitz for every nonempty sample. -/
theorem empiricalStopLoss_lipschitz {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ) (t u : ℝ) :
    |empiricalStopLoss s t - empiricalStopLoss s u| ≤ |t - u| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h (a b : ℝ) : empiricalStopLoss s a ≤ empiricalStopLoss s b + |a - b| := by
    have hs : (∑ i : Fin n, max (s i - a) 0) ≤
        ∑ i : Fin n, (max (s i - b) 0 + |a - b|) := by
      exact Finset.sum_le_sum (fun i _ => stopLoss_cutoff_le (s i) a b)
    rw [Finset.sum_add_distrib] at hs
    have hc : (∑ _i : Fin n, |a - b|) = (n : ℝ) * |a - b| := by
      simp [nsmul_eq_mul]
    rw [hc] at hs
    unfold empiricalStopLoss
    apply (div_le_iff₀ hnR).2
    calc
      (∑ i : Fin n, max (s i - a) 0) ≤
          (∑ i : Fin n, max (s i - b) 0) + (n : ℝ) * |a - b| := hs
      _ = ((∑ i : Fin n, max (s i - b) 0) / (n : ℝ) + |a - b|) * (n : ℝ) := by
        field_simp [ne_of_gt hnR]
  apply abs_le.mpr
  constructor
  · have hrev := h u t
    rw [abs_sub_comm u t] at hrev
    linarith
  · linarith [h t u]

/-- The population stop-loss function is nonincreasing in its cutoff. -/
theorem populationStopLoss_antitone (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun x : ℝ => x) ρ) : Antitone (populationStopLoss ρ) := by
  intro t u htu
  unfold populationStopLoss
  apply integral_mono_ae (integrable_stopLoss ρ hi u) (integrable_stopLoss ρ hi t)
  exact Eventually.of_forall (fun x => max_le_max (sub_le_sub_left htu x) le_rfl)

/-- Stop-loss version of Markov's inequality (Theorem 3, Step 1). -/
theorem tail_le_stopLoss_div (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun x : ℝ => x) ρ) (t q : ℝ) (htq : t < q) :
    ρ.real (Set.Ioi q) ≤ populationStopLoss ρ t / (q - t) := by
  let f : ℝ → ℝ := (Set.Ioi q).indicator (fun _ => q - t)
  have hf : Integrable f ρ := (integrable_const (q - t)).indicator measurableSet_Ioi
  have hle : ∀ x : ℝ, f x ≤ max (x - t) 0 := by
    intro x
    by_cases hx : q < x
    · simp only [f, Set.indicator_of_mem (show x ∈ Set.Ioi q from hx)]
      linarith [le_max_left (x - t) 0]
    · simp only [f, Set.indicator_of_notMem (show x ∉ Set.Ioi q from hx)]
      exact le_max_right _ _
  have h := integral_mono_ae hf (integrable_stopLoss ρ hi t) (Eventually.of_forall hle)
  have he : (∫ x, f x ∂ρ) = ρ.real (Set.Ioi q) * (q - t) := by
    simp [f, Measure.real, integral_indicator_const, measurableSet_Ioi, smul_eq_mul]
  rw [he] at h
  exact (le_div_iff₀ (sub_pos.mpr htq)).2 h

/-- MCX gives the comparison of population stop-loss functions used in Theorem 3. -/
theorem populationStopLoss_mcx (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id) (q : ℝ) :
    populationStopLoss ρOracle q ≤ populationStopLoss ρPseudo q := by
  obtain ⟨hm, hmono, hc⟩ := stopLoss_properties q
  exact hmcx (fun x => max (x - q) 0) hm hmono hc
    (integrable_stopLoss ρOracle hiO q) (integrable_stopLoss ρPseudo hiP q)

/-- The conditional-on-calibration tail bound (dagger) in Theorem 3,
expressed at a fixed sample and finite calibration quantile q. -/
theorem superquantile_tail_bound {n : ℕ} (s : Fin n → ℝ)
    (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (α q : ℝ) (hα : 0 < α) (hμ : 0 < empiricalStopLoss s q) :
    ρOracle.real (Set.Ioi (superquantileRadius s α q)) ≤
      α * populationStopLoss ρPseudo q / empiricalStopLoss s q := by
  have hq : q < superquantileRadius s α q := by
    unfold superquantileRadius
    linarith [div_pos hμ hα]
  have hcompare := populationStopLoss_mcx ρOracle ρPseudo hiO hiP hmcx q
  calc
    ρOracle.real (Set.Ioi (superquantileRadius s α q)) ≤
        populationStopLoss ρOracle q / (superquantileRadius s α q - q) :=
      tail_le_stopLoss_div ρOracle hiO q _ hq
    _ ≤ populationStopLoss ρPseudo q / (superquantileRadius s α q - q) :=
      div_le_div_of_nonneg_right hcompare (sub_nonneg.mpr (le_of_lt hq))
    _ = α * populationStopLoss ρPseudo q / empiricalStopLoss s q := by
      unfold superquantileRadius
      rw [add_sub_cancel_left]
      field_simp [ne_of_gt hα, ne_of_gt hμ]

/-- If the empirical stop loss is within an absolute error ε of the population
value, and the population value is bounded below by m > ε, the ratio admits
an explicit deterministic bound. This will be used with uniform convergence. -/
theorem stopLoss_ratio_le (a b m ε : ℝ) (hε : 0 ≤ ε) (hm : ε < m)
    (ha : m ≤ a) (hab : |a - b| ≤ ε) : 0 < b ∧ a / b ≤ m / (m - ε) := by
  have hdiff : a - b ≤ ε := (abs_le.mp hab).2
  have hb : 0 < b := by linarith
  refine ⟨hb, ?_⟩
  apply (div_le_div_iff₀ hb (sub_pos.mpr hm)).2
  have hm0 : 0 ≤ m := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) hε,
    mul_nonneg hm0 (show 0 ≤ b - a + ε by linarith)]

end ConformalMeta

#print axioms ConformalMeta.stopLoss_cutoff_le
#print axioms ConformalMeta.populationStopLoss_lipschitz
#print axioms ConformalMeta.empiricalStopLoss_lipschitz
#print axioms ConformalMeta.populationStopLoss_antitone
#print axioms ConformalMeta.tail_le_stopLoss_div
#print axioms ConformalMeta.populationStopLoss_mcx
#print axioms ConformalMeta.superquantile_tail_bound
#print axioms ConformalMeta.stopLoss_ratio_le

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-! Theorem 3, Step 2: pointwise strong law and compact uniform convergence.
The same probability-one event works for all compact sets, since only the
countable collection of rational cutoffs is used in the strong law. -/

/-- Strong law for stop-loss averages at any fixed real cutoff. The score
sequence has common law ρ and is pairwise independent (IID suffices). -/
theorem empiricalStopLoss_ae_tendsto_fixed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (X : ℕ → Ω → ℝ)
    (hi : Integrable (fun x : ℝ => x) ρ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρ) (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      empiricalStopLoss (fun i : Fin n => X i.val ω) t)
      atTop (nhds (populationStopLoss ρ t)) := by
  let g : ℝ → ℝ := fun x => max (x - t) 0
  have hg : Measurable g := by fun_prop
  let Z : ℕ → Ω → ℝ := fun i => g ∘ X i
  have hZlaw (i : ℕ) : IdentDistrib (Z i) g P ρ := by
    simpa only [Z, Function.comp_id] using (hlaw i).comp hg
  have hZi : Integrable (Z 0) P :=
    (hZlaw 0).integrable_iff.mpr (integrable_stopLoss ρ hi t)
  have hZind : Pairwise (Function.onFun (fun (f h : Ω → ℝ) => IndepFun f h P) Z) := by
    intro i j hij
    exact (hind hij).comp hg hg
  have hZident : ∀ i, IdentDistrib (Z i) (Z 0) P P :=
    fun i => (hZlaw i).trans (hZlaw 0).symm
  have hS := strong_law_ae_real Z hZi hZind hZident
  have hmean : (∫ ω, Z 0 ω ∂P) = populationStopLoss ρ t :=
    (hZlaw 0).integral_eq
  rw [hmean] at hS
  filter_upwards [hS] with ω hω
  have he : (fun n : ℕ => empiricalStopLoss (fun i : Fin n => X i.val ω) t) =
      (fun n : ℕ => (∑ i ∈ Finset.range n, max (X i ω - t) 0) / (n : ℝ)) := by
    funext n
    unfold empiricalStopLoss
    exact congrArg (fun a : ℝ => a / (n : ℝ))
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => max (X i ω - t) 0) n)
  rw [he]
  simpa only [Z, g, Function.comp_apply] using hω

/-- A finite rational net exists on every compact subset of ℝ. -/
theorem compact_rational_net (K : Set ℝ) (hK : IsCompact K) (δ : ℝ)
    (hδ : 0 < δ) : ∃ S : Finset ℚ, ∀ t ∈ K,
      ∃ r ∈ S, |t - (r : ℝ)| < δ := by
  classical
  let U : ℚ → Set ℝ := fun r => Metric.ball (r : ℝ) δ
  have hcover : K ⊆ ⋃ r : ℚ, U r := by
    intro t ht
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    refine Set.mem_iUnion.mpr ⟨r, ?_⟩
    change dist t (r : ℝ) < δ
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  refine ⟨S, ?_⟩
  intro t ht
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hS ht)
  obtain ⟨hrs, hrt⟩ := Set.mem_iUnion.mp hr
  refine ⟨r, hrs, ?_⟩
  change dist t (r : ℝ) < δ at hrt
  simpa only [Real.dist_eq] using hrt

/-- Pointwise convergence at rational cutoffs plus eventual 1-Lipschitz
bounds implies uniform convergence on every compact set. -/
theorem compact_uniform_of_rational_lipschitz (F : ℕ → ℝ → ℝ) (H : ℝ → ℝ)
    (hF : ∀ n : ℕ, 0 < n → ∀ t u : ℝ, |F n t - F n u| ≤ |t - u|)
    (hH : ∀ t u : ℝ, |H t - H u| ≤ |t - u|)
    (hpoint : ∀ r : ℚ, Tendsto (fun n => F n (r : ℝ)) atTop (nhds (H (r : ℝ))))
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ K, |F n t - H t| < ε := by
  classical
  obtain ⟨S, hS⟩ := compact_rational_net K hK (ε / 4) (by linarith)
  have hcenters : ∀ᶠ n : ℕ in atTop, ∀ r ∈ S,
      |F n (r : ℝ) - H (r : ℝ)| < ε / 4 := by
    apply (Filter.eventually_all_finset S).2
    intro r hr
    have h := (Metric.tendsto_nhds.mp (hpoint r)) (ε / 4) (by linarith)
    simpa only [Real.dist_eq] using h
  filter_upwards [hcenters, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  intro t ht
  obtain ⟨r, hr, htr⟩ := hS t ht
  have h1 := (abs_le.mp (hF n hnpos t (r : ℝ)))
  have h2 := (abs_lt.mp (hn r hr))
  have h3 := (abs_le.mp (hH t (r : ℝ)))
  apply abs_lt.mpr
  exact ⟨by linarith [h1.1, h2.1, h3.2], by linarith [h1.2, h2.2, h3.1]⟩

/-- Uniform strong law for empirical stop-loss functions on every compact
set, on one common probability-one event. -/
theorem empiricalStopLoss_ae_uniform_compact {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (X : ℕ → Ω → ℝ)
    (hi : Integrable (fun x : ℝ => x) ρ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρ) :
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ K,
        |empiricalStopLoss (fun i : Fin n => X i.val ω) t - populationStopLoss ρ t| < ε := by
  have hrat : ∀ᵐ ω ∂P, ∀ r : ℚ, Tendsto (fun n : ℕ =>
      empiricalStopLoss (fun i : Fin n => X i.val ω) (r : ℝ)) atTop
      (nhds (populationStopLoss ρ (r : ℝ))) := by
    apply ae_all_iff.2
    intro r
    exact empiricalStopLoss_ae_tendsto_fixed P ρ X hi hind hlaw (r : ℝ)
  filter_upwards [hrat] with ω hω
  intro K hK ε hε
  exact compact_uniform_of_rational_lipschitz
    (fun n t => empiricalStopLoss (fun i : Fin n => X i.val ω) t)
    (populationStopLoss ρ)
    (fun n hn t u => empiricalStopLoss_lipschitz hn _ t u)
    (populationStopLoss_lipschitz ρ hi) hω K hK ε hε

/-- Uniform convergence controls even sample-dependent cutoffs, as long
as they eventually remain in a compact set. No cutoff limit is required. -/
theorem stopLoss_random_cutoff_error_tendsto (F : ℕ → ℝ → ℝ) (H : ℝ → ℝ)
    (K : Set ℝ) (q : ℕ → ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ K, |F n t - H t| < ε)
    (hq : ∀ᶠ n : ℕ in atTop, q n ∈ K) :
    Tendsto (fun n => F n (q n) - H (q n)) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu ε hε, hq] with n hn hqn
  simpa only [Real.dist_eq, sub_zero] using hn (q n) hqn

end ConformalMeta

#print axioms ConformalMeta.empiricalStopLoss_ae_tendsto_fixed
#print axioms ConformalMeta.compact_rational_net
#print axioms ConformalMeta.compact_uniform_of_rational_lipschitz
#print axioms ConformalMeta.empiricalStopLoss_ae_uniform_compact
#print axioms ConformalMeta.stopLoss_random_cutoff_error_tendsto

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-! Theorem 3, Step 2 continued: eventual finite compact cutoffs and a
pathwise upper bound on conditional oracle miscoverage. The existence of
an interior population cutoff from CDF continuity and the final integration
step are separate obligations. -/

/-- Positive upper-tail probability gives a strictly positive stop loss. -/
theorem populationStopLoss_pos_of_tail (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hi : Integrable (fun x : ℝ => x) ρ) (T : ℝ)
    (hT : 0 < ρ (Set.Ioi T)) : 0 < populationStopLoss ρ T := by
  have hn : 0 ≤ᵐ[ρ] (fun x : ℝ => max (x - T) 0) :=
    Eventually.of_forall (fun x => le_max_right (x - T) 0)
  have hs : Set.Ioi T ⊆ Function.support (fun x : ℝ => max (x - T) 0) := by
    intro x hx
    exact ne_of_gt ((sub_pos.mpr hx).trans_le (le_max_left _ _))
  unfold populationStopLoss
  exact (integral_pos_iff_support_of_nonneg_ae hn (integrable_stopLoss ρ hi T)).mpr
    (hT.trans_le (measure_mono hs))

/-- The strict empirical CDF converges at a fixed cutoff by the strong law. -/
theorem empiricalCount_ae_tendsto_fixed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (X : ℕ → Ω → ℝ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρ) (T : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (calibrationCount T (fun i : Fin n => X i.val ω) : ℝ) / (n : ℝ))
      atTop (nhds (ρ (Set.Iio T)).toReal) := by
  let g := belowIndicator T
  have hg : Measurable g := measurable_belowIndicator T
  let Z : ℕ → Ω → ℝ := fun i => g ∘ X i
  have hZlaw (i : ℕ) : IdentDistrib (Z i) g P ρ := by
    simpa only [Z, Function.comp_id] using (hlaw i).comp hg
  have hgi : Integrable g ρ := (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hZi : Integrable (Z 0) P := (hZlaw 0).integrable_iff.mpr hgi
  have hZind : Pairwise (Function.onFun (fun (f h : Ω → ℝ) => IndepFun f h P) Z) := by
    intro i j hij
    exact (hind hij).comp hg hg
  have hZident : ∀ i, IdentDistrib (Z i) (Z 0) P P :=
    fun i => (hZlaw i).trans (hZlaw 0).symm
  have hS := strong_law_ae_real Z hZi hZind hZident
  have hmean : (∫ ω, Z 0 ω ∂P) = (ρ (Set.Iio T)).toReal :=
    (hZlaw 0).integral_eq.trans (belowIndicator_integral ρ T)
  rw [hmean] at hS
  filter_upwards [hS] with ω hω
  have he : (fun n : ℕ => (calibrationCount T (fun i : Fin n => X i.val ω) : ℝ) /
        (n : ℝ)) =
      (fun n : ℕ => (∑ i ∈ Finset.range n, g (X i ω)) / (n : ℝ)) := by
    funext n
    rw [calibrationCount_eq_sum]
    exact congrArg (fun a : ℝ => a / (n : ℝ))
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => g (X i ω)) n)
  rw [he]
  simpa only [Z, Function.comp_apply] using hω

/-- If a limiting count fraction exceeds the nominal coverage level, the
rounded conformal rank is eventually no larger than the count. -/
theorem conformalRank_le_count_eventually (c : ℕ → ℕ) (p α : ℝ)
    (hα : 0 < α) (hα1 : α < 1) (hp : 1 - α < p)
    (hc : Tendsto (fun n : ℕ => (c n : ℝ) / (n : ℝ)) atTop (nhds p)) :
    ∀ᶠ n : ℕ in atTop, Nat.ceil (((n : ℝ) + 1) * (1 - α)) ≤ c n := by
  let m := (p + (1 - α)) / 2
  have hm : 1 - α < m := by dsimp [m]; linarith
  have hmp : m < p := by dsimp [m]; linarith
  have he : ∀ᶠ n : ℕ in atTop, m < (c n : ℝ) / (n : ℝ) :=
    hc.eventually (eventually_gt_nhds hmp)
  have hd : 0 < m - (1 - α) := sub_pos.mpr hm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (m - (1 - α)))
  filter_upwards [he, eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hnn hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hNR : (N : ℝ) ≤ n := by exact_mod_cast hnn
  have hgap : 1 < (n : ℝ) * (m - (1 - α)) :=
    (div_lt_iff₀ hd).mp (hN.trans_le hNR)
  have hcount := (lt_div_iff₀ hnR).mp hn
  apply Nat.ceil_le.mpr
  nlinarith only [hgap, hcount, hα]

/-- A count above the conformal rank forces a finite order statistic below T.
Nonnegative observations also give a nonnegative threshold. -/
theorem empiricalOrder_bounded_of_count {n k : ℕ} (s : Fin n → ℝ)
    (hk : 0 < k) (T : ℝ) (hs : ∀ i, 0 ≤ s i)
    (hc : k ≤ calibrationCount T s) :
    ∃ q : ℝ, empiricalOrder Finset.univ s k = (q : WithTop ℝ) ∧ q ∈ Set.Icc 0 T := by
  have hlt : empiricalOrder Finset.univ s k < (T : WithTop ℝ) :=
    (empiricalOrder_lt_iff Finset.univ s k hk T).mpr hc
  have hnon : (0 : WithTop ℝ) ≤ empiricalOrder Finset.univ s k := by
    apply (le_empiricalOrder_iff Finset.univ s k hk 0).mpr
    have he : (Finset.univ.filter (fun i : Fin n => s i < 0)) = ∅ := by
      ext i
      simp [not_lt_of_ge (hs i)]
    rw [he, Finset.card_empty]
    exact hk
  generalize hq : empiricalOrder Finset.univ s k = Q at hlt hnon
  induction Q using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top hlt).elim
  | coe q =>
    exact ⟨q, rfl, WithTop.coe_le_coe.mp hnon, le_of_lt (WithTop.coe_lt_coe.mp hlt)⟩

/-- Interior cutoff plus the strong law yields eventual compact containment
of the actual conformal quantile, including elimination of +∞ eventually. -/
theorem conformal_cutoff_ae_eventually_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (X : ℕ → Ω → ℝ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρ)
    (hnon : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω)
    (α T : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hT : 1 - α < (ρ (Set.Iio T)).toReal) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ q : ℝ,
      empiricalOrder Finset.univ (fun i : Fin n => X i.val ω)
        (Nat.ceil (((n : ℝ) + 1) * (1 - α))) = (q : WithTop ℝ) ∧
      q ∈ Set.Icc 0 T := by
  filter_upwards [empiricalCount_ae_tendsto_fixed P ρ X hind hlaw T, hnon] with ω hω hωnon
  have hc := conformalRank_le_count_eventually
    (fun n => calibrationCount T (fun i : Fin n => X i.val ω)) _ α hα hα1 hT hω
  filter_upwards [hc] with n hn
  have hk : 0 < Nat.ceil (((n : ℝ) + 1) * (1 - α)) :=
    Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  exact empiricalOrder_bounded_of_count _ hk T (fun i => hωnon i.val) hn

/-- Pathwise eventual oracle tail control for the superquantile radius at
any bounded calibration cutoff with positive population stop loss. -/
theorem superquantile_tail_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (X : ℕ → Ω → ℝ)
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρPseudo)
    (hnon : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω)
    (α T : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hT : 1 - α < (ρPseudo (Set.Iio T)).toReal)
    (htail : 0 < ρPseudo (Set.Ioi T)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ q : ℝ,
      empiricalOrder Finset.univ (fun i : Fin n => X i.val ω)
        (Nat.ceil (((n : ℝ) + 1) * (1 - α))) = (q : WithTop ℝ) ∧
      0 < empiricalStopLoss (fun i : Fin n => X i.val ω) q ∧
      ρOracle.real (Set.Ioi (superquantileRadius (fun i : Fin n => X i.val ω) α q)) ≤ α + ε := by
  have hm : 0 < populationStopLoss ρPseudo T := populationStopLoss_pos_of_tail ρPseudo hiP T htail
  let m := populationStopLoss ρPseudo T
  have hbound := conformal_cutoff_ae_eventually_bounded P ρPseudo X hind hlaw hnon α T hα hα1 hT
  have hunif := empiricalStopLoss_ae_uniform_compact P ρPseudo X hiP hind hlaw
  filter_upwards [hbound, hunif] with ω hω hu
  intro ε hε
  let δ := m * ε / (2 * (α + ε))
  have hden : 0 < 2 * (α + ε) := by positivity
  have hδ : 0 < δ := div_pos (mul_pos hm hε) hden
  have hδeq : δ * (2 * (α + ε)) = m * ε := (div_mul_cancel₀ _ (ne_of_gt hden))
  have hδm : δ < m := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith [mul_pos hm hα, mul_pos hm hε]
  have hu' := hu (Set.Icc 0 T) isCompact_Icc δ hδ
  filter_upwards [hω, hu'] with n hn hnu
  obtain ⟨q, hq, hqK⟩ := hn
  let s : Fin n → ℝ := fun i => X i.val ω
  have ha : m ≤ populationStopLoss ρPseudo q := populationStopLoss_antitone ρPseudo hiP hqK.2
  have hab : |populationStopLoss ρPseudo q - empiricalStopLoss s q| ≤ δ := by
    rw [abs_sub_comm]
    exact le_of_lt (hnu q hqK)
  have hr := stopLoss_ratio_le _ _ m δ (le_of_lt hδ) hδm ha hab
  refine ⟨q, hq, hr.1, ?_⟩
  calc
    ρOracle.real (Set.Ioi (superquantileRadius s α q)) ≤
        α * populationStopLoss ρPseudo q / empiricalStopLoss s q :=
      superquantile_tail_bound s ρOracle ρPseudo hiO hiP hmcx α q hα hr.1
    _ = α * (populationStopLoss ρPseudo q / empiricalStopLoss s q) := by ring
    _ ≤ α * (m / (m - δ)) := mul_le_mul_of_nonneg_left hr.2 hα.le
    _ = α * m / (m - δ) := by ring
    _ ≤ α + ε := by
      apply (div_le_iff₀ (sub_pos.mpr hδm)).mpr
      have hmε : 0 < m * ε := mul_pos (show 0 < m from hm) hε
      nlinarith only [hδeq, hmε]

end ConformalMeta

#print axioms ConformalMeta.populationStopLoss_pos_of_tail
#print axioms ConformalMeta.empiricalCount_ae_tendsto_fixed
#print axioms ConformalMeta.conformalRank_le_count_eventually
#print axioms ConformalMeta.empiricalOrder_bounded_of_count
#print axioms ConformalMeta.conformal_cutoff_ae_eventually_bounded
#print axioms ConformalMeta.superquantile_tail_eventually_le

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-! Theorem 3, final score-law assembly. We express the asymptotic
lower bound as eventual coverage at least 1 - α - ε for every ε > 0.
This is the epsilon formulation of the liminf inequality. -/

/-- A continuous CDF admits an interior cutoff with strict lower-tail mass
above the target coverage and positive upper-tail mass. -/
theorem interior_cutoff_of_continuous_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdf ρ : ℝ → ℝ)) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ T : ℝ, 1 - α < (ρ (Set.Iio T)).toReal ∧ 0 < ρ (Set.Ioi T) := by
  let p : ℝ := 1 - α / 2
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ρ).eventually (eventually_lt_nhds hp0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ρ).eventually (eventually_gt_nhds hp1)).exists
  have hab : a ≤ b := by
    by_contra hn
    exact (not_lt_of_ge ((monotone_cdf ρ) (le_of_lt (lt_of_not_ge hn)))) (ha.trans hb)
  have hp : p ∈ Set.Icc (cdf ρ a) (cdf ρ b) := ⟨ha.le, hb.le⟩
  obtain ⟨T, _, hT⟩ := intermediate_value_Icc hab hc.continuousOn hp
  have hleft : Function.leftLim (cdf ρ : ℝ → ℝ) T = cdf ρ T :=
    (hc.continuousAt (x := T)).continuousWithinAt.leftLim_eq
  have hIio : ρ (Set.Iio T) = ENNReal.ofReal p := by
    calc
      ρ (Set.Iio T) = (cdf ρ).measure (Set.Iio T) := by rw [measure_cdf]
      _ = ENNReal.ofReal (Function.leftLim (cdf ρ : ℝ → ℝ) T - 0) :=
        (cdf ρ).measure_Iio (tendsto_cdf_atBot ρ) T
      _ = ENNReal.ofReal p := by rw [hleft, hT, sub_zero]
  refine ⟨T, ?_, ?_⟩
  · rw [hIio, ENNReal.toReal_ofReal hp0.le]
    dsimp [p]; linarith
  · have hr : 0 < ρ.real (Set.Ioi T) := by
      rw [real_tail_eq_one_sub_cdf, hT]
      linarith
    by_contra hn
    have hz : ρ (Set.Ioi T) = 0 := le_antisymm (le_of_not_gt hn) bot_le
    simp [Measure.real, hz] at hr

/-- A real representative of the order statistic, with a harmless zero
fallback at the infinite threshold. The latter is handled separately. -/
noncomputable def empiricalOrderReal {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : ℝ :=
  (empiricalOrder Finset.univ s k).untopD 0

theorem empiricalOrderReal_coe {n : ℕ} (s : Fin n → ℝ) (k : ℕ)
    (hk : 0 < k) (hkn : k ≤ n) :
    (empiricalOrderReal s k : WithTop ℝ) = empiricalOrder Finset.univ s k := by
  have hne : empiricalOrder Finset.univ s k ≠ ⊤ := by
    intro h
    have hlt := (empiricalOrder_eq_top_iff Finset.univ s k hk).mp h
    exact (not_lt_of_ge hkn) (by simpa using hlt)
  unfold empiricalOrderReal
  generalize hq : empiricalOrder Finset.univ s k = Q at hne ⊢
  induction Q using WithTop.recTopCoe with
  | top => exact (hne rfl).elim
  | coe q => simp

theorem measurable_empiricalOrderReal {n : ℕ} (k : ℕ) (hk : 0 < k) :
    Measurable (fun s : Fin n → ℝ => empiricalOrderReal s k) := by
  by_cases hkn : k ≤ n
  · apply measurable_of_Iio
    intro v
    have he : (fun s : Fin n → ℝ => empiricalOrderReal s k) ⁻¹' Set.Iio v =
        calibrationBelowEvent k v := by
      ext s
      change empiricalOrderReal s k < v ↔ empiricalOrder Finset.univ s k < (v : WithTop ℝ)
      rw [← empiricalOrderReal_coe s k hk hkn, WithTop.coe_lt_coe]
    rw [he]
    exact measurableSet_calibrationBelowEvent k hk v
  · have he : (fun s : Fin n → ℝ => empiricalOrderReal s k) = fun _ => 0 := by
      funext s
      have ht : empiricalOrder Finset.univ s k = ⊤ :=
        (empiricalOrder_eq_top_iff Finset.univ s k hk).mpr (by simpa using (lt_of_not_ge hkn))
      simp [empiricalOrderReal, ht]
    rw [he]
    exact measurable_const

/-- A bounded measurable sequence with pathwise eventual upper bounds
also satisfies the same asymptotic upper bound after integration. -/
theorem integral_eventually_le_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (h0 : ∀ n ω, 0 ≤ f n ω)
    (h1 : ∀ n ω, f n ω ≤ 1) (α : ℝ) (hα : 0 ≤ α)
    (ha : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ω ≤ α + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (∫ ω, f n ω ∂P) ≤ α + ε := by
  let g : ℕ → Ω → ℝ := fun n ω => max (f n ω - α) 0
  have hg (n : ℕ) : Measurable (g n) := ((hf n).sub measurable_const).max measurable_const
  have hg0 (n : ℕ) (ω : Ω) : 0 ≤ g n ω := le_max_right _ _
  have hg1 (n : ℕ) (ω : Ω) : g n ω ≤ 1 := by
    apply max_le
    · linarith [h1 n ω]
    · norm_num
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (nhds 0) := by
    filter_upwards [ha] with ω hω
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hω (ε / 2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 n ω)]
    have hle : g n ω ≤ ε / 2 := max_le (by linarith) (by positivity)
    linarith
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ (1 : ℝ) :=
    Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n ω)]; exact hg1 n ω)
  have hconv := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ)) (fun n => (hg n).aestronglyMeasurable)
    (integrable_const _) hdom hlim
  have hconv' : Tendsto (fun n => ∫ ω, g n ω ∂P) atTop (nhds 0) := by simpa using hconv
  have hi (n : ℕ) : Integrable (f n) P := by
    apply (integrable_const (1 : ℝ)).mono (hf n).aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by simp only [Real.norm_eq_abs, abs_of_nonneg (h0 n ω), abs_one]; exact h1 n ω)
  have hgi (n : ℕ) : Integrable (g n) P := by
    apply (integrable_const (1 : ℝ)).mono (hg n).aestronglyMeasurable
    simpa using hdom n
  intro ε hε
  filter_upwards [hconv'.eventually (eventually_lt_nhds hε)] with n hn
  have hmono := integral_mono_ae (hi n) ((integrable_const α).add (hgi n))
    (Eventually.of_forall (fun ω => show f n ω ≤ α + g n ω from by
      have := le_max_left (f n ω - α) 0
      dsimp [g]; linarith))
  change (∫ ω, f n ω ∂P) ≤ ∫ ω, (α + g n ω) ∂P at hmono
  rw [integral_add (integrable_const α) (hgi n)] at hmono
  simp at hmono
  linarith

/-- Conditional oracle miscoverage given a calibration vector. When the
conformal rank exceeds the sample size, the radius is infinite and the
miscoverage is zero. -/
noncomputable def superquantileMiscoverage {n : ℕ} (ρ : Measure ℝ)
    (α : ℝ) (s : Fin n → ℝ) : ℝ :=
  let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
  if n < k then 0 else
    1 - cdf ρ (superquantileRadius s α (empiricalOrderReal s k))

theorem measurable_superquantileMiscoverage {n : ℕ} (ρ : Measure ℝ) (α : ℝ)
    (hα1 : α < 1) : Measurable (superquantileMiscoverage (n := n) ρ α) := by
  let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  have hq := measurable_empiricalOrderReal (n := n) k hk
  have hsum : ∀ t : Finset (Fin n), Measurable (fun s : Fin n → ℝ =>
      ∑ i ∈ t, max (s i - empiricalOrderReal s k) 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((measurable_pi_apply i).sub hq).max measurable_const).add ih
  have hrad : Measurable (fun s : Fin n → ℝ => superquantileRadius s α (empiricalOrderReal s k)) :=
    hq.add (((hsum Finset.univ).div measurable_const).div measurable_const)
  change Measurable (fun s : Fin n → ℝ => if n < k then 0 else
    1 - cdf ρ (superquantileRadius s α (empiricalOrderReal s k)))
  split_ifs
  · exact measurable_const
  · exact measurable_const.sub ((monotone_cdf ρ).measurable.comp hrad)

/-- Score-law version of Theorem 3, in epsilon/eventual form. The integral
averages conditional test-score coverage over the calibration process.
Measurable calibration variables and a fixed pair of score laws are explicit. -/
theorem theorem3_superquantile_scores {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hc : Continuous (cdf ρPseudo : ℝ → ℝ))
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρPseudo)
    (hnon : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - α - ε ≤ ∫ ω, (1 - superquantileMiscoverage ρOracle α
        (fun i : Fin n => X i.val ω)) ∂P := by
  obtain ⟨T, hT, htail⟩ := interior_cutoff_of_continuous_cdf ρPseudo hc α hα hα1
  let f : ℕ → Ω → ℝ := fun n ω => superquantileMiscoverage ρOracle α (fun i : Fin n => X i.val ω)
  have hf (n : ℕ) : Measurable (f n) := by
    apply (measurable_superquantileMiscoverage (n := n) ρOracle α hα1).comp
    apply measurable_pi_lambda
    intro i
    exact hX i.val
  have h0 (n : ℕ) (ω : Ω) : 0 ≤ f n ω := by
    unfold f superquantileMiscoverage
    dsimp only
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.mpr (cdf_le_one _ _)
  have h1 (n : ℕ) (ω : Ω) : f n ω ≤ 1 := by
    unfold f superquantileMiscoverage
    dsimp only
    split_ifs
    · norm_num
    · exact sub_le_self _ (cdf_nonneg _ _)
  have ha : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ω ≤ α + ε := by
    filter_upwards [superquantile_tail_eventually_le P ρOracle ρPseudo X hiO hiP hmcx
      hind hlaw hnon α T hα hα1 hT htail] with ω hω
    intro ε hε
    filter_upwards [hω ε hε] with n hn
    obtain ⟨q, hq, _, htailq⟩ := hn
    let s : Fin n → ℝ := fun i => X i.val ω
    let k := Nat.ceil (((n : ℝ) + 1) * (1 - α))
    have hqr : empiricalOrderReal s k = q := by
      unfold empiricalOrderReal
      change empiricalOrder Finset.univ s k = (q : WithTop ℝ) at hq
      rw [hq, WithTop.untopD_coe]
    change (if n < k then 0 else 1 - cdf ρOracle (superquantileRadius s α (empiricalOrderReal s k))) ≤ α + ε
    split_ifs
    · positivity
    · rw [hqr, ← real_tail_eq_one_sub_cdf]
      exact htailq
  intro ε hε
  filter_upwards [integral_eventually_le_of_ae_eventually P f hf h0 h1 α hα.le ha ε hε] with n hn
  have hi : Integrable (f n) P := by
    apply (integrable_const (1 : ℝ)).mono (hf n).aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by simp only [Real.norm_eq_abs, abs_of_nonneg (h0 n ω), abs_one]; exact h1 n ω)
  change 1 - α - ε ≤ ∫ ω, (1 - f n ω) ∂P
  rw [integral_sub (integrable_const _) hi]
  simp
  linarith

end ConformalMeta

#print axioms ConformalMeta.interior_cutoff_of_continuous_cdf
#print axioms ConformalMeta.empiricalOrderReal_coe
#print axioms ConformalMeta.measurable_empiricalOrderReal
#print axioms ConformalMeta.integral_eventually_le_of_ae_eventually
#print axioms ConformalMeta.measurable_superquantileMiscoverage
#print axioms ConformalMeta.theorem3_superquantile_scores

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! Theorem 2(i): explicit randomized constant-outcome countermodels.
The covariate is constant and the potential outcomes and estimates are constants.
The only random variable is treatment, with probability one half. These are
special cases of the sign configurations in Appendix A.4. -/

noncomputable def xFairPropensity : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def xFairLaw : Measure Bool :=
  bernoulliMeasure true false xFairPropensity

instance : IsProbabilityMeasure xFairLaw := by
  unfold xFairLaw
  infer_instance

/-- Treatment is genuinely randomized, with strictly positive propensity. -/
theorem xFairLaw_propensity : xFairLaw.real {true} = 1 / 2 := by
  unfold xFairLaw
  exact bernoulliMeasure_real_apply_of_mem_of_notMem
    (x := true) (y := false) (s := ({true} : Set Bool))
    xFairPropensity (measurableSet_singleton true) (by simp) (by simp)

/-- Actual X-learner score for constant covariates, potential outcomes and fits. -/
def xConstantScore (t y0 y1 m0 m1 : ℝ) (w : Bool) : ℝ :=
  |t - (if w = true then xT y1 m0 else xC y0 m1)|

/-- Oracle absolute residual for the same constant potential outcomes. -/
def xConstantOracle (t y0 y1 : ℝ) (_ : Bool) : ℝ := |t - ite y0 y1|

/-- Pushforward score laws of the randomized model. -/
noncomputable def xConstantScoreLaw (t y0 y1 m0 m1 : ℝ) : Measure ℝ :=
  Measure.map (xConstantScore t y0 y1 m0 m1) xFairLaw

noncomputable def xConstantOracleLaw (t y0 y1 : ℝ) : Measure ℝ :=
  Measure.map (xConstantOracle t y0 y1) xFairLaw

/-- First paper counterexample: y0 > 0, y1 < 0, t > 0, both nuisance fits zero. -/
theorem x_under_score_laws :
    xConstantScoreLaw 1 1 (-1) 0 0 = Measure.dirac (2 : ℝ) ∧
    xConstantOracleLaw 1 1 (-1) = Measure.dirac (3 : ℝ) := by
  constructor
  · unfold xConstantScoreLaw xFairLaw
    rw [map_bernoulliMeasure]
    norm_num [xConstantScore, xT, xC, bernoulliMeasure_self_eq_dirac]
  · unfold xConstantOracleLaw xFairLaw
    rw [map_bernoulliMeasure]
    norm_num [xConstantOracle, ite, bernoulliMeasure_self_eq_dirac]

/-- Second paper counterexample: m1 < y1, m0 > y0 and t ≥ y1-y0. -/
theorem x_over_score_laws :
    xConstantScoreLaw 1 0 0 1 (-1) = Measure.dirac (2 : ℝ) ∧
    xConstantOracleLaw 1 0 0 = Measure.dirac (1 : ℝ) := by
  constructor
  · unfold xConstantScoreLaw xFairLaw
    rw [map_bernoulliMeasure]
    norm_num [xConstantScore, xT, xC, bernoulliMeasure_self_eq_dirac]
  · unfold xConstantOracleLaw xFairLaw
    rw [map_bernoulliMeasure]
    norm_num [xConstantOracle, ite, bernoulliMeasure_self_eq_dirac]

/-- Increasing-concave utility order (finite expectations), i.e. the
expected-utility formulation of SOSD. The larger score is on the right. -/
def FiniteIncreasingConcaveLE (μ ν : Measure ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConcaveOn ℝ Set.univ u →
    Integrable u μ → Integrable u ν →
    (∫ x, u x ∂μ) ≤ ∫ x, u x ∂ν

/-- CDF formulation of FOSD. The larger score is on the right. -/
def ScoreFOSDLE (μ ν : Measure ℝ) : Prop :=
  ∀ q : ℝ, ν (Set.Iic q) ≤ μ (Set.Iic q)

/-- Two Dirac laws with reversed means violate all three order conditions. -/
theorem dirac_reverse_orders (a b : ℝ) (hab : a < b) :
    ¬ ScoreFOSDLE (Measure.dirac b) (Measure.dirac a) ∧
    ¬ FiniteIncreasingConcaveLE (Measure.dirac b) (Measure.dirac a) ∧
    ¬ FiniteIncreasingConvexLE (Measure.dirac b) (Measure.dirac a) id id := by
  have hia : Integrable (id : ℝ → ℝ) (Measure.dirac a) := by
    apply integrable_dirac
    simp
  have hib : Integrable (id : ℝ → ℝ) (Measure.dirac b) := by
    apply integrable_dirac
    simp
  have hm : Monotone (id : ℝ → ℝ) := fun _ _ h => h
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hq := h a
    have ha : (Measure.dirac a) (Set.Iic a) = 1 := by
      simp [Measure.dirac_apply, Set.indicator_apply]
    have hb : (Measure.dirac b) (Set.Iic a) = 0 := by
      simp [Measure.dirac_apply, Set.indicator_apply, not_le.mpr hab]
    rw [ha, hb] at hq
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) hq
  · intro h
    have hmean := h id measurable_id hm (concaveOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))) hib hia
    have hba : b ≤ a := by simpa using hmean
    exact (not_le.mpr hab) hba
  · intro h
    have hmean := h id measurable_id hm (convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))) hib hia
    have hba : b ≤ a := by simpa using hmean
    exact (not_le.mpr hab) hba

/-- Theorem 2(i): the X-learner cannot universally dominate the oracle. -/
theorem theorem2i_x_not_dominate :
    ¬ ScoreFOSDLE (xConstantOracleLaw 1 1 (-1)) (xConstantScoreLaw 1 1 (-1) 0 0) ∧
    ¬ FiniteIncreasingConcaveLE (xConstantOracleLaw 1 1 (-1)) (xConstantScoreLaw 1 1 (-1) 0 0) ∧
    ¬ FiniteIncreasingConvexLE (xConstantOracleLaw 1 1 (-1)) (xConstantScoreLaw 1 1 (-1) 0 0) id id := by
  rw [x_under_score_laws.1, x_under_score_laws.2]
  exact dirac_reverse_orders 2 3 (by norm_num)

/-- Theorem 2(i): the oracle cannot universally dominate the X-learner. -/
theorem theorem2i_oracle_not_dominate :
    ¬ ScoreFOSDLE (xConstantScoreLaw 1 0 0 1 (-1)) (xConstantOracleLaw 1 0 0) ∧
    ¬ FiniteIncreasingConcaveLE (xConstantScoreLaw 1 0 0 1 (-1)) (xConstantOracleLaw 1 0 0) ∧
    ¬ FiniteIncreasingConvexLE (xConstantScoreLaw 1 0 0 1 (-1)) (xConstantOracleLaw 1 0 0) id id := by
  rw [x_over_score_laws.1, x_over_score_laws.2]
  exact dirac_reverse_orders 1 2 (by norm_num)

end ConformalMeta

#print axioms ConformalMeta.xFairLaw_propensity
#print axioms ConformalMeta.x_under_score_laws
#print axioms ConformalMeta.x_over_score_laws
#print axioms ConformalMeta.dirac_reverse_orders
#print axioms ConformalMeta.theorem2i_x_not_dominate
#print axioms ConformalMeta.theorem2i_oracle_not_dominate

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! Appendix A.2, Lemma A1. Conditional score laws are represented by
Markov kernels on a common covariate space. Marginalization is measure bind.
For utility comparisons the real integrals are restricted to integrable
utilities; the CDF comparison has no moment restriction. -/

/-- The law of total expectation for integrable utilities of a kernel mixture. -/
theorem marginal_utility_integral {C : Type*} [MeasurableSpace C]
    (μ : Measure C) (κ : Kernel C ℝ) (u : ℝ → ℝ)
    (hu : Integrable u (μ.bind κ)) :
    (∫ y, u y ∂(μ.bind κ)) = ∫ x, (∫ y, u y ∂(κ x)) ∂μ := by
  have he : μ.bind κ = (κ.comp (Kernel.const Unit μ)) () :=
    Measure.comp_eq_comp_const_apply
  have hi : Integrable u ((κ.comp (Kernel.const Unit μ)) ()) := he ▸ hu
  calc
    (∫ y, u y ∂(μ.bind κ)) = ∫ y, u y ∂((κ.comp (Kernel.const Unit μ)) ()) := by rw [← he]
    _ = ∫ x, (∫ y, u y ∂(κ x)) ∂((Kernel.const Unit μ) ()) :=
      Kernel.integral_comp hi
    _ = ∫ x, (∫ y, u y ∂(κ x)) ∂μ := by simp

/-- Conditional integrability and integrability of conditional means follow
from integrability under the marginal law. -/
theorem marginal_utility_integrable {C : Type*} [MeasurableSpace C]
    (μ : Measure C) (κ : Kernel C ℝ) (u : ℝ → ℝ)
    (hu : Integrable u (μ.bind κ)) :
    (∀ᵐ x ∂μ, Integrable u (κ x)) ∧
      Integrable (fun x => ∫ y, u y ∂(κ x)) μ := by
  have he : μ.bind κ = (κ.comp (Kernel.const Unit μ)) () :=
    Measure.comp_eq_comp_const_apply
  have hi : Integrable u ((κ.comp (Kernel.const Unit μ)) ()) := he ▸ hu
  constructor
  · simpa using hi.ae_of_comp
  · simpa using hi.integral_comp

/-- Marginalization preserves any fixed integrable utility inequality. -/
theorem marginal_utility_le {C : Type*} [MeasurableSpace C]
    (μ : Measure C) (κ η : Kernel C ℝ) (u : ℝ → ℝ)
    (hκ : Integrable u (μ.bind κ)) (hη : Integrable u (μ.bind η))
    (h : ∀ᵐ x ∂μ, (∫ y, u y ∂(κ x)) ≤ ∫ y, u y ∂(η x)) :
    (∫ y, u y ∂(μ.bind κ)) ≤ ∫ y, u y ∂(μ.bind η) := by
  rw [marginal_utility_integral μ κ u hκ, marginal_utility_integral μ η u hη]
  exact integral_mono_ae (marginal_utility_integrable μ κ u hκ).2
    (marginal_utility_integrable μ η u hη).2 h

/-- Lemma A1(i): conditional first-order dominance implies marginal dominance. -/
theorem lemmaA1_fosd {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (κ η : Kernel C ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ᵐ x ∂μ, ScoreFOSDLE (κ x) (η x)) :
    ScoreFOSDLE (μ.bind κ) (μ.bind η) := by
  intro q
  rw [Measure.bind_apply measurableSet_Iic η.measurable.aemeasurable,
      Measure.bind_apply measurableSet_Iic κ.measurable.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  exact hx q

/-- Lemma A1(ii): conditional increasing-concave utility dominance implies
marginal increasing-concave dominance for finite utility expectations. -/
theorem lemmaA1_sosd {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (κ η : Kernel C ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ᵐ x ∂μ, FiniteIncreasingConcaveLE (κ x) (η x)) :
    FiniteIncreasingConcaveLE (μ.bind κ) (μ.bind η) := by
  intro u hu hm hc hκ hη
  apply marginal_utility_le μ κ η u hκ hη
  filter_upwards [h, (marginal_utility_integrable μ κ u hκ).1,
    (marginal_utility_integrable μ η u hη).1] with x hx hi hj
  exact hx u hu hm hc hi hj

/-- Lemma A1(iii): conditional increasing-convex utility dominance implies
marginal increasing-convex dominance for finite utility expectations. -/
theorem lemmaA1_mcx {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (κ η : Kernel C ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ᵐ x ∂μ, FiniteIncreasingConvexLE (κ x) (η x) id id) :
    FiniteIncreasingConvexLE (μ.bind κ) (μ.bind η) id id := by
  intro u hu hm hc hκ hη
  change Integrable u (μ.bind κ) at hκ
  change Integrable u (μ.bind η) at hη
  change (∫ y, u y ∂(μ.bind κ)) ≤ ∫ y, u y ∂(μ.bind η)
  apply marginal_utility_le μ κ η u hκ hη
  filter_upwards [h, (marginal_utility_integrable μ κ u hκ).1,
    (marginal_utility_integrable μ η u hη).1] with x hx hi hj
  exact hx u hu hm hc hi hj

end ConformalMeta

#print axioms ConformalMeta.marginal_utility_integral
#print axioms ConformalMeta.marginal_utility_integrable
#print axioms ConformalMeta.marginal_utility_le
#print axioms ConformalMeta.lemmaA1_fosd
#print axioms ConformalMeta.lemmaA1_sosd
#print axioms ConformalMeta.lemmaA1_mcx

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-! Lemma A2 and Appendix A.4: mixture dominance, signed residuals and
quantile-regression scores. All utility inequalities below use finite
expectations. A Bernoulli joint law represents the assignment mechanism. -/

/-- Lemma A2 in the finite-expectation formulation. The constant propensity
Bernoulli joint law is the independent mixture of the two branches. -/
theorem lemmaA2_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ) (a b : Ω → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : Measurable a) (hb : Measurable b) :
    FiniteIncreasingConvexLE μ (bernoulliJoint μ (fun _ => p))
      (fun x => |p * a x + (1 - p) * b x|)
      (binarySelect (fun x => |a x|) (fun x => |b x|)) := by
  have h := finite_mcx_of_residual_mix μ (bernoulliJoint μ (fun _ => p))
    (fun _ => p) (fun _ => 0) (fun x => p * a x + (1 - p) * b x) a b
    measurable_const (fun _ => hp) (fun _ => hp1) measurable_const ha hb rfl
    (Filter.Eventually.of_forall (fun _ => rfl))
  simpa only [zero_sub, abs_neg] using h

/-- Lemma A2 with nonnegative extended-real utility expectations. -/
theorem lemmaA2_extended {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ) (a b : Ω → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : Measurable a) (hb : Measurable b) :
    ExtendedIncreasingConvexLE μ (bernoulliJoint μ (fun _ => p))
      (fun x => |p * a x + (1 - p) * b x|)
      (binarySelect (fun x => |a x|) (fun x => |b x|)) := by
  have h := extended_mcx_of_residual_mix μ (bernoulliJoint μ (fun _ => p))
    (fun _ => p) (fun _ => 0) (fun x => p * a x + (1 - p) * b x) a b
    measurable_const (fun _ => hp) (fun _ => hp1) measurable_const ha hb rfl
    (Filter.Eventually.of_forall (fun _ => rfl))
  simpa only [zero_sub, abs_neg] using h

/-- Increasing-concave order for scores on possibly different sample spaces. -/
def FiniteIncreasingConcaveScoreLE {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) (ν : Measure Ξ)
    (V : Ω → ℝ) (U : Ξ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConcaveOn ℝ Set.univ u →
    Integrable (fun x => u (V x)) μ → Integrable (fun z => u (U z)) ν →
    (∫ x, u (V x) ∂μ) ≤ ∫ z, u (U z) ∂ν

/-- Equation A.26 integrated over the latent state: the signed pseudo-score
is smaller than the oracle in increasing-concave order. -/
theorem signed_score_sosd_of_mix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p t r a b : Ω → ℝ)
    (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (ht : Measurable t) (ha : Measurable a) (hb : Measurable b)
    (hj : ν = bernoulliJoint μ p)
    (hmix : ∀ᵐ x ∂μ, p x * a x + (1 - p x) * b x = r x) :
    FiniteIncreasingConcaveScoreLE ν μ
      (binarySelect (fun x => t x - a x) (fun x => t x - b x))
      (fun x => t x - r x) := by
  intro u hu hmono hconc hObs hOracle
  let f := fun x => u (t x - a x)
  let g := fun x => u (t x - b x)
  have hf : Measurable f := hu.comp (ht.sub ha)
  have hg : Measurable g := hu.comp (ht.sub hb)
  have he : (fun z => u (binarySelect (fun x => t x - a x)
      (fun x => t x - b x) z)) = binarySelect f g := by
    funext z
    exact utility_binarySelect u _ _ z
  rw [he] at hObs ⊢
  have hObs' : Integrable (binarySelect f g) (bernoulliJoint μ p) := by
    rw [← hj]
    exact hObs
  have hi := integrable_mix_of_bernoulliJoint μ p f g hp h0 h1 hf hg hObs'
  have hLaw := binaryAssignmentLaw_of_joint_eq μ ν p hp h0 h1 hj
  rw [hLaw f g hf hg hi hObs]
  apply integral_mono_ae hi hOracle
  filter_upwards [hmix] with x hx
  exact signed_mix u hconc (p x) (t x) (a x) (b x) (r x) (h0 x) (h1 x) hx

/-- Equation A.27, the conformal quantile-regression score. -/
noncomputable def quantileScore (l h y : ℝ) : ℝ := max (l - y) (y - h)

/-- Equations A.28–A.30, the shifted absolute-value representation. -/
theorem quantileScore_eq_shifted (l h y : ℝ) :
    quantileScore l h y = (l - h) / 2 + |(l + h) / 2 - y| := by
  unfold quantileScore
  by_cases hy : y ≤ (l + h) / 2
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)] <;> ring
  · rw [max_eq_right (by linarith [lt_of_not_ge hy]),
      abs_of_nonpos (by linarith [lt_of_not_ge hy])] <;> ring

/-- A finite threshold gives exactly the expanded quantile prediction interval.
The statement also allows a negative threshold and an empty interval. -/
theorem quantileScore_le_iff (l h y q : ℝ) :
    quantileScore l h y ≤ q ↔ y ∈ Set.Icc (l - q) (h + q) := by
  change max (l - y) (y - h) ≤ q ↔ l - q ≤ y ∧ y ≤ h + q
  rw [max_le_iff]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩

/-- Equation A.31, pointwise comparison of quantile-regression scores. -/
theorem quantileScore_mix (u : ℝ → ℝ) (hu : Monotone u)
    (hc : ConvexOn ℝ Set.univ u) (p l h a b r : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hmix : p * a + (1 - p) * b = r) :
    u (quantileScore l h r) ≤
      p * u (quantileScore l h a) + (1 - p) * u (quantileScore l h b) := by
  have he : p * ((l + h) / 2 - a) + (1 - p) * ((l + h) / 2 - b) =
      (l + h) / 2 - r := by
    calc
      _ = (l + h) / 2 - (p * a + (1 - p) * b) := by ring
      _ = _ := by rw [hmix]
  have hj := shifted_abs_mix u hu hc p ((l + h) / 2 - a)
    ((l + h) / 2 - b) ((l - h) / 2) hp hp1
  rw [he] at hj
  simpa only [quantileScore_eq_shifted] using hj

/-- Marginal quantile-regression score dominance for finite expectations. -/
theorem quantileScore_mcx_of_mix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ν : Measure (Ω × Bool)) (p l h r a b : Ω → ℝ)
    (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1)
    (hl : Measurable l) (hh : Measurable h) (ha : Measurable a) (hb : Measurable b)
    (hj : ν = bernoulliJoint μ p)
    (hmix : ∀ᵐ x ∂μ, p x * a x + (1 - p x) * b x = r x) :
    FiniteIncreasingConvexLE μ ν (fun x => quantileScore (l x) (h x) (r x))
      (binarySelect (fun x => quantileScore (l x) (h x) (a x))
        (fun x => quantileScore (l x) (h x) (b x))) := by
  intro u hu hmono hconv hOracle hObs
  let f := fun x => u (quantileScore (l x) (h x) (a x))
  let g := fun x => u (quantileScore (l x) (h x) (b x))
  have hf : Measurable f := hu.comp ((hl.sub ha).max (ha.sub hh))
  have hg : Measurable g := hu.comp ((hl.sub hb).max (hb.sub hh))
  have he : (fun z => u (binarySelect (fun x => quantileScore (l x) (h x) (a x))
      (fun x => quantileScore (l x) (h x) (b x)) z)) = binarySelect f g := by
    funext z
    exact utility_binarySelect u _ _ z
  rw [he] at hObs ⊢
  have hObs' : Integrable (binarySelect f g) (bernoulliJoint μ p) := by
    rw [← hj]
    exact hObs
  have hi := integrable_mix_of_bernoulliJoint μ p f g hp h0 h1 hf hg hObs'
  have hLaw := binaryAssignmentLaw_of_joint_eq μ ν p hp h0 h1 hj
  apply expected_score_dominance μ ν p _ f g hLaw hf hg hOracle hi hObs
  filter_upwards [hmix] with x hx
  exact quantileScore_mix u hmono hconv (p x) (l x) (h x) (a x) (b x) (r x)
    (h0 x) (h1 x) hx

end ConformalMeta

#print axioms ConformalMeta.lemmaA2_finite
#print axioms ConformalMeta.lemmaA2_extended
#print axioms ConformalMeta.signed_score_sosd_of_mix
#print axioms ConformalMeta.quantileScore_eq_shifted
#print axioms ConformalMeta.quantileScore_le_iff
#print axioms ConformalMeta.quantileScore_mix
#print axioms ConformalMeta.quantileScore_mcx_of_mix

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

open scoped Classical

/-! Appendix A.5: exact-nuisance DR counterexample. Here s > 0 and
0 < p < 1/3, with Y(1)=0, Y(0)=sD, and independent fair treatment.
The atomic laws below encode the score values and probabilities from A.5.
The connection to a joint model with independent Bernoulli variables is
left as a separate proof obligation. -/

/-- The four possible branch scores for the DR example with exact fits. -/
theorem a5_dr_branch_scores (s p : ℝ) (hs : 0 < s) (hp : 0 < p)
    (hp1 : p < 1) :
    |(-s*p) - drT (1/2) 0 (s*p) 0| = 0 ∧
    |(-s*p) - drC (1/2) 0 (s*p) 0| = 2*s*p ∧
    |(-s*p) - drC (1/2) s (s*p) 0| = 2*s*(1-p) ∧
    |(-s*p) - ite 0 0| = s*p ∧
    |(-s*p) - ite s 0| = s*(1-p) := by
  have hsp : 0 ≤ s*p := mul_nonneg hs.le hp.le
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1.le
  have hsq : 0 ≤ s*(1-p) := mul_nonneg hs.le hq
  have h1 : (-s*p) - drT (1/2) 0 (s*p) 0 = 0 := by
    norm_num [drT] <;> ring
  have h2 : (-s*p) - drC (1/2) 0 (s*p) 0 = -(2*s*p) := by
    norm_num [drC] <;> ring
  have h3 : (-s*p) - drC (1/2) s (s*p) 0 = 2*s*(1-p) := by
    norm_num [drC] <;> ring
  have h4 : (-s*p) - ite 0 0 = -(s*p) := by unfold ite; ring
  have h5 : (-s*p) - ite s 0 = s*(1-p) := by unfold ite; ring
  have h2s : 0 ≤ 2*s := mul_nonneg (by norm_num) hs.le
  have h2p : 0 ≤ 2*s*p := mul_nonneg h2s hp.le
  have h3p : 0 ≤ 2*s*(1-p) := mul_nonneg h2s hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, abs_zero]
  · rw [h2, abs_neg, abs_of_nonneg h2p]
  · rw [h3, abs_of_nonneg h3p]
  · rw [h4, abs_neg, abs_of_nonneg hsp]
  · rw [h5, abs_of_nonneg hsq]

/-- A finite atomic measure, with nonnegative real weights. -/
noncomputable def a5ThreeAtom (a b c w₁ w₂ w₃ : ℝ) : Measure ℝ :=
  ENNReal.ofReal w₁ • Measure.dirac a + ENNReal.ofReal w₂ • Measure.dirac b +
    ENNReal.ofReal w₃ • Measure.dirac c

/-- Evaluate the atomic measure by summing weights of included atoms. -/
theorem a5ThreeAtom_apply (a b c w₁ w₂ w₃ : ℝ)
    (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (B : Set ℝ) (hB : MeasurableSet B) :
    a5ThreeAtom a b c w₁ w₂ w₃ B = ENNReal.ofReal
      ((if a ∈ B then w₁ else 0) + (if b ∈ B then w₂ else 0) +
        (if c ∈ B then w₃ else 0)) := by
  classical
  have ht (x w : ℝ) : ENNReal.ofReal w * Measure.dirac x B =
      ENNReal.ofReal (if x ∈ B then w else 0) := by
    by_cases hx : x ∈ B
    · simp [Measure.dirac_apply, hB, Set.indicator_apply, hx]
    · simp [Measure.dirac_apply, hB, Set.indicator_apply, hx]
  have hn (x w : ℝ) (hw : 0 ≤ w) : 0 ≤ (if x ∈ B then w else 0) := by
    split_ifs <;> positivity
  simp only [a5ThreeAtom, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ht]
  rw [← ENNReal.ofReal_add (hn a w₁ h₁) (hn b w₂ h₂),
    ← ENNReal.ofReal_add (add_nonneg (hn a w₁ h₁) (hn b w₂ h₂)) (hn c w₃ h₃)]

/-- The score distributions in A.5, expressed as finite atomic measures. -/
noncomputable def a5OracleLaw (s p : ℝ) : Measure ℝ :=
  a5ThreeAtom (s*p) (s*(1-p)) 0 (1-p) p 0

noncomputable def a5PseudoLaw (s p : ℝ) : Measure ℝ :=
  a5ThreeAtom 0 (2*s*p) (2*s*(1-p)) (1/2) ((1-p)/2) (p/2)

/-- The weights in both atomic laws sum to one. -/
theorem a5_probability_laws (s p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (a5OracleLaw s p) ∧ IsProbabilityMeasure (a5PseudoLaw s p) := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp1
  constructor
  · constructor
    unfold a5OracleLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ hq hp (by norm_num) _ MeasurableSet.univ]
    simp only [Set.mem_univ, if_true]
    have he : 1-p+p+0 = (1 : ℝ) := by ring
    rw [he, ENNReal.ofReal_one]
  · constructor
    unfold a5PseudoLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ (by norm_num) (by positivity) (by positivity) _ MeasurableSet.univ]
    simp only [Set.mem_univ, if_true]
    have he : 1/2+(1-p)/2+p/2 = (1 : ℝ) := by ring
    rw [he, ENNReal.ofReal_one]

/-- The support points have the strict ordering used in the counterexample. -/
theorem a5_support_order (s p : ℝ) (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) :
    0 < s*p ∧ s*p < 2*s*p ∧ 2*s*p < s*(1-p) ∧ s*(1-p) < 2*s*(1-p) := by
  have hsp := mul_pos hs hp
  have hsq : 0 < s*(1-p) := mul_pos hs (by linarith)
  have hgap : 0 < s*(1-3*p) := mul_pos hs (by linarith)
  refine ⟨hsp, by linarith, by nlinarith only [hgap], by linarith⟩

/-- Below the middle atom, the pseudo CDF has mass 1/2; at that atom,
it has mass 1-p/2. The oracle CDF there has mass 1-p. -/
theorem a5_calibration_cdf (s p : ℝ) (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) :
    (a5PseudoLaw s p (Set.Iio (2*s*p))).toReal = 1/2 ∧
    (a5PseudoLaw s p (Set.Iic (2*s*p))).toReal = 1-p/2 ∧
    (a5OracleLaw s p (Set.Iic (2*s*p))).toReal = 1-p := by
  have ho := a5_support_order s p hs hp hp3
  have h0 : 0 < 2*s*p := ho.1.trans ho.2.1
  have hq : 0 ≤ 1-p := by linarith
  have hhi : 2*s*p < 2*s*(1-p) := ho.2.2.1.trans ho.2.2.2
  have hpw : 0 ≤ (1-p)/2 := by positivity
  have hpw' : 0 ≤ p/2 := by positivity
  constructor
  · unfold a5PseudoLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ (by norm_num) hpw hpw' _ measurableSet_Iio]
    simp [Set.mem_Iio, h0, not_lt_of_ge hhi.le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor
  · unfold a5PseudoLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ (by norm_num) hpw hpw' _ measurableSet_Iic]
    simp only [Set.mem_Iic, h0.le, le_refl, not_le_of_gt hhi, if_true, if_false, add_zero]
    rw [ENNReal.toReal_ofReal (by positivity)] <;> ring
  · unfold a5OracleLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ hq hp.le (by norm_num) _ measurableSet_Iic]
    simp [Set.mem_Iic, ho.2.1.le, not_le_of_gt ho.2.2.1, h0.le, ENNReal.toReal_ofReal hq]

/-- The positive CDF differences can persist above the middle atom but
never beyond the larger oracle atom. At the latter cutoff the pseudo CDF
is still 1-p/2, yielding alphaStar = p/2. -/
theorem a5_crossing_cdf (s p : ℝ) (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) :
    (a5PseudoLaw s p (Set.Iic (s*(1-p)))).toReal = 1-p/2 ∧
    (a5OracleLaw s p (Set.Iic (s*(1-p)))).toReal = 1 := by
  have ho := a5_support_order s p hs hp hp3
  have h0 := ho.1.trans (ho.2.1.trans ho.2.2.1)
  have hq : 0 ≤ 1-p := by linarith
  constructor
  · unfold a5PseudoLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ (by norm_num) (by positivity) (by positivity) _ measurableSet_Iic]
    simp only [Set.mem_Iic, h0.le, ho.2.2.1.le, not_le_of_gt ho.2.2.2, if_true, if_false, add_zero]
    rw [ENNReal.toReal_ofReal (by positivity)] <;> ring
  · unfold a5OracleLaw
    rw [a5ThreeAtom_apply _ _ _ _ _ _ hq hp.le (by norm_num) _ measurableSet_Iic]
    have hle : s*p ≤ s*(1-p) := (ho.2.1.trans ho.2.2.1).le
    simp only [Set.mem_Iic, hle, h0.le, le_refl, if_true, add_zero]
    have he : 1-p+p = (1 : ℝ) := by ring
    rw [he, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- No positive distribution-free lower bound can be imposed on the
candidate crossing miscoverage p/2. The chosen p is also in (0,1/3). -/
theorem a5_arbitrarily_small_alphaStar (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ p < 1/3 ∧ p/2 < δ := by
  refine ⟨min δ (1/6), lt_min hδ (by norm_num), ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · linarith [min_le_left δ (1/6 : ℝ)]

/-- For any target alpha in (0,1/3), the example can choose a p for which
alphaStar < alpha < p, and the oracle coverage at the middle atom is
strictly below nominal. This is the algebraic part of A.5's limitation. -/
theorem a5_nominal_gap (α : ℝ) (hα : 0 < α) (hα3 : α < 1/3) :
    ∃ p : ℝ, 0 < p ∧ p < 1/3 ∧ p/2 < α ∧ α < p ∧ 1-p < 1-α := by
  let b := min (2*α) (1/3)
  have hab : α < b := lt_min (by linarith) hα3
  have hb₁ : b ≤ 2*α := min_le_left _ _
  have hb₂ : b ≤ 1/3 := min_le_right _ _
  refine ⟨(α+b)/2, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ConformalMeta

#print axioms ConformalMeta.a5_dr_branch_scores
#print axioms ConformalMeta.a5ThreeAtom_apply
#print axioms ConformalMeta.a5_probability_laws
#print axioms ConformalMeta.a5_support_order
#print axioms ConformalMeta.a5_calibration_cdf
#print axioms ConformalMeta.a5_crossing_cdf
#print axioms ConformalMeta.a5_arbitrarily_small_alphaStar
#print axioms ConformalMeta.a5_nominal_gap

namespace ConformalMeta
open Filter

/-- If fewer than k observations are strictly below q, but at least k
are at or below q, the kth empirical order statistic equals q. -/
theorem empiricalOrder_eq_of_counts {n k : ℕ} (s : Fin n → ℝ) (hk : 0 < k)
    (q : ℝ) (hl : calibrationCount q s < k)
    (hu : k ≤ (Finset.univ.filter (fun i : Fin n => s i ≤ q)).card) :
    empiricalOrder Finset.univ s k = (q : WithTop ℝ) := by
  classical
  have hlow : (q : WithTop ℝ) ≤ empiricalOrder Finset.univ s k :=
    (le_empiricalOrder_iff Finset.univ s k hk q).mpr hl
  have hne : (Finset.univ.filter (fun i : Fin n => s i ≤ q)).Nonempty :=
    Finset.card_pos.mp (hk.trans_le hu)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun j : Fin n => s j ≤ q)) s hne
  have hi' := Finset.mem_filter.mp hi
  have hsub : Finset.univ.filter (fun j : Fin n => s j ≤ q) ⊆
      Finset.univ.filter (fun j : Fin n => s j ≤ s i) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmax j hj⟩
  have hqual : k ≤ (Finset.univ.filter (fun j : Fin n => s j ≤ s i)).card :=
    hu.trans (Finset.card_le_card hsub)
  have hmem : s i ∈ (Finset.univ.filter (fun j : Fin n =>
      k ≤ (Finset.univ.filter (fun l : Fin n => s l ≤ s j)).card)).image s :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi'.1, hqual⟩, rfl⟩
  have hup : empiricalOrder Finset.univ s k ≤ (s i : WithTop ℝ) := by
    unfold empiricalOrder
    exact Finset.min_le hmem
  exact le_antisymm (hup.trans (WithTop.coe_le_coe.mpr hi'.2)) hlow

/-- The complementary rank bound to conformalRank_le_count_eventually. -/
theorem count_lt_conformalRank_eventually (c : ℕ → ℕ) (p α : ℝ)
    (hα1 : α < 1) (hp : p < 1-α)
    (hc : Tendsto (fun n : ℕ => (c n : ℝ)/(n : ℝ)) atTop (nhds p)) :
    ∀ᶠ n : ℕ in atTop, c n < Nat.ceil (((n : ℝ)+1)*(1-α)) := by
  have he : ∀ᶠ n : ℕ in atTop, (c n : ℝ)/(n : ℝ) < 1-α :=
    hc.eventually (eventually_lt_nhds hp)
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hcount := (div_lt_iff₀ hnR).mp hn
  by_contra h
  have hceil := Nat.ceil_le.mp (le_of_not_gt h)
  linarith only [hcount, hceil, hα1]

/-- A.5's middle order statistic follows from the strict and weak empirical
CDF limits at that atom. The limits are explicit premises here; deriving
them from the actual atomic score law is the next step. -/
theorem a5_quantile_eventually_of_counts (s p α : ℝ)
    (hp : 0 < p) (hp3 : p < 1/3) (ha : p/2 < α) (ha' : α < p)
    (v : (n : ℕ) → Fin n → ℝ)
    (hl : Tendsto (fun n : ℕ => (calibrationCount (2*s*p) (v n) : ℝ)/(n : ℝ))
      atTop (nhds (1/2)))
    (hu : Tendsto (fun n : ℕ => ((Finset.univ.filter (fun i : Fin n =>
      v n i ≤ 2*s*p)).card : ℝ)/(n : ℝ)) atTop (nhds (1-p/2))) :
    ∀ᶠ n : ℕ in atTop, empiricalOrder Finset.univ (v n)
      (Nat.ceil (((n : ℝ)+1)*(1-α))) = ((2*s*p : ℝ) : WithTop ℝ) := by
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  have he := count_lt_conformalRank_eventually
    (fun n => calibrationCount (2*s*p) (v n)) (1/2) α hα1 (by linarith) hl
  have he' := conformalRank_le_count_eventually
    (fun n => (Finset.univ.filter (fun i : Fin n => v n i ≤ 2*s*p)).card)
    (1-p/2) α hα0 hα1 (by linarith) hu
  filter_upwards [he, he'] with n hn hn'
  exact empiricalOrder_eq_of_counts (v n)
    (Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1)))
    (2*s*p) hn hn'

end ConformalMeta

#print axioms ConformalMeta.empiricalOrder_eq_of_counts
#print axioms ConformalMeta.count_lt_conformalRank_eventually
#print axioms ConformalMeta.a5_quantile_eventually_of_counts

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical

/-! Appendix A.5: exact last crossing and asymptotic coverage for the
explicit atomic laws, given an independent oracle test score and a calibration
process with the prescribed marginal laws. -/

/-- The weak empirical CDF also satisfies the strong law, including atoms. -/
theorem empiricalWeakCount_ae_tendsto_fixed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (X : ℕ → Ω → ℝ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρ) (T : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun i : Fin n => X i.val ω ≤ T)).card : ℝ) / (n : ℝ))
      atTop (nhds (ρ (Set.Iic T)).toReal) := by
  let g : ℝ → ℝ := (Set.Iic T).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun i => g ∘ X i
  have hZlaw (i : ℕ) : IdentDistrib (Z i) g P ρ := by
    simpa only [Z, Function.comp_id] using (hlaw i).comp hg
  have hgi : Integrable g ρ := (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hZi : Integrable (Z 0) P := (hZlaw 0).integrable_iff.mpr hgi
  have hZind : Pairwise (Function.onFun (fun (f h : Ω → ℝ) => IndepFun f h P) Z) := by
    intro i j hij
    exact (hind hij).comp hg hg
  have hZident : ∀ i, IdentDistrib (Z i) (Z 0) P P :=
    fun i => (hZlaw i).trans (hZlaw 0).symm
  have hS := strong_law_ae_real Z hZi hZind hZident
  have hgi' : (∫ x, g x ∂ρ) = (ρ (Set.Iic T)).toReal := by
    simp [g, Measure.real, integral_indicator_const, measurableSet_Iic]
  have hmean : (∫ ω, Z 0 ω ∂P) = (ρ (Set.Iic T)).toReal :=
    (hZlaw 0).integral_eq.trans hgi'
  rw [hmean] at hS
  filter_upwards [hS] with ω hω
  have he : (fun n : ℕ => ((Finset.univ.filter (fun i : Fin n => X i.val ω ≤ T)).card : ℝ) /
        (n : ℝ)) =
      (fun n : ℕ => (∑ i ∈ Finset.range n, g (X i ω)) / (n : ℝ)) := by
    funext n
    have hs : ((Finset.univ.filter (fun i : Fin n => X i.val ω ≤ T)).card : ℝ) =
        ∑ i : Fin n, g (X i.val ω) := by
      simp only [g, Set.indicator_apply, Set.mem_Iic]
      rw [← Finset.sum_filter (fun i : Fin n => X i.val ω ≤ T) (fun _ => (1 : ℝ))]
      simp
    rw [hs]
    exact congrArg (fun a : ℝ => a / (n : ℝ))
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => g (X i ω)) n)
  rw [he]
  simpa only [Z, Function.comp_apply] using hω

/-- Almost surely the conformal quantile equals the middle atom eventually. -/
theorem a5_quantile_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s p α : ℝ)
    (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) (ha : p/2 < α) (ha' : α < p)
    (X : ℕ → Ω → ℝ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P (a5PseudoLaw s p)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, empiricalOrder Finset.univ
      (fun i : Fin n => X i.val ω) (Nat.ceil (((n : ℝ)+1)*(1-α))) =
        ((2*s*p : ℝ) : WithTop ℝ) := by
  haveI : IsProbabilityMeasure (a5PseudoLaw s p) :=
    (a5_probability_laws s p hp.le (by linarith)).2
  have h := a5_calibration_cdf s p hs hp hp3
  have hl := empiricalCount_ae_tendsto_fixed P (a5PseudoLaw s p) X hind hlaw (2*s*p)
  have hu := empiricalWeakCount_ae_tendsto_fixed P (a5PseudoLaw s p) X hind hlaw (2*s*p)
  rw [h.1] at hl
  rw [h.2.1] at hu
  filter_upwards [hl, hu] with ω hω hω'
  exact a5_quantile_eventually_of_counts s p α hp hp3 ha ha'
    (fun n i => X i.val ω) hω hω'

/-- The least cutoff above which the pseudo CDF never exceeds the oracle CDF. -/
theorem a5_exact_last_crossing (s p : ℝ) (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) :
    IsLeast {v : ℝ | ∀ q : ℝ, v ≤ q → cdf (a5PseudoLaw s p) q ≤ cdf (a5OracleLaw s p) q}
      (s*(1-p)) := by
  haveI : IsProbabilityMeasure (a5OracleLaw s p) :=
    (a5_probability_laws s p hp.le (by linarith)).1
  haveI : IsProbabilityMeasure (a5PseudoLaw s p) :=
    (a5_probability_laws s p hp.le (by linarith)).2
  have hcross := (a5_crossing_cdf s p hs hp hp3).2
  have hcross' : cdf (a5OracleLaw s p) (s*(1-p)) = 1 := by
    rw [cdf_eq_real]
    change (a5OracleLaw s p (Set.Iic (s*(1-p)))).toReal = 1
    exact hcross
  refine ⟨?_, ?_⟩
  · intro q hq
    calc
      cdf (a5PseudoLaw s p) q ≤ 1 := cdf_le_one _ _
      _ = cdf (a5OracleLaw s p) (s*(1-p)) := hcross'.symm
      _ ≤ cdf (a5OracleLaw s p) q := monotone_cdf _ hq
  · intro v hv
    change ∀ q : ℝ, v ≤ q → cdf (a5PseudoLaw s p) q ≤ cdf (a5OracleLaw s p) q at hv
    by_contra h
    have hv' : v < s*(1-p) := lt_of_not_ge h
    have ho := a5_support_order s p hs hp hp3
    let q := max v (2*s*p)
    have hq : q < s*(1-p) := max_lt hv' ho.2.2.1
    have hq' : 2*s*p ≤ q := le_max_right _ _
    have h0 : 0 ≤ q := (ho.1.le.trans ho.2.1.le).trans hq'
    have hsmall : s*p ≤ q := ho.2.1.le.trans hq'
    have hmid := (a5_calibration_cdf s p hs hp hp3).2.1
    have hmid' : cdf (a5PseudoLaw s p) (2*s*p) = 1-p/2 := by
      rw [cdf_eq_real]
      change (a5PseudoLaw s p (Set.Iic (2*s*p))).toReal = 1-p/2
      exact hmid
    have hF : 1-p/2 ≤ cdf (a5PseudoLaw s p) q := by
      rw [← hmid']
      exact monotone_cdf _ hq'
    have hGreal : (a5OracleLaw s p (Set.Iic q)).toReal = 1-p := by
      have hw : 0 ≤ 1-p := by linarith
      unfold a5OracleLaw
      rw [a5ThreeAtom_apply (s*p) (s*(1-p)) 0 (1-p) p 0
        hw hp.le (by norm_num) (Set.Iic q) measurableSet_Iic]
      simp only [Set.mem_Iic, hsmall, not_le_of_gt hq, h0, if_true, if_false, add_zero]
      exact ENNReal.toReal_ofReal hw
    have hG : cdf (a5OracleLaw s p) q = 1-p := by
      rw [cdf_eq_real]
      change (a5OracleLaw s p (Set.Iic q)).toReal = 1-p
      exact hGreal
    have hc := hv q (le_max_left _ _)
    rw [hG] at hc
    linarith

/-- Independent test-score coverage conditional on a calibration vector.
An infinite conformal radius gives coverage one. -/
noncomputable def calibrationScoreCoverage {n : ℕ} (ρ : Measure ℝ) (α : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  if n < k then 1 else cdf ρ (empiricalOrderReal v k)

theorem measurable_calibrationScoreCoverage {n : ℕ} (ρ : Measure ℝ) (α : ℝ)
    (hα1 : α < 1) : Measurable (calibrationScoreCoverage (n := n) ρ α) := by
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  change Measurable (fun v : Fin n → ℝ => if n < k then 1 else cdf ρ (empiricalOrderReal v k))
  split_ifs
  · exact measurable_const
  · exact (monotone_cdf ρ).measurable.comp (measurable_empiricalOrderReal k hk)

/-- The A.5 undercoverage limit, expressed as the average conditional
oracle coverage over the calibration process. -/
theorem a5_asymptotic_undercoverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s p α : ℝ)
    (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) (ha : p/2 < α) (ha' : α < p)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P (a5PseudoLaw s p)) :
    Tendsto (fun n : ℕ => ∫ ω, calibrationScoreCoverage (a5OracleLaw s p) α
      (fun i : Fin n => X i.val ω) ∂P) atTop (nhds (1-p)) ∧ 1-p < 1-α := by
  haveI : IsProbabilityMeasure (a5OracleLaw s p) :=
    (a5_probability_laws s p hp.le (by linarith)).1
  have hα1 : α < 1 := by linarith
  let f : ℕ → Ω → ℝ := fun n ω => calibrationScoreCoverage (a5OracleLaw s p) α
      (fun i : Fin n => X i.val ω)
  have hf (n : ℕ) : Measurable (f n) := by
    apply (measurable_calibrationScoreCoverage (n := n) _ α hα1).comp
    apply measurable_pi_lambda
    intro i
    exact hX i.val
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖f n ω‖ ≤ (1 : ℝ) := by
    apply Eventually.of_forall
    intro ω
    unfold f calibrationScoreCoverage
    dsimp only
    split_ifs
    · norm_num
    · rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (nhds (1-p)) := by
    filter_upwards [a5_quantile_ae_eventually P s p α hs hp hp3 ha ha' X hind hlaw] with ω hω
    have he : ∀ᶠ n : ℕ in atTop, f n ω = 1-p := by
      filter_upwards [hω] with n hn
      let v : Fin n → ℝ := fun i => X i.val ω
      let k := Nat.ceil (((n : ℝ)+1)*(1-α))
      have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
      change empiricalOrder Finset.univ v k = ((2*s*p : ℝ) : WithTop ℝ) at hn
      have hkn : ¬ n < k := by
        intro hlt
        have ht := (empiricalOrder_eq_top_iff Finset.univ v k hk).mpr (by simpa using hlt)
        rw [hn] at ht
        exact WithTop.coe_ne_top ht
      have hqr : empiricalOrderReal v k = 2*s*p := by
        unfold empiricalOrderReal
        rw [hn, WithTop.untopD_coe]
      change (if n < k then 1 else cdf (a5OracleLaw s p) (empiricalOrderReal v k)) = 1-p
      rw [if_neg hkn, hqr, cdf_eq_real]
      exact (a5_calibration_cdf s p hs hp hp3).2.2
    exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))
  have hconv := tendsto_integral_of_dominated_convergence (μ := P)
    (f := fun _ => 1-p) (fun _ => (1 : ℝ)) (fun n => (hf n).aestronglyMeasurable)
    (integrable_const _) hdom hlim
  refine ⟨?_, by linarith⟩
  simpa using hconv

end ConformalMeta

#print axioms ConformalMeta.empiricalWeakCount_ae_tendsto_fixed
#print axioms ConformalMeta.a5_quantile_ae_eventually
#print axioms ConformalMeta.a5_exact_last_crossing
#print axioms ConformalMeta.measurable_calibrationScoreCoverage
#print axioms ConformalMeta.a5_asymptotic_undercoverage


namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical

/-! Audit of the original SOSD coverage condition and the literal strict
single-crossing requirement in revised Lemma A3. These are independent
counterexamples, not assumptions added to the positive coverage results. -/

/-- CDF of a point mass, including the jump point. -/
theorem score_cdf_dirac (a q : ℝ) :
    cdf (Measure.dirac a) q = if a ≤ q then (1 : ℝ) else 0 := by
  rw [cdf_eq_real]
  change ((Measure.dirac a) (Set.Iic q)).toReal = if a ≤ q then (1 : ℝ) else 0
  by_cases h : a ≤ q
  · simp [h]
  · simp [h]

/-- The expected-utility SOSD order holds between ordered constants. -/
theorem dirac_increasingConcaveLE (a b : ℝ) (hab : a ≤ b) :
    FiniteIncreasingConcaveLE (Measure.dirac a) (Measure.dirac b) := by
  intro u hu hm hc hia hib
  have h := hm hab
  simpa using h

/-- A constant sample has its constant as every finite positive-rank quantile. -/
theorem empiricalOrder_const_of_rank {n k : ℕ} (a : ℝ)
    (hk : 0 < k) (hkn : k ≤ n) :
    empiricalOrder Finset.univ (fun _ : Fin n => a) k = (a : WithTop ℝ) := by
  classical
  apply empiricalOrder_eq_of_counts (fun _ : Fin n => a) hk a
  · simpa [calibrationCount] using hk
  · simpa using hkn

/-- The already constructed randomized X-learner countermodel satisfies
 the original SOSD condition in the expected-utility formulation. -/
theorem original_sosd_x_countermodel :
    FiniteIncreasingConcaveLE (xConstantScoreLaw 1 1 (-1) 0 0)
      (xConstantOracleLaw 1 1 (-1)) := by
  rw [x_under_score_laws.1, x_under_score_laws.2]
  exact dirac_increasingConcaveLE 2 3 (by norm_num)

/-- The CDF-ordering region for that model begins only where both CDFs
are already one. In particular it supplies no positive tail threshold. -/
theorem original_sosd_no_positive_crossing :
    ¬ ∃ v : ℝ, cdf (xConstantScoreLaw 1 1 (-1) 0 0) v < 1 ∧
      ∀ q : ℝ, v ≤ q → cdf (xConstantScoreLaw 1 1 (-1) 0 0) q ≤
        cdf (xConstantOracleLaw 1 1 (-1)) q := by
  rw [x_under_score_laws.1, x_under_score_laws.2]
  rintro ⟨v, hv, hall⟩
  have hv' : v < 2 := by
    by_contra h
    have h' : (2 : ℝ) ≤ v := le_of_not_gt h
    rw [score_cdf_dirac, if_pos h'] at hv
    exact (lt_irrefl _ hv)
  have hq := hall 2 hv'.le
  rw [score_cdf_dirac 2 2, if_pos (le_refl (2 : ℝ)), score_cdf_dirac 3 2,
    if_neg (by norm_num : ¬ (3 : ℝ) ≤ 2)] at hq
  norm_num at hq

/-- For every positive miscoverage level below one, the original SOSD
countermodel has zero coverage at all sufficiently large sample sizes.
The conservative infinite-radius rule is still used at small sizes. -/
theorem original_sosd_coverage_eventually_zero (α : ℝ)
    (ha : 0 < α) (ha1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      calibrationScoreCoverage (xConstantOracleLaw 1 1 (-1)) α
        (fun _ : Fin n => (2 : ℝ)) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / α)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hgap : 1 < (n : ℝ) * α := (div_lt_iff₀ ha).mp (hN.trans_le hnR)
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr ha1))
  have hkn : k ≤ n := by
    apply Nat.ceil_le.mpr
    nlinarith only [hgap, ha]
  have hq : empiricalOrderReal (fun _ : Fin n => (2 : ℝ)) k = 2 := by
    unfold empiricalOrderReal
    rw [empiricalOrder_const_of_rank 2 hk hkn, WithTop.untopD_coe]
  rw [x_under_score_laws.2]
  change (if n < k then 1 else cdf (Measure.dirac (3 : ℝ))
    (empiricalOrderReal (fun _ : Fin n => (2 : ℝ)) k)) = 0
  rw [if_neg (not_lt_of_ge hkn), hq, score_cdf_dirac,
    if_neg (by norm_num : ¬ (3 : ℝ) ≤ 2)]

/-- No positive coverage range works uniformly in calibration sample size
for the original SOSD condition. A sample-size-dependent range where all
radii are infinite is not ruled out by this counterexample. -/
theorem original_sosd_no_uniform_alphaStar :
    ¬ ∃ αStar : ℝ, 0 < αStar ∧ ∀ α : ℝ, 0 < α → α < αStar → α < 1 →
      ∀ n : ℕ, 0 < n → 1-α ≤
        calibrationScoreCoverage (xConstantOracleLaw 1 1 (-1)) α
          (fun _ : Fin n => (2 : ℝ)) := by
  rintro ⟨a, ha, hall⟩
  let α := min (a/2) (1/2)
  have hα : 0 < α := by
    dsimp [α]
    exact lt_min (by linarith) (by norm_num)
  have hαa : α < a := (min_le_left _ _).trans_lt (by linarith)
  have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have he := original_sosd_coverage_eventually_zero α hα hα1
  have he' : ∀ᶠ n : ℕ in atTop, 0 < n ∧
      calibrationScoreCoverage (xConstantOracleLaw 1 1 (-1)) α
        (fun _ : Fin n => (2 : ℝ)) = 0 :=
    (eventually_gt_atTop (0 : ℕ)).and he
  obtain ⟨n, hn, hz⟩ := he'.exists
  have hc := hall α hα hαa hα1 n hn
  rw [hz] at hc
  linarith

/-- A strict negative-then-positive crossing from a point mass is impossible:
 negativity can occur only at or above the atom, while positivity can occur
 only strictly below it. -/
theorem no_neg_pos_crossing_from_dirac (a : ℝ) (μ : Measure ℝ) :
    ¬ ∃ x y : ℝ, x < y ∧ cdf μ x < cdf (Measure.dirac a) x ∧
      cdf (Measure.dirac a) y < cdf μ y := by
  rintro ⟨x, y, hxy, hx, hy⟩
  have hax : a ≤ x := by
    by_contra h
    rw [score_cdf_dirac, if_neg h] at hx
    exact (not_lt_of_ge (cdf_nonneg μ x)) hx
  have hay : a ≤ y := hax.trans hxy.le
  rw [score_cdf_dirac, if_pos hay] at hy
  exact (not_lt_of_ge (cdf_le_one μ y)) hy

/-- Boundary-case obstruction to the literal MCX statement of Lemma A3.
Equal point masses have the MCX relation (Definition 2), but no sequence
starting at that law can even make the first strict negative-positive step.
The required convergence and mean restrictions cannot repair this failure. -/
theorem lemmaA3_mcx_equal_law_obstruction :
    FiniteIncreasingConvexLE (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) id id ∧
    ¬ ∃ G : ℕ → Measure ℝ, G 0 = Measure.dirac (0 : ℝ) ∧
      ∀ j : ℕ, ∃ x y : ℝ, x < y ∧ cdf (G (j+1)) x < cdf (G j) x ∧
        cdf (G j) y < cdf (G (j+1)) y := by
  constructor
  · intro u hu hm hc hi hj
    exact le_rfl
  · rintro ⟨G, hG, hstep⟩
    have h := hstep 0
    rw [hG] at h
    exact no_neg_pos_crossing_from_dirac 0 (G (0+1)) h

end ConformalMeta

#print axioms ConformalMeta.score_cdf_dirac
#print axioms ConformalMeta.dirac_increasingConcaveLE
#print axioms ConformalMeta.empiricalOrder_const_of_rank
#print axioms ConformalMeta.original_sosd_x_countermodel
#print axioms ConformalMeta.original_sosd_no_positive_crossing
#print axioms ConformalMeta.original_sosd_coverage_eventually_zero
#print axioms ConformalMeta.original_sosd_no_uniform_alphaStar
#print axioms ConformalMeta.no_neg_pos_crossing_from_dirac
#print axioms ConformalMeta.lemmaA3_mcx_equal_law_obstruction


namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! Prediction-event transport for fixed fitted functions. The law of the
joint oracle score and calibration vector is an explicit assumption, not a
consequence of the marginal laws alone. -/

/-- A split conformal interval, including the infinite-radius case. -/
noncomputable def symmetricPredictionSet (t : ℝ) (q : WithTop ℝ) : Set ℝ :=
  WithTop.recTopCoe (C := fun _ => Set ℝ) Set.univ (fun r : ℝ => Set.Icc (t - r) (t + r)) q

/-- Expanded quantile-regression interval, also allowing negative finite
cutoffs and empty intervals. -/
noncomputable def quantilePredictionSet (l h : ℝ) (q : WithTop ℝ) : Set ℝ :=
  WithTop.recTopCoe (C := fun _ => Set ℝ) Set.univ (fun r : ℝ => Set.Icc (l - r) (h + r)) q

theorem mem_symmetricPredictionSet (t y : ℝ) (q : WithTop ℝ) :
    y ∈ symmetricPredictionSet t q ↔ ((|t - y| : ℝ) : WithTop ℝ) ≤ q := by
  induction q using WithTop.recTopCoe with
  | top => simp [symmetricPredictionSet]
  | coe r =>
    change y ∈ Set.Icc (t-r) (t+r) ↔ ((|t-y| : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ)
    rw [WithTop.coe_le_coe]
    exact interval_mem_iff_abs t y r

theorem mem_quantilePredictionSet (l h y : ℝ) (q : WithTop ℝ) :
    y ∈ quantilePredictionSet l h q ↔ (quantileScore l h y : WithTop ℝ) ≤ q := by
  induction q using WithTop.recTopCoe with
  | top => simp [quantilePredictionSet]
  | coe r =>
    change y ∈ Set.Icc (l-r) (h+r) ↔ (quantileScore l h y : WithTop ℝ) ≤ (r : WithTop ℝ)
    rw [WithTop.coe_le_coe]
    exact (quantileScore_le_iff l h y r).symm

/-- The actual split-score event is measurable and has the probability
computed using its joint pushforward law. No independence is needed here. -/
theorem splitScoreEvent_transport {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (V : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (hV : Measurable V) (hS : Measurable S) (k : ℕ) (hk : 0 < k) :
    MeasurableSet {ω | (V ω : WithTop ℝ) ≤ empiricalOrder Finset.univ (S ω) k} ∧
    P {ω | (V ω : WithTop ℝ) ≤ empiricalOrder Finset.univ (S ω) k} =
      (Measure.map (fun ω => (V ω, S ω)) P) (splitCoverageEvent k) := by
  have hm : Measurable (fun ω => (V ω, S ω)) := hV.prodMk hS
  have he := measurableSet_splitCoverageEvent (n := n) k hk
  constructor
  · exact he.preimage hm
  · exact (Measure.map_apply hm he).symm

/-- Actual ITE coverage for an absolute-residual interval, with its
measurability and probability identity. -/
theorem symmetricITE_coverage_transport {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (t y0 y1 : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1)
    (hS : Measurable S) (k : ℕ) (hk : 0 < k) :
    MeasurableSet {ω | ite (y0 ω) (y1 ω) ∈
      symmetricPredictionSet (t ω) (empiricalOrder Finset.univ (S ω) k)} ∧
    P {ω | ite (y0 ω) (y1 ω) ∈
      symmetricPredictionSet (t ω) (empiricalOrder Finset.univ (S ω) k)} =
      (Measure.map (fun ω => (|t ω - ite (y0 ω) (y1 ω)|, S ω)) P)
        (splitCoverageEvent k) := by
  have hV : Measurable (fun ω => |t ω - ite (y0 ω) (y1 ω)|) :=
    (ht.sub (h1.sub h0)).abs
  have he : {ω | ite (y0 ω) (y1 ω) ∈
      symmetricPredictionSet (t ω) (empiricalOrder Finset.univ (S ω) k)} =
      {ω | ((|t ω - ite (y0 ω) (y1 ω)| : ℝ) : WithTop ℝ) ≤
        empiricalOrder Finset.univ (S ω) k} := by
    ext ω
    exact mem_symmetricPredictionSet _ _ _
  rw [he]
  exact splitScoreEvent_transport P _ S hV hS k hk

/-- The same transport for conformalized quantile regression. -/
theorem quantileITE_coverage_transport {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (l h y0 y1 : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (hl : Measurable l) (hh : Measurable h) (h0 : Measurable y0) (h1 : Measurable y1)
    (hS : Measurable S) (k : ℕ) (hk : 0 < k) :
    MeasurableSet {ω | ite (y0 ω) (y1 ω) ∈
      quantilePredictionSet (l ω) (h ω) (empiricalOrder Finset.univ (S ω) k)} ∧
    P {ω | ite (y0 ω) (y1 ω) ∈
      quantilePredictionSet (l ω) (h ω) (empiricalOrder Finset.univ (S ω) k)} =
      (Measure.map (fun ω => (quantileScore (l ω) (h ω) (ite (y0 ω) (y1 ω)), S ω)) P)
        (splitCoverageEvent k) := by
  have hY : Measurable (fun ω => ite (y0 ω) (y1 ω)) := h1.sub h0
  have hV : Measurable (fun ω => quantileScore (l ω) (h ω) (ite (y0 ω) (y1 ω))) :=
    (hl.sub hY).max (hY.sub hh)
  have he : {ω | ite (y0 ω) (y1 ω) ∈
      quantilePredictionSet (l ω) (h ω) (empiricalOrder Finset.univ (S ω) k)} =
      {ω | (quantileScore (l ω) (h ω) (ite (y0 ω) (y1 ω)) : WithTop ℝ) ≤
        empiricalOrder Finset.univ (S ω) k} := by
    ext ω
    exact mem_quantilePredictionSet _ _ _ _
  rw [he]
  exact splitScoreEvent_transport P _ S hV hS k hk

/-- Theorem 1(i) expressed directly as ITE prediction-set coverage.
The joint law hypothesis encodes an independent oracle score and IID
pseudo-score calibration, for the fixed fitted functions. -/
theorem theorem1i_symmetricITE {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (t y0 y1 : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1) (hS : Measurable S)
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hLaw : Measure.map (fun ω => (|t ω - ite (y0 ω) (y1 ω)|, S ω)) P =
      ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
    (hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q))
    (α : ℝ) (ha : 0 ≤ α) (ha1 : α < 1) :
    1 - α ≤ (P {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω)
      (empiricalOrder Finset.univ (S ω) (Nat.ceil (((n : ℝ)+1)*(1-α))))}).toReal := by
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr ha1))
  change 1 - α ≤ (P {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω)
    (empiricalOrder Finset.univ (S ω) k)}).toReal
  rw [(symmetricITE_coverage_transport P t y0 y1 S ht h0 h1 hS k hk).2, hLaw]
  exact theorem1i_iid_scores n ρOracle ρPseudo α ha ha1 hF

/-- Corrected Theorem 1(ii) expressed directly as ITE prediction-set
coverage. The score-law assumptions remain explicit. -/
theorem theorem1ii_symmetricITE {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (t y0 y1 : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1) (hS : Measurable S)
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hLaw : Measure.map (fun ω => (|t ω - ite (y0 ω) (y1 ω)|, S ω)) P =
      ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
    (hn : 0 < n)
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hsign : FiniteSignChanges (fun u => cdf ρPseudo u - cdf ρOracle u)) :
    ∃ αStar : ℝ, 0 < αStar ∧ αStar ≤ 1 ∧ ∀ α : ℝ, 0 < α → α < αStar →
      1 - α - Real.exp (-2 * (n : ℝ) * (αStar - α) ^ 2) ≤
        (P {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω)
          (empiricalOrder Finset.univ (S ω) (Nat.ceil (((n : ℝ)+1)*(1-α))))}).toReal := by
  obtain ⟨a, ha, ha1, hall⟩ := theorem1ii_iid_scores_of_mcx n hn ρOracle ρPseudo hiO hiP hmcx hsign
  refine ⟨a, ha, ha1, ?_⟩
  intro α hα hαa
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (hαa.trans_le ha1)))
  change 1 - α - Real.exp (-2 * (n : ℝ) * (a - α)^2) ≤
    (P {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω)
      (empiricalOrder Finset.univ (S ω) k)}).toReal
  rw [(symmetricITE_coverage_transport P t y0 y1 S ht h0 h1 hS k hk).2, hLaw]
  exact hall α hα hαa

end ConformalMeta

#print axioms ConformalMeta.mem_symmetricPredictionSet
#print axioms ConformalMeta.mem_quantilePredictionSet
#print axioms ConformalMeta.splitScoreEvent_transport
#print axioms ConformalMeta.symmetricITE_coverage_transport
#print axioms ConformalMeta.quantileITE_coverage_transport
#print axioms ConformalMeta.theorem1i_symmetricITE
#print axioms ConformalMeta.theorem1ii_symmetricITE

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! Fixed-model sampling bridge. Independence is required between the test
observation and the whole calibration vector, and mutual independence within
that vector. Merely pairwise independent observations would not suffice. -/

/-- Measurable scores of IID calibration observations have a product law. -/
theorem iid_score_vector_law {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A)
    (C : Ω → Fin n → A) (v : A → ℝ)
    (hC : Measurable C) (hv : Measurable v)
    (hInd : iIndepFun (fun (i : Fin n) ω => C ω i) P)
    (hLaw : ∀ i : Fin n, Measure.map (fun ω => C ω i) P = μ) :
    Measure.map (fun ω i => v (C ω i)) P =
      Measure.pi (fun _ : Fin n => Measure.map v μ) := by
  have hCi (i : Fin n) : Measurable (fun ω => C ω i) :=
    (measurable_pi_apply i).comp hC
  have hVi (i : Fin n) : Measurable (fun ω => v (C ω i)) := hv.comp (hCi i)
  have hViInd : iIndepFun (fun (i : Fin n) ω => v (C ω i)) P := by
    exact hInd.comp (fun _ : Fin n => v) (fun _ => hv)
  have hViLaw (i : Fin n) : Measure.map (fun ω => v (C ω i)) P = Measure.map v μ := by
    change Measure.map (v ∘ fun ω => C ω i) P = _
    rw [← Measure.map_map hv (hCi i), hLaw i]
  calc
    Measure.map (fun ω i => v (C ω i)) P =
        Measure.pi (fun i : Fin n => Measure.map (fun ω => v (C ω i)) P) :=
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hVi i).aemeasurable)).mp hViInd
    _ = _ := by simp only [hViLaw]

/-- Independence of a test score from the full calibration vector turns
marginal score laws into their joint product law. -/
theorem independent_split_score_law {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (hV : Measurable V) (hS : Measurable S) (hInd : IndepFun V S P)
    (ρOracle ρPseudo : Measure ℝ)
    (hO : Measure.map V P = ρOracle)
    (hC : Measure.map S P = Measure.pi (fun _ : Fin n => ρPseudo)) :
    Measure.map (fun ω => (V ω, S ω)) P =
      ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hS.aemeasurable).mp hInd,
    hO, hC]

/-- For a fixed pair of measurable scoring rules, IID observations imply the
joint score law required by the split conformal coverage theorems. -/
theorem iid_observations_split_score_law {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A)
    (T : Ω → A) (C : Ω → Fin n → A) (u v : A → ℝ)
    (hT : Measurable T) (hC : Measurable C) (hu : Measurable u) (hv : Measurable v)
    (hSep : IndepFun T C P)
    (hInd : iIndepFun (fun (i : Fin n) ω => C ω i) P)
    (hTLaw : Measure.map T P = μ)
    (hCLaw : ∀ i : Fin n, Measure.map (fun ω => C ω i) P = μ) :
    Measure.map (fun ω => (u (T ω), fun i => v (C ω i))) P =
      (Measure.map u μ).prod (Measure.pi (fun _ : Fin n => Measure.map v μ)) := by
  have hψ : Measurable (fun c : Fin n → A => fun i => v (c i)) := by
    apply measurable_pi_lambda
    intro i
    exact hv.comp (measurable_pi_apply i)
  have hS : Measurable (fun ω i => v (C ω i)) := hψ.comp hC
  have hV : Measurable (fun ω => u (T ω)) := hu.comp hT
  have hSep' : IndepFun (fun ω => u (T ω)) (fun ω i => v (C ω i)) P :=
    hSep.comp hu hψ
  have hO : Measure.map (fun ω => u (T ω)) P = Measure.map u μ := by
    change Measure.map (u ∘ T) P = _
    rw [← Measure.map_map hu hT, hTLaw]
  exact independent_split_score_law P _ _ hV hS hSep' _ _ hO
    (iid_score_vector_law P μ C v hC hv hInd hCLaw)

/-- Theorem 1(i) for IID raw observations and fixed fitted functions, without
an additional joint score-law assumption. -/
theorem theorem1i_symmetricITE_of_iid_observations {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A) [IsProbabilityMeasure μ]
    (T : Ω → A) (C : Ω → Fin n → A) (t y0 y1 v : A → ℝ)
    (hT : Measurable T) (hC : Measurable C)
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1) (hv : Measurable v)
    (hSep : IndepFun T C P)
    (hInd : iIndepFun (fun (i : Fin n) ω => C ω i) P)
    (hTLaw : Measure.map T P = μ)
    (hCLaw : ∀ i : Fin n, Measure.map (fun ω => C ω i) P = μ)
    (hF : ∀ q : ℝ, (Measure.map v μ) (Set.Iic q) ≤
      (Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ) (Set.Iic q))
    (α : ℝ) (ha : 0 ≤ α) (ha1 : α < 1) :
    1 - α ≤ (P {ω | ite (y0 (T ω)) (y1 (T ω)) ∈ symmetricPredictionSet (t (T ω))
      (empiricalOrder Finset.univ (fun i => v (C ω i))
        (Nat.ceil (((n : ℝ)+1)*(1-α))))}).toReal := by
  let u : A → ℝ := fun a => |t a - ite (y0 a) (y1 a)|
  have hu : Measurable u := (ht.sub (h1.sub h0)).abs
  letI : IsProbabilityMeasure (Measure.map u μ) := ⟨by
    rw [Measure.map_apply hu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  letI : IsProbabilityMeasure (Measure.map v μ) := ⟨by
    rw [Measure.map_apply hv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hS : Measurable (fun ω i => v (C ω i)) := by
    apply measurable_pi_lambda
    intro i
    exact hv.comp ((measurable_pi_apply i).comp hC)
  have hL := iid_observations_split_score_law P μ T C u v hT hC hu hv
    hSep hInd hTLaw hCLaw
  exact theorem1i_symmetricITE P (t ∘ T) (y0 ∘ T) (y1 ∘ T) _
    (ht.comp hT) (h0.comp hT) (h1.comp hT) hS (Measure.map u μ) (Measure.map v μ)
    hL hF α ha ha1

/-- A threshold chosen from the two score laws, before any calibration size.
In the non-FOSD case it is one minus the pseudo CDF at the last crossing. -/
theorem theorem1ii_uniform_score_laws
    (ρOracle ρPseudo : Measure ℝ) [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hsign : FiniteSignChanges (fun q => cdf ρPseudo q - cdf ρOracle q)) :
    ∃ αStar : ℝ, 0 < αStar ∧ αStar ≤ 1 ∧
      (((∀ q : ℝ, cdf ρPseudo q ≤ cdf ρOracle q) ∧ αStar = 1) ∨
        ((¬ ∀ q : ℝ, cdf ρPseudo q ≤ cdf ρOracle q) ∧
          ∃ v : ℝ, v = sSup {q : ℝ | cdf ρOracle q < cdf ρPseudo q} ∧
          cdf ρPseudo v < 1 ∧ (∀ q : ℝ, v ≤ q → cdf ρPseudo q ≤ cdf ρOracle q) ∧
          αStar = 1 - cdf ρPseudo v)) ∧
      ∀ n : ℕ, 0 < n → ∀ α : ℝ, 0 < α → α < αStar →
        1 - α - Real.exp (-2 * (n : ℝ) * (αStar - α) ^ 2) ≤
          ((ρOracle.prod (Measure.pi (fun _ : Fin n => ρPseudo)))
            (splitCoverageEvent (Nat.ceil (((n : ℝ) + 1) * (1 - α))))).toReal := by
  by_cases hglobal : ∀ q : ℝ, cdf ρPseudo q ≤ cdf ρOracle q
  · refine ⟨1, zero_lt_one, le_rfl, Or.inl ⟨hglobal, rfl⟩, ?_⟩
    intro n hn α hα0 hα1
    have hF : ∀ q : ℝ, ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q) := by
      intro q
      rw [← ofReal_cdf ρPseudo q, ← ofReal_cdf ρOracle q]
      exact ENNReal.ofReal_le_ofReal (hglobal q)
    have hc := theorem1i_iid_scores n ρOracle ρPseudo α (le_of_lt hα0) hα1 hF
    linarith [Real.exp_pos (-2 * (n : ℝ) * (1 - α) ^ 2)]
  · obtain ⟨v, hvSup, hv, hlocal⟩ :=
      (cdf_last_crossing_of_mcx ρOracle ρPseudo hiO hiP hmcx hsign).resolve_left hglobal
    have he : cdf ρPseudo v = (ρPseudo (Set.Iic v)).toReal := cdf_eq_real ρPseudo v
    have hF : ∀ q : ℝ, v ≤ q → ρPseudo (Set.Iic q) ≤ ρOracle (Set.Iic q) := by
      intro q hq
      rw [← ofReal_cdf ρPseudo q, ← ofReal_cdf ρOracle q]
      exact ENNReal.ofReal_le_ofReal (hlocal q hq)
    refine ⟨1 - (ρPseudo (Set.Iic v)).toReal, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith [ENNReal.toReal_nonneg (a := ρPseudo (Set.Iic v))]
    · exact Or.inr ⟨hglobal, v, hvSup, hv, hlocal, by rw [he]⟩
    · intro n hn α hα0 hαstar
      have hα1 : α < 1 := by
        have hnon := ENNReal.toReal_nonneg (a := ρPseudo (Set.Iic v))
        linarith
      exact theorem1ii_iid_scores_of_local_fosd n hn ρOracle ρPseudo v α
        (le_of_lt hα0) hα1 hαstar hF

/-- Corrected Theorem 1(ii) for IID raw observations and fixed fitted functions.
The score laws determine a single positive threshold before the calibration
size or sampling maps are chosen. The last-crossing formula is part of the
conclusion (with a separate globally FOSD-ordered case). -/
theorem theorem1ii_symmetricITE_of_iid_observations {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A) [IsProbabilityMeasure μ]
    (t y0 y1 v : A → ℝ)
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1) (hv : Measurable v)
    (hiO : Integrable (fun x : ℝ => x) (Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ))
    (hiP : Integrable (fun x : ℝ => x) (Measure.map v μ))
    (hmcx : FiniteIncreasingConvexLE (Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ)
      (Measure.map v μ) id id)
    (hsign : FiniteSignChanges (fun q => cdf (Measure.map v μ) q -
      cdf (Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ) q)) :
    let ρOracle := Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ
    let ρPseudo := Measure.map v μ
    ∃ αStar : ℝ, 0 < αStar ∧ αStar ≤ 1 ∧
      (((∀ q : ℝ, cdf ρPseudo q ≤ cdf ρOracle q) ∧ αStar = 1) ∨
        ((¬ ∀ q : ℝ, cdf ρPseudo q ≤ cdf ρOracle q) ∧
          ∃ b : ℝ, b = sSup {q : ℝ | cdf ρOracle q < cdf ρPseudo q} ∧
          cdf ρPseudo b < 1 ∧ (∀ q : ℝ, b ≤ q → cdf ρPseudo q ≤ cdf ρOracle q) ∧
          αStar = 1 - cdf ρPseudo b)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (T : Ω → A) (C : Ω → Fin n → A),
        Measurable T → Measurable C → IndepFun T C P →
        iIndepFun (fun (i : Fin n) ω => C ω i) P →
        Measure.map T P = μ →
        (∀ i : Fin n, Measure.map (fun ω => C ω i) P = μ) →
        ∀ α : ℝ, 0 < α → α < αStar →
          1 - α - Real.exp (-2 * (n : ℝ) * (αStar - α) ^ 2) ≤
            (P {ω | ite (y0 (T ω)) (y1 (T ω)) ∈ symmetricPredictionSet (t (T ω))
              (empiricalOrder Finset.univ (fun i => v (C ω i))
                (Nat.ceil (((n : ℝ)+1)*(1-α))))}).toReal := by
  let u : A → ℝ := fun a => |t a - ite (y0 a) (y1 a)|
  have hu : Measurable u := (ht.sub (h1.sub h0)).abs
  letI : IsProbabilityMeasure (Measure.map u μ) := ⟨by
    rw [Measure.map_apply hu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  letI : IsProbabilityMeasure (Measure.map v μ) := ⟨by
    rw [Measure.map_apply hv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨a, ha, ha1, hcross, hall⟩ := theorem1ii_uniform_score_laws
    (Measure.map u μ) (Measure.map v μ) hiO hiP hmcx hsign
  refine ⟨a, ha, ha1, hcross, ?_⟩
  intro n hn T C hT hC hSep hInd hTLaw hCLaw α hα hαa
  have hS : Measurable (fun ω i => v (C ω i)) := by
    apply measurable_pi_lambda
    intro i
    exact hv.comp ((measurable_pi_apply i).comp hC)
  have hL := iid_observations_split_score_law P μ T C u v hT hC hu hv
    hSep hInd hTLaw hCLaw
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (hαa.trans_le ha1)))
  change 1 - α - Real.exp (-2 * (n : ℝ) * (a - α)^2) ≤
    (P {ω | ite ((y0 ∘ T) ω) ((y1 ∘ T) ω) ∈ symmetricPredictionSet ((t ∘ T) ω)
      (empiricalOrder Finset.univ (fun i => v (C ω i)) k)}).toReal
  rw [(symmetricITE_coverage_transport P (t ∘ T) (y0 ∘ T) (y1 ∘ T) _
    (ht.comp hT) (h0.comp hT) (h1.comp hT) hS k hk).2]
  change 1 - α - Real.exp (-2 * (n : ℝ) * (a - α)^2) ≤
    ((Measure.map (fun ω => (u (T ω), fun i => v (C ω i))) P)
      (splitCoverageEvent k)).toReal
  rw [hL]
  exact hall n hn α hα hαa

end ConformalMeta

#print axioms ConformalMeta.iid_score_vector_law
#print axioms ConformalMeta.independent_split_score_law
#print axioms ConformalMeta.iid_observations_split_score_law
#print axioms ConformalMeta.theorem1i_symmetricITE_of_iid_observations
#print axioms ConformalMeta.theorem1ii_uniform_score_laws
#print axioms ConformalMeta.theorem1ii_symmetricITE_of_iid_observations

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-! Superquantile prediction events for fixed fitted functions. The test
score is independent of each entire calibration vector. The strong law
used by the earlier score theorem needs only pairwise independence within
the calibration sequence. -/

/-- The finite superquantile radius, with the conformal rank substituted. -/
noncomputable def superquantileFiniteRadius {n : ℕ} (α : ℝ) (s : Fin n → ℝ) : ℝ :=
  superquantileRadius s α (empiricalOrderReal s (Nat.ceil (((n : ℝ)+1)*(1-α))))

/-- The full radius is infinite when the conformal rank exceeds n. -/
noncomputable def superquantileCutoff {n : ℕ} (α : ℝ) (s : Fin n → ℝ) : WithTop ℝ :=
  if n < Nat.ceil (((n : ℝ)+1)*(1-α)) then ⊤ else (superquantileFiniteRadius α s : WithTop ℝ)

def superquantileScoreEvent {n : ℕ} (α : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {z | (z.1 : WithTop ℝ) ≤ superquantileCutoff α z.2}

theorem measurable_superquantileFiniteRadius {n : ℕ} (α : ℝ) (hα1 : α < 1) :
    Measurable (superquantileFiniteRadius (n := n) α) := by
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hα1))
  have hq := measurable_empiricalOrderReal (n := n) k hk
  have hsum : ∀ t : Finset (Fin n), Measurable (fun s : Fin n → ℝ =>
      ∑ i ∈ t, max (s i - empiricalOrderReal s k) 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Fin n → ℝ => (0 : ℝ)))
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((measurable_pi_apply i).sub hq).max measurable_const).add ih
  change Measurable (fun s : Fin n → ℝ => superquantileRadius s α (empiricalOrderReal s k))
  exact hq.add (((hsum Finset.univ).div measurable_const).div measurable_const)

theorem measurableSet_superquantileScoreEvent {n : ℕ} (α : ℝ) (hα1 : α < 1) :
    MeasurableSet (superquantileScoreEvent (n := n) α) := by
  by_cases h : n < Nat.ceil (((n : ℝ)+1)*(1-α))
  · have he : superquantileScoreEvent (n := n) α = Set.univ := by
      ext z
      simp [superquantileScoreEvent, superquantileCutoff, h]
    rw [he]
    exact MeasurableSet.univ
  · have he : superquantileScoreEvent (n := n) α =
        {z : ℝ × (Fin n → ℝ) | z.1 ≤ superquantileFiniteRadius α z.2} := by
      ext z
      simp [superquantileScoreEvent, superquantileCutoff, h, WithTop.coe_le_coe]
    rw [he]
    exact measurableSet_le measurable_fst
      ((measurable_superquantileFiniteRadius α hα1).comp measurable_snd)

/-- Each test-score section has exactly the coverage probability used in
 the earlier integrated score theorem, including the infinite-radius case. -/
theorem superquantileScoreEvent_section {n : ℕ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) (s : Fin n → ℝ) :
    (ρ ((fun x : ℝ => (x,s)) ⁻¹' superquantileScoreEvent α)).toReal =
      1 - superquantileMiscoverage ρ α s := by
  by_cases h : n < Nat.ceil (((n : ℝ)+1)*(1-α))
  · have he : (fun x : ℝ => (x,s)) ⁻¹' superquantileScoreEvent α = Set.univ := by
      ext x
      simp [superquantileScoreEvent, superquantileCutoff, h]
    rw [he, measure_univ]
    simp [superquantileMiscoverage, h]
  · have he : (fun x : ℝ => (x,s)) ⁻¹' superquantileScoreEvent α =
        Set.Iic (superquantileFiniteRadius α s) := by
      ext x
      simp [superquantileScoreEvent, superquantileCutoff, h, WithTop.coe_le_coe]
    rw [he]
    simp only [superquantileMiscoverage, if_neg h, sub_sub_cancel]
    change (ρ (Set.Iic (superquantileFiniteRadius α s))).toReal =
      cdf ρ (superquantileFiniteRadius α s)
    rw [cdf_eq_real] <;> rfl

/-- The integrated conditional coverage equals actual ITE coverage when
 the test score is independent of the calibration vector. -/
theorem superquantileITE_coverage_transport {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (t y0 y1 : Ω → ℝ) (S : Ω → Fin n → ℝ)
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1) (hS : Measurable S)
    (hInd : IndepFun (fun ω => |t ω - ite (y0 ω) (y1 ω)|) S P)
    (hLaw : Measure.map (fun ω => |t ω - ite (y0 ω) (y1 ω)|) P = ρ)
    (α : ℝ) (hα1 : α < 1) :
    MeasurableSet {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω) (superquantileCutoff α (S ω))} ∧
    (P {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω) (superquantileCutoff α (S ω))}).toReal =
      ∫ ω, (1 - superquantileMiscoverage ρ α (S ω)) ∂P := by
  let V : Ω → ℝ := fun ω => |t ω - ite (y0 ω) (y1 ω)|
  let E := superquantileScoreEvent (n := n) α
  have hV : Measurable V := (ht.sub (h1.sub h0)).abs
  have hVS : Measurable (fun ω => (V ω, S ω)) := hV.prodMk hS
  have hE : MeasurableSet E := measurableSet_superquantileScoreEvent α hα1
  have he : {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω) (superquantileCutoff α (S ω))} =
      (fun ω => (V ω, S ω)) ⁻¹' E := by
    ext ω
    exact mem_symmetricPredictionSet _ _ _
  rw [he]
  refine ⟨hE.preimage hVS, ?_⟩
  letI : IsProbabilityMeasure (Measure.map S P) := ⟨by
    rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap : Measure.map (fun ω => (V ω, S ω)) P = ρ.prod (Measure.map S P) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hS.aemeasurable).mp hInd, hLaw]
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun s => ρ ((fun x : ℝ => (x,s)) ⁻¹' E)
  have hf : Measurable f := measurable_measure_prodMk_right hE
  have hfS : Measurable (fun ω => f (S ω)) := hf.comp hS
  have hfin : ∀ᵐ ω ∂P, f (S ω) < ⊤ :=
    Eventually.of_forall (fun ω => measure_lt_top ρ _)
  calc
    (P ((fun ω => (V ω, S ω)) ⁻¹' E)).toReal =
        ((ρ.prod (Measure.map S P)) E).toReal := by
      rw [← Measure.map_apply hVS hE, hmap]
    _ = (∫⁻ s, f s ∂Measure.map S P).toReal := by
      rw [Measure.prod_apply_symm hE]
    _ = (∫⁻ ω, f (S ω) ∂P).toReal := by rw [lintegral_map hf hS]
    _ = ∫ ω, (f (S ω)).toReal ∂P := (integral_toReal hfS.aemeasurable hfin).symm
    _ = ∫ ω, (1 - superquantileMiscoverage ρ α (S ω)) ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => superquantileScoreEvent_section ρ α (S ω))

/-- Theorem 3 in terms of actual ITE prediction events, in the equivalent
 epsilon/eventual form of the lower asymptotic coverage bound. -/
theorem theorem3_symmetricITE {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρOracle ρPseudo : Measure ℝ)
    [IsProbabilityMeasure ρOracle] [IsProbabilityMeasure ρPseudo]
    (t y0 y1 : Ω → ℝ) (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hSep : ∀ n : ℕ, IndepFun (fun ω => |t ω - ite (y0 ω) (y1 ω)|)
      (fun ω (i : Fin n) => X i.val ω) P)
    (hO : Measure.map (fun ω => |t ω - ite (y0 ω) (y1 ω)|) P = ρOracle)
    (hiO : Integrable (fun x : ℝ => x) ρOracle)
    (hiP : Integrable (fun x : ℝ => x) ρPseudo)
    (hmcx : FiniteIncreasingConvexLE ρOracle ρPseudo id id)
    (hc : Continuous (cdf ρPseudo : ℝ → ℝ))
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P ρPseudo)
    (hnon : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - α - ε ≤ (P {ω | ite (y0 ω) (y1 ω) ∈ symmetricPredictionSet (t ω)
        (superquantileCutoff α (fun i : Fin n => X i.val ω))}).toReal := by
  intro ε hε
  filter_upwards [theorem3_superquantile_scores P ρOracle ρPseudo X hX hiO hiP hmcx hc
    hind hlaw hnon α hα hα1 ε hε] with n hn
  have hS : Measurable (fun ω (i : Fin n) => X i.val ω) := by
    apply measurable_pi_lambda
    intro i
    exact hX i.val
  rw [(superquantileITE_coverage_transport P ρOracle t y0 y1 _ ht h0 h1 hS
    (hSep n) hO α hα1).2]
  exact hn

end ConformalMeta

#print axioms ConformalMeta.measurable_superquantileFiniteRadius
#print axioms ConformalMeta.measurableSet_superquantileScoreEvent
#print axioms ConformalMeta.superquantileScoreEvent_section
#print axioms ConformalMeta.superquantileITE_coverage_transport
#print axioms ConformalMeta.theorem3_symmetricITE

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-! Raw sampling for Theorem 3 and averaging over an independent training
sample. The latter lemmas allow the prediction event to depend measurably on
training data. Their conditional hypotheses are not assumed to be uniform
in the training realization. -/

theorem theorem3_symmetricITE_of_iid_observations {Ω A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure A) [IsProbabilityMeasure μ]
    (T : Ω → A) (C : ℕ → Ω → A) (t y0 y1 v : A → ℝ)
    (hT : Measurable T) (hC : ∀ i, Measurable (C i))
    (ht : Measurable t) (h0 : Measurable y0) (h1 : Measurable y1) (hv : Measurable v)
    (hSep : ∀ n : ℕ, IndepFun T (fun ω (i : Fin n) => C i.val ω) P)
    (hInd : Pairwise (fun i j => IndepFun (C i) (C j) P))
    (hTLaw : Measure.map T P = μ) (hCLaw : ∀ i, Measure.map (C i) P = μ)
    (hiO : Integrable (fun x : ℝ => x) (Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ))
    (hiP : Integrable (fun x : ℝ => x) (Measure.map v μ))
    (hmcx : FiniteIncreasingConvexLE (Measure.map (fun a => |t a - ite (y0 a) (y1 a)|) μ)
      (Measure.map v μ) id id)
    (hc : Continuous (cdf (Measure.map v μ) : ℝ → ℝ))
    (hnon : ∀ a, 0 ≤ v a) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - α - ε ≤ (P {ω | ite (y0 (T ω)) (y1 (T ω)) ∈ symmetricPredictionSet (t (T ω))
        (superquantileCutoff α (fun i : Fin n => v (C i.val ω)))}).toReal := by
  let u : A → ℝ := fun a => |t a - ite (y0 a) (y1 a)|
  let X : ℕ → Ω → ℝ := fun i => v ∘ C i
  have hu : Measurable u := (ht.sub (h1.sub h0)).abs
  letI : IsProbabilityMeasure (Measure.map u μ) := ⟨by
    rw [Measure.map_apply hu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  letI : IsProbabilityMeasure (Measure.map v μ) := ⟨by
    rw [Measure.map_apply hv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hX : ∀ i, Measurable (X i) := fun i => hv.comp (hC i)
  have hSep' (n : ℕ) : IndepFun (fun ω => |t (T ω) - ite (y0 (T ω)) (y1 (T ω))|)
      (fun ω (i : Fin n) => X i.val ω) P := by
    have hψ : Measurable (fun c : Fin n → A => fun i => v (c i)) := by
      apply measurable_pi_lambda
      intro i
      exact hv.comp (measurable_pi_apply i)
    exact (hSep n).comp hu hψ
  have hO : Measure.map (u ∘ T) P = Measure.map u μ := by
    rw [← Measure.map_map hu hT, hTLaw]
  have hind' : Pairwise (fun i j => IndepFun (X i) (X j) P) := by
    intro i j hij
    exact (hInd hij).comp hv hv
  have hlaw : ∀ i, IdentDistrib (X i) (id : ℝ → ℝ) P (Measure.map v μ) := by
    intro i
    refine ⟨(hX i).aemeasurable, measurable_id.aemeasurable, ?_⟩
    change Measure.map (v ∘ C i) P = Measure.map id (Measure.map v μ)
    rw [← Measure.map_map hv (hC i), hCLaw i, Measure.map_id]
  have hn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω :=
    Eventually.of_forall (fun ω i => hnon (C i ω))
  exact theorem3_symmetricITE P (Measure.map u μ) (Measure.map v μ)
    (t ∘ T) (y0 ∘ T) (y1 ∘ T) (ht.comp hT) (h0.comp hT) (h1.comp hT)
    X hX hSep' hO hiO hiP hmcx hc hind' hlaw hn α hα hα1

/-- The conditional coverage given a training realization, under a product
law of the remaining observations and training data. -/
noncomputable def trainingCoverage {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) (E : Set (A × D)) (d : D) : ℝ :=
  (ρ ((fun a : A => (a,d)) ⁻¹' E)).toReal

theorem trainingCoverage_measurable_bounded {A D : Type*}
    [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (E : Set (A × D)) (hE : MeasurableSet E) :
    Measurable (trainingCoverage ρ E) ∧ ∀ d, 0 ≤ trainingCoverage ρ E d ∧ trainingCoverage ρ E d ≤ 1 := by
  refine ⟨ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hE), ?_⟩
  intro d
  have hle : ρ ((fun a : A => (a,d)) ⁻¹' E) ≤ (1 : ℝ≥0∞) := by
    calc
      _ ≤ ρ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa only [trainingCoverage, ENNReal.toReal_one] using
    (ENNReal.toReal_mono ENNReal.one_ne_top hle)

/-- Integrating the conditional prediction probability recovers the joint
prediction probability, by Fubini for the measurable prediction event. -/
theorem trainingCoverage_integral {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (ν : Measure D) [IsProbabilityMeasure ν]
    (E : Set (A × D)) (hE : MeasurableSet E) :
    ((ρ.prod ν) E).toReal = ∫ d, trainingCoverage ρ E d ∂ν := by
  let f : D → ℝ≥0∞ := fun d => ρ ((fun a : A => (a,d)) ⁻¹' E)
  have hf : Measurable f := measurable_measure_prodMk_right hE
  have hfin : ∀ᵐ d ∂ν, f d < ⊤ :=
    Eventually.of_forall (fun d => measure_lt_top ρ _)
  calc
    ((ρ.prod ν) E).toReal = (∫⁻ d, f d ∂ν).toReal := by
      rw [Measure.prod_apply_symm hE]
    _ = ∫ d, trainingCoverage ρ E d ∂ν := (integral_toReal hf.aemeasurable hfin).symm

/-- Any common finite-sample conditional lower bound holds marginally. -/
theorem trainingCoverage_lower_bound {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (ν : Measure D) [IsProbabilityMeasure ν]
    (E : Set (A × D)) (hE : MeasurableSet E) (b : ℝ)
    (hb : ∀ᵐ d ∂ν, b ≤ trainingCoverage ρ E d) :
    b ≤ ((ρ.prod ν) E).toReal := by
  have h := trainingCoverage_measurable_bounded ρ E hE
  have hi : Integrable (trainingCoverage ρ E) ν := by
    apply (integrable_const (1 : ℝ)).mono h.1.aestronglyMeasurable
    exact Eventually.of_forall (fun d => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (h.2 d).1, abs_one]
      exact (h.2 d).2)
  rw [trainingCoverage_integral ρ ν E hE]
  have hm := integral_mono_ae (integrable_const b) hi hb
  simpa using hm

/-- Conditional asymptotic lower bounds imply the same marginal bound,
even when the eventual sample size depends on the training realization. -/
theorem trainingCoverage_asymptotic_lower_bound {A D : Type*}
    [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (ν : Measure D) [IsProbabilityMeasure ν]
    (E : ℕ → Set (A × D)) (hE : ∀ n, MeasurableSet (E n))
    (α : ℝ) (hα : 0 ≤ α)
    (ha : ∀ᵐ d ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      1 - α - ε ≤ trainingCoverage ρ (E n) d) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 1 - α - ε ≤ ((ρ.prod ν) (E n)).toReal := by
  let f : ℕ → D → ℝ := fun n d => 1 - trainingCoverage ρ (E n) d
  have hb (n : ℕ) := trainingCoverage_measurable_bounded ρ (E n) (hE n)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.sub (hb n).1
  have hf0 (n : ℕ) (d : D) : 0 ≤ f n d := sub_nonneg.mpr ((hb n).2 d).2
  have hf1 (n : ℕ) (d : D) : f n d ≤ 1 := by
    dsimp [f]
    linarith [((hb n).2 d).1]
  have ha' : ∀ᵐ d ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n d ≤ α + ε := by
    filter_upwards [ha] with d hd
    intro ε hε
    filter_upwards [hd ε hε] with n hn
    dsimp [f]
    linarith
  intro ε hε
  filter_upwards [integral_eventually_le_of_ae_eventually ν f hf hf0 hf1 α hα ha' ε hε] with n hn
  have hi : Integrable (trainingCoverage ρ (E n)) ν := by
    apply (integrable_const (1 : ℝ)).mono (hb n).1.aestronglyMeasurable
    exact Eventually.of_forall (fun d => by
      simp only [Real.norm_eq_abs, abs_of_nonneg ((hb n).2 d).1, abs_one]
      exact ((hb n).2 d).2)
  change (∫ d, (1 - trainingCoverage ρ (E n) d) ∂ν) ≤ α + ε at hn
  rw [integral_sub (integrable_const (1 : ℝ)) hi] at hn
  simp at hn
  rw [trainingCoverage_integral ρ ν (E n) (hE n)]
  linarith

end ConformalMeta

#print axioms ConformalMeta.theorem3_symmetricITE_of_iid_observations
#print axioms ConformalMeta.trainingCoverage_measurable_bounded
#print axioms ConformalMeta.trainingCoverage_integral
#print axioms ConformalMeta.trainingCoverage_lower_bound
#print axioms ConformalMeta.trainingCoverage_asymptotic_lower_bound

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-! Final causal-score bridge: identify the score pushforwards in the
coverage statements with the stochastic comparisons established from the
potential-outcome model. -/

/-- A finite-utility comparison is invariant under passage to score laws. -/
theorem finite_mcx_score_laws {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (V : A → ℝ) (U : B → ℝ)
    (hV : Measurable V) (hU : Measurable U)
    (h : FiniteIncreasingConvexLE μ ν V U) :
    FiniteIncreasingConvexLE (Measure.map V μ) (Measure.map U ν) id id := by
  intro u hu hm hc hi hj
  change Integrable u (Measure.map V μ) at hi
  change Integrable u (Measure.map U ν) at hj
  change (∫ x, u x ∂(Measure.map V μ)) ≤ ∫ x, u x ∂(Measure.map U ν)
  have hi' : Integrable (fun x => u (V x)) μ :=
    (integrable_map_measure hu.aestronglyMeasurable hV.aemeasurable).mp hi
  have hj' : Integrable (fun x => u (U x)) ν :=
    (integrable_map_measure hu.aestronglyMeasurable hU.aemeasurable).mp hj
  rw [integral_map hV.aemeasurable hu.aestronglyMeasurable,
    integral_map hU.aemeasurable hu.aestronglyMeasurable]
  exact h u hu hm hc hi' hj'

/-- Factual outcome: consistency selects the potential outcome of the
assigned treatment. -/
def factualOutcome (y0 y1 : ℝ) (w : Bool) : ℝ :=
  if w = true then y1 else y0

/-- Algebraic observability identity for Lean's totalized IPW formula.
For interpretation as an ordinary IPW score, require a propensity in [0,1]
and a nonzero selected denominator: p ≠ 0 if treated, 1 - p ≠ 0 if control.
Strict positivity 0 < p < 1 suffices for both branches. At a zero selected
denominator the inverse-weighted term is zero in Lean, not a defined IPW score. -/
theorem ipw_score_observed (p t y0 y1 : ℝ) (w : Bool) :
    (if w = true then |t - ipwT p y1| else |t - ipwC p y0|) =
      |t - (if w = true then ipwT p (factualOutcome y0 y1 w)
        else ipwC p (factualOutcome y0 y1 w))| := by
  cases w <;> rfl

/-- Algebraic observability identity for Lean's totalized DR formula.
Interpretation as an ordinary DR score requires a propensity in [0,1] and
a nonzero selected denominator (strict positivity suffices). At a zero
selected denominator Lean returns the fitted contrast m1 - m0 for the
pseudo-outcome; the ordinary inverse-weighted score is undefined there. -/
theorem dr_score_observed (p t y0 y1 m0 m1 : ℝ) (w : Bool) :
    (if w = true then |t - drT p y1 m0 m1| else |t - drC p y0 m0 m1|) =
      |t - (if w = true then drT p (factualOutcome y0 y1 w) m0 m1
        else drC p (factualOutcome y0 y1 w) m0 m1)| := by
  cases w <;> rfl

/-- Theorem 2(ii) directly on the laws of the scores of a raw observation.
These are the same pushforward laws that occur in the IID coverage theorems.
The fitted functions are fixed; the propensity is the true propensity. -/
theorem theorem2ii_raw_score_laws
    {S C : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace C]
    {P : Measure S} [IsProbabilityMeasure P]
    {X : S → C} {Y : S → ℝ × ℝ} {W : S → Bool}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hInd : CondIndepFun (MeasurableSpace.comap X ‹MeasurableSpace C›)
      hX.comap_le Y W P)
    (p t m0 m1 : C → ℝ) (hp : Measurable p) (ht : Measurable t)
    (hm0 : Measurable m0) (hm1 : Measurable m1)
    (hPos : ∀ x, 0 < p x ∧ p x < 1)
    (hPropT : P[(W ⁻¹' ({true} : Set Bool)).indicator (fun _ : S => (1 : ℝ)) |
      MeasurableSpace.comap X ‹MeasurableSpace C›] =ᵐ[P] fun s => p (X s)) :
    let L := fun s => (X s, Y s)
    let J := fun s => ((X s, Y s), W s)
    let V := fun z : C × (ℝ × ℝ) => |t z.1 - ite z.2.1 z.2.2|
    let U := binarySelect (fun z : C × (ℝ × ℝ) => |t z.1 - ipwT (p z.1) z.2.2|)
      (fun z => |t z.1 - ipwC (p z.1) z.2.1|)
    let D := binarySelect (fun z : C × (ℝ × ℝ) => |t z.1 - drT (p z.1) z.2.2 (m0 z.1) (m1 z.1)|)
      (fun z => |t z.1 - drC (p z.1) z.2.1 (m0 z.1) (m1 z.1)|)
    FiniteIncreasingConvexLE (Measure.map (V ∘ L) P) (Measure.map (U ∘ J) P) id id ∧
      FiniteIncreasingConvexLE (Measure.map (V ∘ L) P) (Measure.map (D ∘ J) P) id id := by
  dsimp only
  let L := fun s => (X s, Y s)
  let J := fun s => ((X s, Y s), W s)
  let V := fun z : C × (ℝ × ℝ) => |t z.1 - ite z.2.1 z.2.2|
  let U := binarySelect (fun z : C × (ℝ × ℝ) => |t z.1 - ipwT (p z.1) z.2.2|)
    (fun z => |t z.1 - ipwC (p z.1) z.2.1|)
  let D := binarySelect (fun z : C × (ℝ × ℝ) => |t z.1 - drT (p z.1) z.2.2 (m0 z.1) (m1 z.1)|)
    (fun z => |t z.1 - drC (p z.1) z.2.1 (m0 z.1) (m1 z.1)|)
  have hL : Measurable L := hX.prodMk hY
  have hJ : Measurable J := hL.prodMk hW
  have hq : Measurable (fun z : C × (ℝ × ℝ) => p z.1) := hp.comp measurable_fst
  have hT : Measurable (fun z : C × (ℝ × ℝ) => t z.1) := ht.comp measurable_fst
  have hy0 : Measurable (fun z : C × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  have hy1 : Measurable (fun z : C × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
  have hM0 : Measurable (fun z : C × (ℝ × ℝ) => m0 z.1) := hm0.comp measurable_fst
  have hM1 : Measurable (fun z : C × (ℝ × ℝ) => m1 z.1) := hm1.comp measurable_fst
  have hV : Measurable V := (hT.sub (hy1.sub hy0)).abs
  have hU : Measurable U := measurable_binarySelect _ _ (hT.sub (hy1.div hq)).abs
    (hT.sub (hy0.neg.div (measurable_const.sub hq))).abs
  have hD : Measurable D := measurable_binarySelect _ _
    (hT.sub (((hy1.sub hM1).div hq).add (hM1.sub hM0))).abs
    (hT.sub (((hy0.sub hM0).neg.div (measurable_const.sub hq)).add (hM1.sub hM0))).abs
  obtain ⟨hIPW, hDR⟩ := theorem2ii_finite hX hY hW hInd p t m0 m1 hp ht hm0 hm1 hPos hPropT
  have hI := finite_mcx_score_laws (Measure.map L P) (Measure.map J P) V U hV hU hIPW
  have hR := finite_mcx_score_laws (Measure.map L P) (Measure.map J P) V D hV hD hDR
  rw [Measure.map_map hV hL, Measure.map_map hU hJ] at hI
  rw [Measure.map_map hV hL, Measure.map_map hD hJ] at hR
  exact ⟨hI, hR⟩

end ConformalMeta

#print axioms ConformalMeta.finite_mcx_score_laws
#print axioms ConformalMeta.ipw_score_observed
#print axioms ConformalMeta.dr_score_observed
#print axioms ConformalMeta.theorem2ii_raw_score_laws
