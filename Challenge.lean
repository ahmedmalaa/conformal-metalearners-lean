module

public import Mathlib

@[expose] public section

/-!
# Conformal meta-learners: selected verified statements

Source: Alaa, Ahmad and van der Laan, arXiv:2308.14895v2.
This is an adapted statement surface, not a claim that the complete paper is proved.
See README.md and SCOPE-AUDIT.md for the mapping and limitations.
In every LE order the larger score is on the right. Utility integrals are restricted
to integrable utilities in the finite versions. The calibration rank is one-based;
when it exceeds the sample size the prediction set is all of R.
The original SOSD claim and strict version of Lemma A3 are represented by counterexamples.
The deliberate theorem holes are confined to this independent Challenge module.
-/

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

end ConformalMeta

namespace ConformalMeta
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Select the treated or control branch on the joint latent-state / treatment space. -/
def binarySelect (f g : Ω → ℝ) (z : Ω × Bool) : ℝ :=
  if z.2 = true then f z.1 else g z.1

end ConformalMeta

namespace ConformalMeta
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint law obtained by assigning treatment with probability p(x)
conditional on latent state x. The bounds on p are required in the theorem. -/
noncomputable def bernoulliJoint (μ : Measure Ω) (p : Ω → ℝ) :
    Measure (Ω × Bool) :=
  Measure.map (fun x => (x, true)) (μ.withDensity (fun x => ENNReal.ofReal (p x))) +
  Measure.map (fun x => (x, false)) (μ.withDensity (fun x => ENNReal.ofReal (1 - p x)))

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-- Increasing convex comparison for finite utility expectations, with the
larger score on the right. This is explicitly the finite-expectation version. -/
def FiniteIncreasingConvexLE {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConvexOn ℝ Set.univ u →
    Integrable (fun x => u (V x)) μ → Integrable (fun z => u (U z)) ν →
    (∫ x, u (V x) ∂μ) ≤ ∫ z, u (U z) ∂ν

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Increasing convex comparison for nonnegative scores, allowing infinite
expectations. Subtracting u(0) is harmless for probability measures and makes
the utility nonnegative on the support of the scores. -/
def ExtendedIncreasingConvexLE {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) (V : Ω → ℝ) (U : Ξ → ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConvexOn ℝ Set.univ u →
    (∫⁻ x, ENNReal.ofReal (u (V x) - u 0) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (u (U z) - u 0) ∂ν

end ConformalMeta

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
  sorry

end ConformalMeta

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
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The smallest observed score at or below which at least k observations lie.
The minimum of an empty set is +∞, so k greater than the calibration size
produces the usual infinite conformal radius. Multiplicities are counted on
indices before taking the image of qualifying score values. -/
noncomputable def empiricalOrder {ι : Type*} (t : Finset ι) (s : ι → ℝ)
    (k : ℕ) : WithTop ℝ := by
  classical
  exact ((t.filter (fun i => k ≤ (t.filter (fun j => s j ≤ s i)).card)).image s).min

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- An increasing chain in s, starting at x, with n strict sign changes.
Zero values are excluded. -/
def AlternatingFrom (f : ℝ → ℝ) (s : Set ℝ) : ℕ → ℝ → Prop
  | 0, x => x ∈ s ∧ f x ≠ 0
  | n + 1, x => x ∈ s ∧ ∃ y, x < y ∧ f x * f y < 0 ∧ AlternatingFrom f s n y

/-- Uniform finite bound on the number of strict sign changes. -/
def FiniteSignChanges (f : ℝ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ x : ℝ, ¬ AlternatingFrom f Set.univ N x

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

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
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

noncomputable def empiricalStopLoss {n : ℕ} (s : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin n, max (s i - t) 0) / (n : ℝ)

/-- Finite-threshold version of equation A.32. Here q is the calibration
quantile; the connection to empiricalOrder and its infinite case is separate. -/
noncomputable def superquantileRadius {n : ℕ} (s : Fin n → ℝ) (α q : ℝ) : ℝ :=
  q + empiricalStopLoss s q / α

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-- A real representative of the order statistic, with a harmless zero
fallback at the infinite threshold. The latter is handled separately. -/
noncomputable def empiricalOrderReal {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : ℝ :=
  (empiricalOrder Finset.univ s k).untopD 0

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def xFairPropensity : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def xFairLaw : Measure Bool :=
  bernoulliMeasure true false xFairPropensity

/-- Treatment is genuinely randomized, with strictly positive propensity. -/
theorem xFairLaw_propensity : xFairLaw.real {true} = 1 / 2 := by
  sorry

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

/-- Increasing-concave utility order (finite expectations), i.e. the
expected-utility formulation of SOSD. The larger score is on the right. -/
def FiniteIncreasingConcaveLE (μ ν : Measure ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Measurable u → Monotone u → ConcaveOn ℝ Set.univ u →
    Integrable u μ → Integrable u ν →
    (∫ x, u x ∂μ) ≤ ∫ x, u x ∂ν

/-- CDF formulation of FOSD. The larger score is on the right. -/
def ScoreFOSDLE (μ ν : Measure ℝ) : Prop :=
  ∀ q : ℝ, ν (Set.Iic q) ≤ μ (Set.Iic q)

/-- Theorem 2(i): the X-learner cannot universally dominate the oracle. -/
theorem theorem2i_x_not_dominate :
    ¬ ScoreFOSDLE (xConstantOracleLaw 1 1 (-1)) (xConstantScoreLaw 1 1 (-1) 0 0) ∧
    ¬ FiniteIncreasingConcaveLE (xConstantOracleLaw 1 1 (-1)) (xConstantScoreLaw 1 1 (-1) 0 0) ∧
    ¬ FiniteIncreasingConvexLE (xConstantOracleLaw 1 1 (-1)) (xConstantScoreLaw 1 1 (-1) 0 0) id id := by
  sorry

/-- Theorem 2(i): the oracle cannot universally dominate the X-learner. -/
theorem theorem2i_oracle_not_dominate :
    ¬ ScoreFOSDLE (xConstantScoreLaw 1 0 0 1 (-1)) (xConstantOracleLaw 1 0 0) ∧
    ¬ FiniteIncreasingConcaveLE (xConstantScoreLaw 1 0 0 1 (-1)) (xConstantOracleLaw 1 0 0) ∧
    ¬ FiniteIncreasingConvexLE (xConstantScoreLaw 1 0 0 1 (-1)) (xConstantOracleLaw 1 0 0) id id := by
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Lemma A1(i): conditional first-order dominance implies marginal dominance. -/
theorem lemmaA1_fosd {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (κ η : Kernel C ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ᵐ x ∂μ, ScoreFOSDLE (κ x) (η x)) :
    ScoreFOSDLE (μ.bind κ) (μ.bind η) := by
  sorry

/-- Lemma A1(ii): conditional increasing-concave utility dominance implies
marginal increasing-concave dominance for finite utility expectations. -/
theorem lemmaA1_sosd {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (κ η : Kernel C ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ᵐ x ∂μ, FiniteIncreasingConcaveLE (κ x) (η x)) :
    FiniteIncreasingConcaveLE (μ.bind κ) (μ.bind η) := by
  sorry

/-- Lemma A1(iii): conditional increasing-convex utility dominance implies
marginal increasing-convex dominance for finite utility expectations. -/
theorem lemmaA1_mcx {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (κ η : Kernel C ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ᵐ x ∂μ, FiniteIncreasingConvexLE (κ x) (η x) id id) :
    FiniteIncreasingConvexLE (μ.bind κ) (μ.bind η) id id := by
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

/-- Lemma A2 in the finite-expectation formulation. The constant propensity
Bernoulli joint law is the independent mixture of the two branches. -/
theorem lemmaA2_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ) (a b : Ω → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : Measurable a) (hb : Measurable b) :
    FiniteIncreasingConvexLE μ (bernoulliJoint μ (fun _ => p))
      (fun x => |p * a x + (1 - p) * b x|)
      (binarySelect (fun x => |a x|) (fun x => |b x|)) := by
  sorry

/-- Lemma A2 with nonnegative extended-real utility expectations. -/
theorem lemmaA2_extended {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ) (a b : Ω → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : Measurable a) (hb : Measurable b) :
    ExtendedIncreasingConvexLE μ (bernoulliJoint μ (fun _ => p))
      (fun x => |p * a x + (1 - p) * b x|)
      (binarySelect (fun x => |a x|) (fun x => |b x|)) := by
  sorry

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
  sorry

/-- Equation A.27, the conformal quantile-regression score. -/
noncomputable def quantileScore (l h y : ℝ) : ℝ := max (l - y) (y - h)

/-- A finite threshold gives exactly the expanded quantile prediction interval.
The statement also allows a negative threshold and an empty interval. -/
theorem quantileScore_le_iff (l h y q : ℝ) :
    quantileScore l h y ≤ q ↔ y ∈ Set.Icc (l - q) (h + q) := by
  sorry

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
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open scoped Classical

/-- The four possible branch scores for the DR example with exact fits. -/
theorem a5_dr_branch_scores (s p : ℝ) (hs : 0 < s) (hp : 0 < p)
    (hp1 : p < 1) :
    |(-s*p) - drT (1/2) 0 (s*p) 0| = 0 ∧
    |(-s*p) - drC (1/2) 0 (s*p) 0| = 2*s*p ∧
    |(-s*p) - drC (1/2) s (s*p) 0| = 2*s*(1-p) ∧
    |(-s*p) - ite 0 0| = s*p ∧
    |(-s*p) - ite s 0| = s*(1-p) := by
  sorry

/-- A finite atomic measure, with nonnegative real weights. -/
noncomputable def a5ThreeAtom (a b c w₁ w₂ w₃ : ℝ) : Measure ℝ :=
  ENNReal.ofReal w₁ • Measure.dirac a + ENNReal.ofReal w₂ • Measure.dirac b +
    ENNReal.ofReal w₃ • Measure.dirac c

/-- The score distributions in A.5, expressed as finite atomic measures. -/
noncomputable def a5OracleLaw (s p : ℝ) : Measure ℝ :=
  a5ThreeAtom (s*p) (s*(1-p)) 0 (1-p) p 0

noncomputable def a5PseudoLaw (s p : ℝ) : Measure ℝ :=
  a5ThreeAtom 0 (2*s*p) (2*s*(1-p)) (1/2) ((1-p)/2) (p/2)

/-- No positive distribution-free lower bound can be imposed on the
candidate crossing miscoverage p/2. The chosen p is also in (0,1/3). -/
theorem a5_arbitrarily_small_alphaStar (δ : ℝ) (hδ : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ p < 1/3 ∧ p/2 < δ := by
  sorry

/-- For any target alpha in (0,1/3), the example can choose a p for which
alphaStar < alpha < p, and the oracle coverage at the middle atom is
strictly below nominal. This is the algebraic part of A.5's limitation. -/
theorem a5_nominal_gap (α : ℝ) (hα : 0 < α) (hα3 : α < 1/3) :
    ∃ p : ℝ, 0 < p ∧ p < 1/3 ∧ p/2 < α ∧ α < p ∧ 1-p < 1-α := by
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical

/-- The least cutoff above which the pseudo CDF never exceeds the oracle CDF. -/
theorem a5_exact_last_crossing (s p : ℝ) (hs : 0 < s) (hp : 0 < p) (hp3 : p < 1/3) :
    IsLeast {v : ℝ | ∀ q : ℝ, v ≤ q → cdf (a5PseudoLaw s p) q ≤ cdf (a5OracleLaw s p) q}
      (s*(1-p)) := by
  sorry

/-- Independent test-score coverage conditional on a calibration vector.
An infinite conformal radius gives coverage one. -/
noncomputable def calibrationScoreCoverage {n : ℕ} (ρ : Measure ℝ) (α : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  let k := Nat.ceil (((n : ℝ)+1)*(1-α))
  if n < k then 1 else cdf ρ (empiricalOrderReal v k)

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
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical

/-- The already constructed randomized X-learner countermodel satisfies
 the original SOSD condition in the expected-utility formulation. -/
theorem original_sosd_x_countermodel :
    FiniteIncreasingConcaveLE (xConstantScoreLaw 1 1 (-1) 0 0)
      (xConstantOracleLaw 1 1 (-1)) := by
  sorry

/-- No positive coverage range works uniformly in calibration sample size
for the original SOSD condition. A sample-size-dependent range where all
radii are infinite is not ruled out by this counterexample. -/
theorem original_sosd_no_uniform_alphaStar :
    ¬ ∃ αStar : ℝ, 0 < αStar ∧ ∀ α : ℝ, 0 < α → α < αStar → α < 1 →
      ∀ n : ℕ, 0 < n → 1-α ≤
        calibrationScoreCoverage (xConstantOracleLaw 1 1 (-1)) α
          (fun _ : Fin n => (2 : ℝ)) := by
  sorry

/-- Boundary-case obstruction to the literal MCX statement of Lemma A3.
Equal point masses have the MCX relation (Definition 2), but no sequence
starting at that law can even make the first strict negative-positive step.
The required convergence and mean restrictions cannot repair this failure. -/
theorem lemmaA3_mcx_equal_law_obstruction :
    FiniteIncreasingConvexLE (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) id id ∧
    ¬ ∃ G : ℕ → Measure ℝ, G 0 = Measure.dirac (0 : ℝ) ∧
      ∀ j : ℕ, ∃ x y : ℝ, x < y ∧ cdf (G (j+1)) x < cdf (G j) x ∧
        cdf (G j) y < cdf (G (j+1)) y := by
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- A split conformal interval, including the infinite-radius case. -/
noncomputable def symmetricPredictionSet (t : ℝ) (q : WithTop ℝ) : Set ℝ :=
  WithTop.recTopCoe (C := fun _ => Set ℝ) Set.univ (fun r : ℝ => Set.Icc (t - r) (t + r)) q

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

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
  sorry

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
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

/-- The finite superquantile radius, with the conformal rank substituted. -/
noncomputable def superquantileFiniteRadius {n : ℕ} (α : ℝ) (s : Fin n → ℝ) : ℝ :=
  superquantileRadius s α (empiricalOrderReal s (Nat.ceil (((n : ℝ)+1)*(1-α))))

/-- The full radius is infinite when the conformal rank exceeds n. -/
noncomputable def superquantileCutoff {n : ℕ} (α : ℝ) (s : Fin n → ℝ) : WithTop ℝ :=
  if n < Nat.ceil (((n : ℝ)+1)*(1-α)) then ⊤ else (superquantileFiniteRadius α s : WithTop ℝ)

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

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
  sorry

/-- The conditional coverage given a training realization, under a product
law of the remaining observations and training data. -/
noncomputable def trainingCoverage {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) (E : Set (A × D)) (d : D) : ℝ :=
  (ρ ((fun a : A => (a,d)) ⁻¹' E)).toReal

/-- Any common finite-sample conditional lower bound holds marginally. -/
theorem trainingCoverage_lower_bound {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (ν : Measure D) [IsProbabilityMeasure ν]
    (E : Set (A × D)) (hE : MeasurableSet E) (b : ℝ)
    (hb : ∀ᵐ d ∂ν, b ≤ trainingCoverage ρ E d) :
    b ≤ ((ρ.prod ν) E).toReal := by
  sorry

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
  sorry

end ConformalMeta

namespace ConformalMeta
open MeasureTheory ProbabilityTheory Filter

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
  sorry

/-- Algebraic observability identity for Lean's totalized DR formula.
Interpretation as an ordinary DR score requires a propensity in [0,1] and
a nonzero selected denominator (strict positivity suffices). At a zero
selected denominator Lean returns the fitted contrast m1 - m0 for the
pseudo-outcome; the ordinary inverse-weighted score is undefined there. -/
theorem dr_score_observed (p t y0 y1 m0 m1 : ℝ) (w : Bool) :
    (if w = true then |t - drT p y1 m0 m1| else |t - drC p y0 m0 m1|) =
      |t - (if w = true then drT p (factualOutcome y0 y1 w) m0 m1
        else drC p (factualOutcome y0 y1 w) m0 m1)| := by
  sorry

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
  sorry

end ConformalMeta
