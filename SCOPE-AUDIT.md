# Mathematical scope audit — review-revision candidate v0.32

Source: Ahmed M. Alaa, Zaid Ahmad, Mark van der Laan, *Conformal Meta-learners for Predictive Inference of Individual Treatment Effects*, arXiv:2308.14895v2 (3 December 2026), https://arxiv.org/html/2308.14895v2. The original 2023 version is not the primary target, except for the SOSD counterexample.

Historical verification baseline (v0.31, submitted commit `43020cd5eae98a870f1904dd9513fb7bdfdd6954`): both Challenge and Solution compiled locally; the Solution produced 183 axiom reports, with no `sorryAx` dependencies. GitHub CI Comparator and Palomar mechanical verification passed. The Palomar automated editorial review dated 2026-12-11T08:05:17Z requested changes; registration was not offered. The v0.32 revision addresses those findings. On 11 December 2026, both Challenge and Solution compiled locally (exit codes 0); all 184 Solution axiom reports listed only propext, Classical.choice and Quot.sound, with no sorryAx. Independent Comparator verification and renewed Palomar editorial review remain pending. No acceptance of the revised snapshot is claimed. This is a statement inventory, not an independent fidelity certification.

| Paper result | Representative declarations in namespace `ConformalMeta` | Scope / remaining qualification |
|---|---|---|
| Theorem 1(i) | `theorem1i_symmetricITE_of_iid_observations` | Actual ITE event, independent observations, fixed measurable fitted functions, FOSD hypothesis. Training averaging available separately. |
| Theorem 1(ii) | `theorem1ii_symmetricITE_of_iid_observations`, `cdf_last_crossing_of_mcx` | Explicit finite first moments for both laws, finite sign changes, one positive threshold chosen before every calibration size and sampling map, exponential slack. The conclusion includes the last-crossing relation, with threshold one in the globally FOSD-ordered case. The previous fixed-size helpers are retained as weaker corollaries only. |
| Theorem 2(i) | `theorem2i_x_not_dominate`, `theorem2i_oracle_not_dominate`, `xFairLaw_propensity` | Explicit score-law countermodels using randomized treatment and constant potential outcomes. Full model-interface instantiation remains separate. |
| Theorem 2(ii) | `theorem2ii_finite`, `theorem2ii_extended`, `theorem2ii_shifted_tail`, `theorem2ii_raw_score_laws` (new) | True known propensity, positivity, unconfoundedness, standard Borel sample space, measurable fixed functions. Finite-utility order and extended nonnegative utility order are separate definitions. The raw pushforward bridge passed the local audit. |
| Theorem 3 | `theorem3_symmetricITE_of_iid_observations`, `trainingCoverage_asymptotic_lower_bound` | Continuous pseudo-score CDF, finite first moments of both score laws, nonnegative pseudo-scores, fixed fitted functions for calibration limit. Epsilon/eventual formulation of liminf. Averaging over independent training is a separate theorem. |
| Lemma A1 | `lemmaA1_fosd`, `lemmaA1_sosd`, `lemmaA1_mcx` | Kernel marginalization; appropriate integrability required for real utility integrals. |
| Lemma A2 | `lemmaA2_finite`, `lemmaA2_extended` | Bernoulli mixture comparison. |
| Lemma A3 | `lemmaA3_mcx_equal_law_obstruction` | The literal strict negative-to-positive CDF sign-change condition fails for equal point masses. An alternative approximation characterization is not proved; this is an obstruction, not a proof of the lemma. |
| Lemma A4 | `cdf_last_crossing_of_mcx` | Direct integrated-tail argument with explicit first moments; does not depend on Lemma A3. |
| Signed residual / quantile score | `signed_score_sosd_of_mix`, `quantileScore_mcx_of_mix`, `quantileITE_coverage_transport` | Generic mixture comparison and interval membership; separate from a fully assembled fitted causal-model theorem. |
| Appendix A.5 | `a5_dr_branch_scores`, `a5_exact_last_crossing`, `a5_asymptotic_undercoverage` | Atomic score laws and exact threshold, asymptotic integrated conditional score coverage. Connecting all atoms to a single explicit causal probability space and joint ITE event remains separate. |
| Original SOSD claim | `original_sosd_no_uniform_alphaStar`, `original_sosd_coverage_eventually_zero` | Counterexample to a uniform-in-sample-size positive coverage range under the removed SOSD condition. |

## Observability and propensity denominators

`ipw_score_observed` and `dr_score_observed` are algebraic equalities for Lean's totalized real division. The statistical interpretation requires a propensity in [0,1] with p ≠ 0 on the treated branch and 1-p ≠ 0 on the control branch. Strict positivity 0 < p < 1 suffices. At a zero selected denominator the ordinary score is undefined, while Lean's totalized IPW residual equals |t| and its DR residual equals |t-(m1-m0)|. The causal dominance theorems separately require positivity.

## Licence

The Lean formalization and release documentation are licensed under the Apache License, Version 2.0 (Apache-2.0), as stated in the root `LICENSE` file and `formalization.yaml`. The underlying paper is a separately licensed source; its licence is not changed by this release.

## Submission boundary

Do not claim every assertion of the paper is formally proved. The finite-moment formulation of Theorem 1(ii), explicit oracle integrability in Theorem 3, the fixed-training interpretation, the equivalence of alternative stochastic-order definitions, and the Lemma A3 obstruction must be described accurately. The training averaging lemmas are not a derivation of all joint measurability or conditional independence properties of arbitrary fitting algorithms. Numerical experiments are outside this formalization.

The selected Challenge/Comparator surface retains the same 30 advertised theorem names, with the strengthened Theorem 1(ii) statement. The new uniform score-law helper is audited in Solution. The v0.32 candidate must be independently rechecked; historical verification of v0.31 does not certify the new commit. Local axiom output alone is insufficient.

Registry instructions: https://palomar-registry.org/how-to-submit ; https://github.com/PalomarRegistry/PalomarTemplate ; https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md .
