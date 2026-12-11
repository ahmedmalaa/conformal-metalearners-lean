# Mathematical scope audit — submission candidate v0.31

Source: Ahmed M. Alaa, Zaid Ahmad, Mark van der Laan, *Conformal Meta-learners for Predictive Inference of Individual Treatment Effects*, arXiv:2308.14895v2 (3 December 2026), https://arxiv.org/html/2308.14895v2. The original 2023 version is not the primary target, except for the SOSD counterexample.

Verification baseline: the user reported exit code 0, 183 axiom reports, and no sorryAx for v0.30 using Lean v4.35.0-rc2. Solution.lean is a byte-identical copy. The extracted Challenge and Comparator configuration have not yet been compiled or independently checked. This is a statement inventory, not an independent fidelity certification.

| Paper result | Representative declarations in namespace `ConformalMeta` | Scope / remaining qualification |
|---|---|---|
| Theorem 1(i) | `theorem1i_symmetricITE_of_iid_observations` | Actual ITE event, independent observations, fixed measurable fitted functions, FOSD hypothesis. Training averaging available separately. |
| Theorem 1(ii) | `theorem1ii_symmetricITE_of_iid_observations`, `cdf_last_crossing_of_mcx` | Explicit finite first moments for both laws, finite sign changes, existential positive threshold, exponential slack. No-crossing case handled separately. The named last-crossing characterization is a separate lemma, not built into the main coverage theorem's conclusion. |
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

## Submission boundary

Do not claim every assertion of the paper is formally proved. The finite-moment formulation of Theorem 1(ii), explicit oracle integrability in Theorem 3, the fixed-training interpretation, the equivalence of alternative stochastic-order definitions, and the Lemma A3 obstruction must be described accurately. The training averaging lemmas are not a derivation of all joint measurability or conditional independence properties of arbitrary fitting algorithms. Numerical experiments are outside this formalization.

The next step is to select an independently readable statement surface for Palomar, matching exact proved statements rather than the full informal paper. Use the existing local template's pinned toolchain and manifest, prepare Challenge/Solution and Comparator configuration, and disclose the AI-assisted proof development. Do not include unproved claims among the advertised results. The submission is not mechanically certified until Comparator passes; local axiom output alone is insufficient.

Registry instructions: https://palomar-registry.org/how-to-submit ; https://github.com/PalomarRegistry/PalomarTemplate ; https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md .
