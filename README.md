# Lean 4 formalization of "Conformal Meta-learners for Predictive Inference of Individual Treatment Effects" (NeurIPS 2023)

Review-revision candidate v0.32. This is a source-based **adaptation of selected mathematical results**, not a formalization of every assertion of the paper.

Source: Ahmed M. Alaa, Zaid Ahmad, Mark van der Laan, [Conformal Meta-learners for Predictive Inference of Individual Treatment Effects](https://arxiv.org/abs/2308.14895v2), published at NeurIPS 2023 and revised 3 December 2026; original NeurIPS 2023 version for the SOSD erratum.

## Advertised statements

The independently stated Challenge contains 30 theorem declarations and 37 definitions selected from the verified development. The following statements are compared by `comparator.json`:

- `theorem1i_symmetricITE_of_iid_observations`: FOSD implies nominal marginal ITE coverage for independent test and jointly independent calibration observations, with fixed fitted functions.
- `theorem1ii_symmetricITE_of_iid_observations`: Finite-first-moment MCX and finite strict CDF sign changes give a single positive score-law threshold, chosen before every positive calibration size and sampling map, with exponential finite-sample slack. The conclusion identifies the threshold as one minus the pseudo-score CDF at the last crossing (one in the globally FOSD-ordered case).
- `theorem2i_x_not_dominate`: Explicit randomized constant-outcome X-learner model refuting universal pseudo-score dominance in all three orders.
- `theorem2i_oracle_not_dominate`: A second such model refutes universal dominance in the other direction.
- `xFairLaw_propensity`: The treatment law in those models assigns probability one half to treatment.
- `theorem2ii_raw_score_laws`: Known propensity, positivity and conditional independence imply finite-utility MCX for IPW and DR score pushforwards.
- `theorem2ii_extended`: Extended nonnegative utility comparison for IPW and DR under the same causal assumptions.
- `theorem2ii_shifted_tail`: Integrated upper-tail comparison at nonnegative thresholds for IPW and DR.
- `theorem3_symmetricITE_of_iid_observations`: Eventual epsilon formulation of the asymptotic superquantile ITE coverage bound, with both first moments finite and continuous pseudo-score CDF; pairwise independent calibration and independent test vector.
- `lemmaA1_fosd`: FOSD survives averaging over conditional Markov kernels.
- `lemmaA1_sosd`: Finite increasing-concave utility order survives kernel averaging.
- `lemmaA1_mcx`: Finite increasing-convex utility order survives kernel averaging.
- `lemmaA2_finite`: Bernoulli mixture absolute-score comparison for finite utilities.
- `lemmaA2_extended`: The same comparison with extended shifted utility expectations.
- `cdf_last_crossing_of_mcx`: Finite-moment MCX with finite strict sign changes yields global CDF order or a finite last crossing with pseudo CDF below one.
- `signed_score_sosd_of_mix`: Signed-score increasing-concave comparison under a propensity-weighted branch identity.
- `quantileScore_mcx_of_mix`: Quantile-score increasing-convex comparison under the analogous mixture identity.
- `quantileScore_le_iff`: A finite quantile score bound is equivalent to membership in the expanded interval.
- `a5_dr_branch_scores`: Algebraic DR and oracle scores for the exact-fit example.
- `a5_exact_last_crossing`: Exact last CDF crossing for the specified atomic laws.
- `a5_asymptotic_undercoverage`: For p/2 < alpha < p, integrated conditional coverage converges to 1-p, below nominal, for IID pseudo scores with the specified law.
- `a5_arbitrarily_small_alphaStar`: The candidate threshold p/2 can be arbitrarily small.
- `a5_nominal_gap`: Each alpha in (0,1/3) admits a parameter with strict nominal coverage shortfall.
- `original_sosd_x_countermodel`: The randomized X example meets the removed increasing-concave comparison.
- `original_sosd_no_uniform_alphaStar`: There is no uniform positive level with nominal coverage for all positive calibration sizes in that example.
- `lemmaA3_mcx_equal_law_obstruction`: Equal point masses satisfy MCX but cannot start a sequence with strict negative-to-positive CDF crossings at every step; not a proof of a corrected characterization.
- `trainingCoverage_lower_bound`: A conditional lower bound averaged over an independent training law gives a marginal lower bound for measurable events.
- `trainingCoverage_asymptotic_lower_bound`: Almost-everywhere eventual conditional lower bounds yield the analogous integrated asymptotic bound.
- `ipw_score_observed`: Algebraic observability identity for Lean’s totalized IPW formula. Ordinary IPW interpretation requires a propensity in [0,1] and a nonzero denominator on the selected treatment branch.
- `dr_score_observed`: Algebraic observability identity for Lean’s totalized DR formula. Ordinary DR interpretation requires a propensity in [0,1] and a nonzero selected denominator.

## Known limitations

See [SCOPE-AUDIT.md](SCOPE-AUDIT.md). The paper conditions on the training sets; the coverage statements use fixed measurable fitted functions, and generic training averaging is established separately. We do not claim a full formalization of arbitrary training algorithms or their joint measurability. Theorem 1(ii) and Theorem 3 explicitly require both score laws to have finite first moments; the latter is an explicit extra hypothesis compared with the paper's stated pseudo-score moment assumption. The finite utility and extended nonnegative utility formulations are not claimed equivalent in all generality. Theorem 2(i) and A.5 use separate concrete score laws, not a single assembled causal model interface. The strict Lemma A3 characterization is not proved; only its boundary obstruction is established. The A.4 score extensions are generic mixture results rather than end-to-end fitted-model theorems. Numerical experiments and all external stochastic-order characterization theorems are outside scope.

## Reproduction

Use the existing PalomarTemplate project and its pinned Lean v4.35.0-rc2 and mathlib manifest; do not update dependencies. Copy the candidate files into the project root, keeping the existing licence, Lake files and scripts.

```sh
lake env lean Solution.lean > solution-check.log 2>&1
grep -c 'depends on axioms:' solution-check.log
grep 'sorryAx' solution-check.log
lake env lean Challenge.lean > challenge-check.log 2>&1
```

Local v0.32 verification on 11 December 2026: both modules exited successfully, 184 Solution audit reports listed only the three standard Lean axioms, no `sorryAx` in Solution, and deliberate sorry warnings are expected in Challenge. Challenge SHA256: `0cb635ea7a32e3710c3f5a4902a5b6ac3ec6fb3b610f89d279806603eeba3cb0`. Solution SHA256: `e04f95e0fda532b3a654c3ec5054e659ffa4795d6ba4caacd95309d8178add14`. On Linux with the required bundled kernels and bubblewrap, run `bash scripts/verify-comparator.sh`. macOS cannot ordinarily run this Linux sandbox directly; use the template's Linux CI or a Linux environment. Do not interpret local Lean checking as Comparator acceptance.

## Provenance and review

Proof development was AI-assisted in ChatGPT, including GPT 5.5, with repeated local Lean compilation by the human maintainer.

Historical verification baseline (v0.31, submitted commit `43020cd5eae98a870f1904dd9513fb7bdfdd6954`): both Challenge and Solution compiled locally; the Solution produced 183 axiom reports, with no `sorryAx` dependencies. GitHub CI Comparator and Palomar mechanical verification passed. The Palomar automated editorial review dated 2026-12-11T08:05:17Z requested changes; registration was not offered. The v0.32 revision addresses those findings. On 11 December 2026, both Challenge and Solution compiled locally (exit codes 0); all 184 Solution axiom reports listed only propext, Classical.choice and Quot.sound, with no sorryAx. Independent Comparator verification and renewed Palomar editorial review remain pending. No acceptance of the revised snapshot is claimed. The earlier fixed-size helper theorems remain in Solution as weaker auxiliary results; the advertised Theorem 1(ii) statement is now uniform in calibration size, with the threshold formula included in its conclusion.

## Licence

The Lean formalization and release documentation are licensed under the Apache License, Version 2.0 (Apache-2.0), as stated in the root `LICENSE` file and `formalization.yaml`. The underlying paper is a separately licensed source; its licence is not changed by this release.

## Submission

Submit this formalization to the Palomar Registry at
[https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
