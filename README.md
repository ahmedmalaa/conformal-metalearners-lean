# Conformal meta-learners — Lean 4

Submission candidate v0.31. This is a source-based **adaptation of selected mathematical results**, not a formalization of every assertion of the paper.

Source: Ahmed M. Alaa, Zaid Ahmad, Mark van der Laan, [Conformal Meta-learners for Predictive Inference of Individual Treatment Effects](https://arxiv.org/abs/2308.14895v2), revised 3 December 2026; original NeurIPS 2023 version for the SOSD erratum.

## Advertised statements

The independently stated Challenge contains 30 theorem declarations and 37 definitions selected from the verified development. The following statements are compared by `comparator.json`:

- `theorem1i_symmetricITE_of_iid_observations`: FOSD implies nominal marginal ITE coverage for independent test and jointly independent calibration observations, with fixed fitted functions.
- `theorem1ii_symmetricITE_of_iid_observations`: Finite-first-moment MCX and finite strict CDF sign changes imply an existential positive level with exponential finite-sample slack. The last-crossing characterization is separately proved.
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
- `ipw_score_observed`: IPW absolute residual is a function of treatment and factual outcome.
- `dr_score_observed`: DR absolute residual is likewise observable given fitted quantities.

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

Expected: successful exit codes, 183 Solution audit reports, no `sorryAx` in Solution, and deliberate sorry warnings in Challenge. Solution SHA256: `7e13e5575d7fbdfeb6ad10948be990c084415debc3f9a6bc111fbd604edb7d13`. On Linux with the required bundled kernels and bubblewrap, run `bash scripts/verify-comparator.sh`. macOS cannot ordinarily run this Linux sandbox directly; use the template's Linux CI or a Linux environment. Do not interpret local Lean checking as Comparator acceptance.

## Provenance and review

Proof development was AI-assisted in ChatGPT with repeated local Lean compilation by the human maintainer; no independent mathematical or Comparator review has yet passed. The v0.30 source was locally verified as reported by the maintainer; this extracted Challenge and metadata are new. Confirm formalizer and maintainer names in `formalization.yaml` before publication. Retain the template Apache-2.0 licence only if the maintainer agrees to release the development under it.

## Submission

Submit this formalization to the Palomar Registry at
[https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
