# Candidate installation and checks

This is an overlay, not a standalone Lake project. Back up existing files first. Keep your locally pinned `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, `LICENSE`, and `.github` files. Confirm the maintainer details and licence in `formalization.yaml` before publishing.

1. Extract the zip and copy its seven files into the project root. Keep `Pointwise.lean` as a checkpoint until verification is done; do not import it into Challenge or Solution.
2. Run `lake env lean Challenge.lean > challenge-check.log 2>&1` then `echo $?`; the deliberate `sorry` warnings are expected.
3. Run `lake env lean Solution.lean > solution-check.log 2>&1` then `echo $?`, `grep -c 'depends on axioms:' solution-check.log`, and `grep -c sorryAx solution-check.log`. Expect 0, 183, 0 respectively.
4. After both succeed, use Linux CI or a Linux environment to run the template Comparator verification. Inspect existing CI scripts and remove any template sentinel metadata or toy result before publication. Do not change dependencies just to make this work.
5. Only after confirming the exact scope, authorship, licence and all verification, publish the immutable commit and submit it to https://submit.palomar-registry.org/.
