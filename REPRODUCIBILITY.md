# Reproducing the mathematics and verification

The repository contains admitted results for Papers 0 and 1 and a
[candidate manuscript on Erdős Problem #137](#erdős-problem-137). Consult
[RESULTS.md](RESULTS.md) and the registry records before interpreting a check:
a successful compilation is not an independent kernel replay, and an existing
Paper 0 receipt does not cover Paper 1's claims.

Paper 1's appendix maps its theorem numbers to A1–A4 and A11–A13 and
distinguishes written cubic deductions from the exact replayed statements.
The [bidirectional review](verification/consecutive-counting/bidirectional-review.json)
records the English-to-Lean and Lean-to-English correspondence, including
supporting statements whose written scope exceeds a particular formal interface.
The commands below check the shared library, whose receipt also covers other
results. A Paper 1 manuscript source package reproduces the typeset paper,
not the Lean replay. A whole-repository archive has a broader scope than a
Paper 1-only deposit. See
[publication scope](PAPERS.md#citation-and-publication).

## Library and statement audit

Use a Git checkout at the exact release tag or commit. The admission check
compares the source bytes with the original replay commits and therefore
requires Git history. GitHub source ZIP/TAR downloads omit that history;
restore it from the corresponding repository before running the registry
check. The source archive alone still supplies the mathematical files and
replay tools.

The pins are Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`, recorded in
`lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get
scripts/build.sh --no-record
scripts/audit.sh
python3 scripts/test_fingerprint.py
python3 scripts/registry.py check
python3 scripts/registry.py generate --check
```

Run the module build serially at the script's reduced process priority. It
rejects errors, warnings and proof holes. `--no-record` preserves the tracked
build receipt. The audit regenerates `audit/axioms.json`; check
`git status --short` before replay and resolve any differing audit in the
committed tree. `--no-record` alone does not ensure that the whole command
sequence leaves a clean tree. The axiom audit checks complete type fingerprints and permits
only `propext`, `Classical.choice` and `Quot.sound`; named literature results
remain theorem hypotheses, not added axioms. A candidate registry check
validates structure and referenced files; it does not report admission.

## Independent replay

Build or supply the pinned exporter, Nanoda kernel and Comparator as described
in [replay/TOOLS.md](replay/TOOLS.md). Comparator is required for repository
admission even though the generic driver can run without it. Use a clean,
committed source tree and put output receipts outside that tree:

```sh
R=$(mktemp -d)
scripts/replay.sh --skip-build --jobs 1 --nanoda-threads 1 \
  --max-export-mib 4096 --receipt-dir "$R" --receipt-name consecutive-counting.json
scripts/replay.sh --skip-build --jobs 1 --nanoda-threads 1 --max-export-mib 4096 \
  --receipt-dir "$R" \
  --only JocelynWorkspace.Formalization.PowerfulCounting.ConsecutiveCounting.A13 \
  --statements replay/negative-control/ConsecutiveCountingNegative.lean \
  --receipt-name consecutive-counting-negative.json
```

The first command covers the 36 selected declarations and their dependencies.
The shared receipt covers the 29 admitted targets as part of a 38-interface
check. The seven Erdős #137 candidate statements have a
[separate replay](replay/receipts/erdos137-small-widths.json).
The driver compares the declarations selected by the manifest. The second must reject the deliberately false strengthening of
A13 with a Comparator mismatch. A nonzero exit for a missing dependency,
resource limit or failed compilation is not a successful negative control.
The committed receipts use this serial, streamed statement-comparison mode
with pinned local dependencies. The release target includes candidate statements. A successful check does
not confer admission.

For the Paper 0 negative control, select
`JocelynWorkspace.Formalization.PowerfulCounting.CountingClosure.Erdos137Final.counting_thm_k3`
and use `replay/negative-control/CountingNegativeControl.lean`.
Locally linked pinned dependency caches require `--local-deps`, which is
recorded in the receipt. Reference exports, candidate exports and scratch
space all require disk headroom; `--max-export-mib` bounds an export, not the
whole working set. Keep the driver's disk guard enabled.

After both appropriate runs, copy the receipts into `replay/receipts/` and use
`python3 scripts/registry.py bind <result-id>`. Binding requires the checked
source files to agree with the receipt commits. An admitted record additionally
requires every admission item, including manuscript reviews, to be complete.

### Counting paper — v1.0.1

The counting release v1.0.1 passes a fresh rebuild and independent Nanoda replay:
all 31 project modules compile without warnings, all 22 release declarations
pass, and all 22 statement comparisons match. A negative control correctly
rejects an altered statement. The accompanying
[AI source audit](verification/powerful-counting/source-audit.json) found no
mismatch in the six external literature premises and records the source-access
qualifications.

The [replay receipt](replay/receipts/powerful-counting-clean.json) and
[negative-control receipt](replay/receipts/powerful-counting-clean-negative.json)
verify counting release commit `171d380dab8481b9a5b412e0991c7374b94f8b7f`.
The [verification setup](verification/powerful-counting/replay-context.json)
records the project rebuild using private copies of pinned dependency caches;
Mathlib and the other dependency libraries were not rebuilt from source.

## Papers

```sh
scripts/build-paper.sh powerful-counting
scripts/build-paper.sh powerful-polynomial-values
scripts/build-paper.sh powerful-products
```

Each command builds the named TeX source using cached Tectonic resources and
writes `build/papers/<id>/main.pdf`. It does not replace the supplied PDF in
`papers/<id>/`. If resources are absent, `--allow-downloads` enables resource
retrieval. A successful typeset build does not certify the mathematical text
or change the verification status. The main manuscript references are
listed in [PAPERS.md](PAPERS.md).

## Exact arithmetic supplements

Paper 0 supplies its certificates under
[papers/powerful-counting/supplementary](papers/powerful-counting/supplementary/README).
Run `certificates.py` and `endpoint_cert.py` there to reproduce the recorded
exact calculations.

## Erdős Problem 137

Start with the [evidence by width](verification/erdos137-small-widths/README.md).
The registry, the supplement and the recorded searches are separate checks.
The original seven-statement receipts identify the development commit on
which they were produced. That commit is outside this branch's history.
The [candidate record](registry/erdos137-small-widths.json) gives the
corresponding input hashes. To check the included sources from a fresh
checkout, use the files in [18] and the replay procedures below.

### Identifying the evidence in reference [18]

The digest in [the paper](papers/powerful-products/main.pdf) identifies
[the file list](verification/erdos137-small-widths/SHA256SUMS) by SHA-256.
From the repository root run the following commands. The first line should
give the digest in [18]. The second checks the files in that list.

```sh
shasum -a 256 verification/erdos137-small-widths/SHA256SUMS
shasum -a 256 -c verification/erdos137-small-widths/SHA256SUMS
```

The list covers the source inputs and verification records. It excludes
the citing manuscript, its PDF, its BibTeX entry and the list itself.
Checking these bytes establishes which files the paper cites. It cannot
establish the completeness of the underlying searches.

### Lean supplement

From the repository root, with the pinned library already built, run

```sh
bash papers/powerful-products/supplementary/replay.sh
```

This works from the archived inputs without Git history. For a quick
data check without Lean, run
`python3 -B papers/powerful-products/supplementary/check_snapshot.py`.
The full replay regenerates the data,
checks digests, compiles 17 modules and requires rejection of a missing
residue. It prints the build directory. For the optional Nanoda check,
follow the [supplement guide](papers/powerful-products/supplementary/README.md#independent-kernel-check)
to supply the exact exporter and kernel binaries. The
[recorded result](papers/powerful-products/supplementary/kernel-result.json)
covers 611 named theorems. These modules are separate from the 36 manifest
targets and have no independent Comparator receipt.

The [extension guide](papers/powerful-products/supplementary/extension/README.md)
uses that same temporary directory to rebuild the arithmetic inputs and
the conditional deduction for all widths. The [linked Nanoda replay](papers/powerful-products/supplementary/extension/linked-result.json)
checks 62 named theorems, including the application of those inputs.
The all-width deduction still has 14 explicit premises.
A [statement comparison](papers/powerful-products/supplementary/extension/README.md#checking-the-statement)
matched `all_widths` and rejected a change to the minimum width.
A [second comparison](papers/powerful-products/supplementary/lattice/README.md#statement-comparison)
matched the three 13-input statements. It rejected a changed minimum width for
each one and a shortened pair search in the reduced statement. All four
comparisons share the premise definitions.

The [small-start replay](papers/powerful-products/supplementary/starts/README.md#replay)
checks all starts from 2 to 500 million for widths 12–28 and requires
rejection of a missing witness. The new implication has 13 premises.

The [lattice replay](papers/powerful-products/supplementary/lattice/README.md#replay)
checks the shorter ranges and the 222 jobs they remove from consideration.
The [joint kernel check](papers/powerful-products/supplementary/lattice/README.md#independent-kernel-replay)
covers all four conditional deductions. The strongest still uses 13 inputs.

The [independent statement audit](papers/powerful-products/supplementary/translation/README.md)
uses that lattice build. It scores 28 paired clauses, checks 338 alterations
of the cost table in Lean and derives the rounding step from the paper's
pointwise inequality. The Nanoda replay includes the conditional deduction
from the reconstructed hypotheses. The underlying estimate and complete
lattice coverage remain separate obligations.
The [lattice entry check](papers/powerful-products/supplementary/entry/README.md#replay)
covers the construction of the ideal pair, basis reduction and the modeled
branch tests. It does not replay the production enumerations.

### Independent enumeration checks

```sh
bash verification/erdos137-checks/replay.sh
bash verification/erdos137-checks/replay.sh --compute
```

The first command checks records and rational bounds. The second also builds
and runs the separate local enumerations. See the [guide](verification/erdos137-checks/README.md)
for compiler requirements, exact ranges and exclusions. The lattice example
is one job. No remote workers are invoked.

To check the 731,130,596 direct trials at widths 9 and 10 separately, use
`bash verification/erdos137-checks/replay.sh --direct`.

### Inspect the saved results for widths 9 and 10

From the repository root, run

```sh
(
  cd verification/erdos137-final24 || exit 1
  python3 -B remaining.py modal_910.jsonl &&
  python3 -OB strict_verify_910.py modal_910.jsonl
)
```

The first check uses assertions, so run it with ordinary Python. The second
uses explicit checks that also work with optimization enabled. Expect
`all results covered, no hits` and `STRICT_VERIFY_PASSED: 2548/2548`
with `hits=0`. These checks compare the expected jobs and recorded
outputs. They neither rerun those workers nor prove that every candidate
was visited. See the [remaining obligations](papers/powerful-products/supplementary/PLAN.md).

### Other certificates and controls

Use a disposable copy of the repository for these commands. The width-three
and width-four generators write certificate files, and the control script
compiles C++ programs. Review each package's instructions for prerequisites
and the scope of the checks.

```sh
python3 verification/erdos137-k3/verify_witnesses.py verification/erdos137-k3/results/hits.txt
python3 verification/erdos137-k3/certify_k3.py
python3 verification/erdos137-k4-k5/certify_k4.py
(cd verification/erdos137-gap-closure && sh README_checks.sh && python3 -B finish6.py P6.jsonl)
python3 -B verification/erdos137-large-k/bounds.py
python3 -B verification/erdos137-large-k/controls.py
python3 -B verification/erdos137-large-k/referee/audit.py
```

See the package READMEs under `verification/erdos137-{k3,k4-k5,gap-closure,final24,large-k}/` for C++ differential checks, cube sieves, and shard manifests.
