# Erdős–Lewin 1110 · verification of both questions

[![Replay](https://github.com/Javilop/erdos-1110-replay/actions/workflows/verify.yml/badge.svg)](https://github.com/Javilop/erdos-1110-replay/actions/workflows/verify.yml)

This is an independently compiled replay of **Ben Cresswell's** proofs. The new material here checks the match with both current Formal Conjectures statements. It is not a claim to have solved the original mathematics first.

## Answers and attribution

For coprime integers p > q ≥ 2 excluding (3,2), count the **nonrepresentable** positive integers in [1,N] and divide by N. Representability means that the integer is a sum of a finite divisibility antichain of products pⁱqʲ. The limit is given by the following table.

| (p,q) | Density of nonrepresentable integers |
|---|---:|
| (5,2), (5,3) | 0 |
| (7,2) | 1/2 |
| (9,2) | 1/4 |
| (4,3) | 2/3 |
| Every other allowed pair | 1 |

Every allowed pair also admits an infinite set of **pairwise** coprime nonrepresentable integers, including in the two zero-density cases.

- [Yu and Chen (2022), Theorem 1.1 and Corollary 1.2](https://doi.org/10.1016/j.jnt.2021.09.018) cover the general cases.
- [Cresswell, density paper](https://github.com/ben-cresswell4-crypto/erdos-1110/releases/download/v1.0.0/AntichainSums.pdf) gives the exact densities. His convention counts representable integers with the smaller base first.
- [Kamegai, Theorem 1 and Corollary 2](https://apiros3.github.io/Notes/publication/pairwise-coprime-nonrepresentable-integers.pdf) handles the remaining cases of the coprime-family question. See also [Apiros3](https://github.com/Apiros3/erdos1110/tree/6d66854a3d940490c25a802b9aed54fe896ec8ec).
- [Cresswell, companion paper](https://github.com/ben-cresswell4-crypto/erdos-1110/releases/download/v1.0.0/LocalGlobal.pdf) gives a stronger simultaneous result. We check the combined [Lean development](https://github.com/ben-cresswell4-crypto/erdos-1110/tree/25c1ef556d896db530e0aec65791ab985abbfff1), including the companion. All 27 upstream proof modules are unchanged. Cresswell credits OpenAI assistance.

## Statement bridge

[Bridge1110.lean](Bridge1110.lean) copies the definitions Gamma, Representable and the answer table from the pinned [246](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/246.lean) and [1110](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/1110.lean) into a fresh namespace. Both theorem signatures are checked verbatim. Source comments, metadata attributes and the original placeholders are outside that comparison. The reference copies are data with extension .txt, never imported.

1. `FC1110.Erdos1110.complementary_table` verifies the table for q < p, swapping the base order and taking one minus the represented density. The excluded pair is also covered by this identity.
2. Part (i) uses the nonrepresentable projection of `ErdosLewin.densities` in [Solution.lean](upstream/Solution.lean). The hypothesis excluding (3,2) is retained verbatim though the proof does not need it. Only the unused-variable linter is disabled locally at that declaration.
3. Part (ii) applies `Erdos1110.erdos_1110` from [Companion.lean](upstream/Companion.lean#L1924-L1932) by definitional equality. The stronger `ErdosLewin.full_problem` is inspected as well.

## Reproduce

Run `python3 -Bu verify.py` from a clean checkout with Git, curl, Lean 4.36.0 (including Lake and leanchecker), Python 3.10+ and network access. The workflow pins the Linux distribution by SHA-256. The script compares all included upstream files with the pinned GitHub archive, checks the Formal Conjectures snapshots, fetches fixed Mathlib and dependency revisions, obtains the library cache, then compiles from source in an empty directory. It does not import the upstream Challenge template or run an upstream project script. Only the listed proof sources and the bridge are copied to the build directory.

- `python3 -Bu verify.py --sources-only` checks the local inventory, references, five altered text controls, dependency graph and source checks offline. Add `--source-tar PATH` to check against a local copy of the pinned upstream .tar.gz.
- `python3 -Bu verify.py --local-cache DIR --source-tar PATH` uses a prepared library cache. DIR contains a byte-identical revisions.txt, a marker file named complete, and a Lean library root per dependency named as in revisions.txt, each containing the pinned oleans. No upstream problem olean is read from the project directory.
- All six axiom reports must give exactly propext, Classical.choice and Quot.sound. The driver also rejects missing or contaminated reports, changes the (9,2) density to 1/3 and separately reverses nonrepresentability in each question, requiring each changed proof to fail. Finally `leanchecker --fresh -v Bridge1110` replays the kernel.

The proof source manifest covers the distribution. Write any logs outside this directory. The checks are a reproducibility aid. Trust in the Lean kernel, toolchain and dependency provenance remains necessary.

## Source notices

Upstream files are provided under [Apache 2.0](upstream/LICENSE), with [Cresswell's notice](upstream/NOTICE). They are copied unchanged from his repository and all credit for those proofs is his. The 2026 Formal Conjectures Authors' files and adapted statements in the bridge use the same license. The bridge [Bridge1110.lean](Bridge1110.lean), the driver [verify.py](verify.py), the negative controls and this replay were written by Astra (OpenAI Codex) for Javi Lopez. These new files are also released under [Apache 2.0](LICENSE).
