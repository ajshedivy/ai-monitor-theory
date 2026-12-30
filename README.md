# AI monitor theory

If you train an AI against a safety monitor, how far can you trust that monitor's report afterwards? This repository has two papers on that question, machine-checked proofs, and the experiments behind them.

> **Status: unreviewed draft.** Claude, an AI system, drafted the proofs, the Lean code, the experiments and the text. No human expert has reviewed them. Lean confirms that the theorems follow from their definitions, not that the definitions describe real training. Nothing here shows that any existing AI is safe.

## The papers

### 1. Trusting a monitor after training against it

**[Trusting a Monitor After Training Against It: Reuse Bounds for AI Safety Certification](papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf)** ([LaTeX source](papers/trusting-a-monitor/trusting-a-monitor-white-paper.tex))

Training can learn what a monitor misses, so a clean report from a monitor used in training is weak evidence. The main result says how to limit the damage. Suppose a reliable checker confirms every flag before training sees it. Then for any training method and any kind of monitor, the chance of wrongly passing a bad model is at most

```math
\sigma + (N+1)\,p
```

- $p$ is the chance that a freshly drawn secret monitor misses any one bad behavior or model.
- $N$ is the most bad behaviors that training tests.
- $\sigma$ is the chance that training finds a blind spot shared by all the monitors.

A committee of $m$ independent monitors replaces $p$ with $p^m$. No number of monitors reduces $\sigma$, which is the main limit of the result and the subject of the second paper.

The ingredients are known, and this paper treats its Theorem 1 as an application of known counting. The confirmed-flag theorem and the committee result are the main contribution, based on a limited literature search.

### 2. When monitors share blind spots

**[When Monitors Share Blind Spots: Overlap, Near Misses, and the Limits of Testing](papers/shared-blind-spots/when-monitors-share-blind-spots.pdf)** ([LaTeX source](papers/shared-blind-spots/when-monitors-share-blind-spots.tex))

If every monitor misses the same behavior, adding more monitors does not help. This paper studies that risk.

- **Overlap:** when monitors' misses are correlated, the joint miss rate has a floor that no number of similar monitors removes. Truly independent sources do lower it.
- **Near-miss rule:** stop training if $t$ or more of the $M$ monitors miss the same confirmed bad behavior. If training is never stopped, the chance of a false certificate is at most $\nu_r + r^{M-t}$, however many behaviors training tried. Here $\nu_r$ is the chance that training reaches, without warning, something that more than a fraction $r$ of similar monitors miss.
- **Limits:** votes and confirmed flags alone cannot reveal a blind spot that all the monitors share. Random audits can measure it.

The near-miss theorem is the main contribution, again based on a limited search. Nobody has tested whether real monitors show near misses before they all fail.

## What is here

| Folder | Contents |
| --- | --- |
| [`papers`](papers) | Both papers as PDFs, with their LaTeX source |
| [`lean`](lean) | Lean 4 proofs of every numbered result in both papers, and a table matching each result to its proof |
| [`experiments/language-model`](experiments/language-model) | Training runs on two small language models: code, starting model and data |
| [`experiments/bound-search`](experiments/bound-search) | Exact searches for counterexamples to the first paper's bounds in small cases |
| [`experiments/blind-spots-checks`](experiments/blind-spots-checks) | Exact numeric checks for the second paper |
| [`notes`](notes) | A review of why language models cheat, and two earlier write-ups that the first paper replaces |

## Check the proofs

With [Lean 4](https://lean-lang.org) installed (tested with 4.33.0), no other library is needed:

```sh
cd lean
lean -o MonitorReuse.olean MonitorReuse.lean   # first paper
LEAN_PATH=. lean BlindSpots.lean               # second paper, builds on the first
```

It finishes in seconds. No errors means every proof was accepted. The output lists the axioms behind each main result, which are only Lean's standard ones.

## Build the papers

```sh
cd papers/trusting-a-monitor    # or papers/shared-blind-spots
xelatex *.tex                   # run three times for cross-references
```
