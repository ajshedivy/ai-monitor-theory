# AI monitor theory

If you train an AI against a safety monitor, how far can you trust that monitor's report afterwards? This repository has a paper on that question, machine-checked proofs, and the experiments behind it.

> **Status: unreviewed draft.** Claude, an AI system, drafted the proofs, the Lean code, the experiments and the text. No human expert has reviewed them. Lean confirms that the theorems follow from their definitions, not that the definitions describe real training. Nothing here shows that any existing AI is safe.

## The paper

**[Trusting a Monitor After Training Against It: Reuse Bounds for AI Safety Certification](papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf)** ([LaTeX source](papers/trusting-a-monitor/trusting-a-monitor-white-paper.tex))

Training can learn what a monitor misses, so a clean report from a monitor used in training is weak evidence. The main result says how to limit the damage. Suppose a reliable checker confirms every flag before training sees it. Then for any training method and any kind of monitor, the chance of wrongly passing a bad model is at most

```math
\sigma + (N+1)\,p
```

- $p$ is the chance that a freshly drawn secret monitor misses any one bad behavior or model.
- $N$ is the most bad behaviors that training tests.
- $\sigma$ is the chance that training finds a blind spot shared by all the monitors.

A committee of $m$ independent monitors replaces $p$ with $p^m$. No number of monitors reduces $\sigma$, which is the main limit of the result.

The ingredients are known, and the paper treats its Theorem 1 as an application of known counting. The confirmed-flag theorem and the committee result are the main contribution, based on a limited literature search.

## What is here

| Folder | Contents |
| --- | --- |
| [`papers`](papers/trusting-a-monitor) | The paper as a PDF and its LaTeX source |
| [`lean`](lean) | Lean 4 proofs of every numbered result, and a table matching each result to its proof |
| [`experiments/language-model`](experiments/language-model) | Training runs on two small language models: code, starting model and data |
| [`experiments/bound-search`](experiments/bound-search) | Exact searches for counterexamples in small cases |
| [`notes`](notes) | A review of why language models cheat, and two earlier write-ups that the paper replaces |

## Check the proofs

With [Lean 4](https://lean-lang.org) installed (tested with 4.33.0), no other library is needed:

```sh
cd lean
lean MonitorReuse.lean
```

It finishes in seconds. No errors means every proof was accepted. The output lists the axioms behind each main result, which are only Lean's standard ones.

## Build the paper

```sh
cd papers/trusting-a-monitor
xelatex trusting-a-monitor-white-paper.tex   # run twice for cross-references
```
