# A theorem on reusing safety monitors

December 30, 2026

> **Superseded** by the [white paper](../../papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf), which corrects and extends it. In particular, the paper treats Theorem 1 as an application of known counting, and its results are now checked in Lean. Drafted by Claude, an AI system. No human expert has reviewed it.

A safety monitor can help train an AI and still certify it afterwards, up to a limit that can be calculated. The theorem below gives that limit. For some monitors the risk grows only polynomially with use, where the standard bound grows exponentially. For others the exponential growth cannot be avoided.

This is a conditional result about one part of alignment. It does not prove that any real AI is aligned.

## What already exists

| Result | What it proves | What it leaves open |
| --- | --- | --- |
| [Off-switch game](https://arxiv.org/abs/1611.08219v2) (Hadfield-Menell et al.) | An AI that is unsure of its goal can have a reason to let humans switch it off | How to build that uncertainty into a trained model |
| [Reward hacking](https://arxiv.org/pdf/2209.13085) (Skalse et al.) | Over all stochastic policies, a proxy reward can never backfire only in trivial cases | What can be guaranteed for limited optimization |
| [Catastrophic Goodhart](https://arxiv.org/html/2407.14503v2) (Kwa et al.) | With heavy-tailed reward errors, staying close to the original model in KL divergence does not prevent failure | Guarantees that do not depend on the error’s tails |
| [Correlated proxies](https://arxiv.org/abs/2403.03185v4) (Laidlaw et al.) | Staying close to a trusted policy in chi-squared divergence can prevent reward hacking | What happens when the check itself is learned and reused |
| [Fundamental limitations](https://arxiv.org/abs/2304.11082v5) (Wolf et al.) | Any bad behavior left with nonzero probability can be prompted out | How to certify that the probability is small |
| [Doubly-efficient debate](https://proceedings.mlr.press/v235/brown-cohen24a.html) (Brown-Cohen et al.) | An honest debater can win with only polynomial effort | Judges that have been trained against |
| [Intrinsic barriers](https://arxiv.org/abs/2502.05934) (Nayebi) | Agreeing on many goals among many agents has an unavoidable cost | Guarantees for a single safety check |
| [No certificate for alignment](https://arxiv.org/html/2603.08761) (Agarwal) | No checker is sound, complete and efficient over all inputs | What a weaker, probabilistic certificate can offer |
| [Co-trained monitors](https://arxiv.org/html/2609.36049v1) (Rudoler et al.) | A monitor that keeps learning can stay accurate exactly when its class has finite Littlestone dimension | Reusing a fixed monitor as a certificate |
| [Holdout reuse](https://arxiv.org/pdf/1506.02629) (Dwork et al.) | After k bits of feedback, a check with failure rate p fails at most 2^k × p of the time | Whether the exponential is necessary |

The last two rows leave a gap that can be closed: when is the factor 2^k necessary, and what replaces it when it is not?

## Setup

- **Monitors.** There is a finite set of possible monitors. Monitor k gives each behavior x a verdict h\_k(x), which is 1 for flagged and 0 for passed. The monitor in use, K, is drawn at random and kept secret.
- **Training.** Training has its own randomness R, independent of K. It repeatedly picks a behavior, sees K’s verdict, and adapts. It finally outputs a policy π. No other assumption is made, so it may be an optimal attacker.
- **Contested verdicts.** A verdict is contested if, given R and everything seen so far, both answers were still possible. Predictable verdicts reveal nothing. D is the largest number of contested verdicts in any run.
- **False pass.** W is the set of pairs (k, π) where monitor k wrongly passes the bad policy π.
- **Shared blind spots.** S is a set of policies set aside because too many monitors pass them. For every policy outside S, a freshly drawn monitor wrongly passes it with probability at most p.
- **Dimension.** L is the Littlestone dimension of the monitors: the largest depth of a complete yes/no tree of behaviors in which every path is matched by some monitor. It is a standard measure from online learning.

Write Φ for the number of ways to choose at most L items from D:

```math
\Phi(D,L)=\sum_{i=0}^{L}\binom{D}{i}\;\le\;\left(\frac{eD}{L}\right)^{L}\qquad (D\ge L\ge 1)
```

## Theorem 1: the reuse bound

For every training method, however adaptive:

```math
\Pr[(K,\pi)\in W]\;\le\;\Pr[\pi\in S]\;+\;p\cdot\Phi(D,L)
```

If at most B contested verdicts can be flags, L may be replaced by the smaller of L and B.

**What it says.** The chance of certifying a bad model has two parts: training found a blind spot that monitors share, or it learned this monitor’s private blind spots. The second part grows like D to the power L, not like 2 to the power D.

For example, take p = 1 in a million and a tolerated risk of 1%, with no shared blind spots:

| Bound used | Contested verdicts allowed |
| --- | --- |
| Bit counting (2^D) | 13 |
| Theorem 1, L = 1 | 9,999 |
| Theorem 1, L = 2 | 140 |
| Theorem 1, L = 3 | 39 |
| Theorem 1, L = 5 | 17 |

### Proof

**Step 1: training is a tree.** Fix R = r. Training is now deterministic, so its run depends only on the verdicts. The possible runs form a tree that branches only at contested verdicts. Each leaf ℓ has one output policy π\_ℓ and a set A\_ℓ of the monitors that lead there. These sets are disjoint.

**Step 2: there are at most Φ(D, L) leaves.** Use induction on D. With no contested verdict there is one leaf. Otherwise, take the first contested behavior x and split the remaining monitors into those that pass x and those that flag it. Both groups are nonempty, so L ≥ 1.

Both groups cannot have dimension L, because placing x above their two trees would give a complete tree of depth L + 1. So one group has dimension at most L − 1, and each group has at most D − 1 contested verdicts left. By induction and Pascal’s rule:

```math
\text{leaves}\;\le\;\Phi(D-1,L)+\Phi(D-1,L-1)\;=\;\Phi(D,L)
```

For the version with B, label each leaf by its contested verdicts and pad with zeros to length D. Two leaves differ at the verdict where they split, so labels are distinct. Each has at most B ones, which gives at most Φ(D, B) leaves.

**Step 3: add up the leaves.** Let W\_π be the monitors that wrongly pass π. K is independent of R, so:

```math
\Pr[(K,\pi)\in W,\ \pi\notin S\mid R=r]=\sum_{\ell:\,\pi_\ell\notin S}\Pr[K\in A_\ell\cap W_{\pi_\ell}]\;\le\;\sum_{\ell:\,\pi_\ell\notin S}\Pr[K\in W_{\pi_\ell}]\;\le\;p\,\Phi(D,L)
```

Average over R and add the probability that π is in S. ∎

Noise added to the verdicts, if independent of K, can be counted as part of R, so the theorem still applies. It also applies if training sees only a summary of several verdicts, because it could have computed that summary itself.

## Theorem 2: the bound is close to the best possible

**(a) Finite dimension.** For every L ≥ 1, M ≥ 2 and c ≤ M − 1, there are monitors of dimension L and a training method using D = cL verdicts with:

```math
\Pr[(K,\pi)\in W]=p\,(c+1)^{L},\qquad p=M^{-L},\qquad\text{while}\qquad p\,\Phi(D,L)\le p\,(ec)^{L}
```

So Theorem 1 can be improved by at most a factor of e^L in general. For L = 1 it is exact.

**(b) Unbounded dimension.** For every D there are monitors for which D verdicts raise the false-pass probability from p = 2^(−D) to 1. That is exactly the factor 2^D, so no polynomial bound holds without a limit on the dimension.

### Proof

**(a)** Make L separate groups of M cheats. In each group the monitor misses one cheat, chosen uniformly and independently, and flags the rest. One group has dimension 1, and dimensions add across groups on separate behaviors, so the total is L.

A bad policy uses one cheat from each group and passes only if all of them are missed. A fixed policy therefore passes with probability M^(−L). Training tests c cheats per group, keeps any that is missed, and otherwise picks an untested one. It succeeds in each group with probability (c + 1)/M, independently. For L = 1, Φ(D, 1) = D + 1 = c + 1, which matches exactly.

**(b)** Let K be a uniformly random string of D bits. Behavior x\_i reveals bit i, and for each string k there is a cheat c\_k that only monitor k misses. A fixed cheat passes with probability 2^(−D). Training reads all D bits and then plays the cheat for K, which always passes. ∎

## Theorem 3: a rule that works for any monitor

Theorem 1 needs monitors with a small L, which neural networks may not have. This rule removes that need: **a person or a stronger checker confirms every flag, and training only sees confirmed flags.** A false alarm is reported to training as a pass.

Call each tested behavior good or bad. Let S now also contain bad behaviors that too many monitors miss, so a fresh monitor misses any given bad behavior or bad policy outside S with probability at most p. Let N be the largest number of bad behaviors with contested verdicts in any run. If the checker makes no mistakes, then for every training method and every type of monitor:

```math
\Pr[\text{false pass}]\;\le\;\Pr[\text{training ever touches }S]\;+\;(N+1)\,p
```

The risk grows in proportion to use, and L no longer appears. The guarantee works by making a miss during training unlikely. It promises nothing once training has found a miss.

### Proof

Fix R. Good behaviors are always reported as passes, so they reveal nothing. Follow the single run in which every contested bad behavior is flagged. It contains at most N such behaviors and ends in one policy.

A false pass needs one of two things. Either K misses one of those N behaviors, or K flags them all, the run ends in that policy, and K misses it. If the behavior or policy involved is in S, the first term covers it. Otherwise each of these N + 1 events has probability at most p. Add them up and average over R. ∎

The bound cannot be improved in general: the L = 1 example in Theorem 2(a) reaches (N + 1)p exactly.

If some good behaviors do give feedback, with at most G contested verdicts and dimension L′ on good behaviors, the same argument run over a tree gives:

```math
\Pr[\text{false pass}]\;\le\;\Pr[\text{training ever touches }S]\;+\;(N+1)\,p\,\Phi(G,L')
```

### How many monitors are needed

Use m independent monitors, and count a confirmed flag from any of them. Then p becomes p^m, so for a tolerated risk α it is enough to have:

```math
m\;\ge\;\frac{\log\left((N+1)/\alpha\right)}{\log(1/p)}
```

For a 1% risk with no shared blind spots:

| Bad behaviors tested | Each monitor misses at most | Monitors needed |
| --- | --- | --- |
| 38,400 | 10% | 7 |
| 38,400 | 50% | 22 |
| 1 million | 10% | 9 |
| 1 billion | 10% | 12 |

The number of monitors grows only with the logarithm of use. This depends on the monitors failing independently. Monitors trained on similar data may share misses, and those belong in S.

The [white paper](../../papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf) has the full treatment, with Lean proofs and an experiment. It replaces this document where the two differ.

## Consequences

### A committee of monitors

Draw m monitors independently and certify a model only if all of them pass it. Let D now count contested verdicts from all members together. The failure rate p becomes at most p^m and the dimension at most mL, so for D ≥ mL:

```math
\Pr[\text{false pass}]\;\le\;\Pr[\pi\in S]+\left[\,p\left(\frac{eD}{mL}\right)^{L}\right]^{m}
```

If each member’s share of use, D/m, keeps the bracket below 1, the risk falls exponentially as members are added. The shared blind spot term does not fall at all.

### Repeated attempts

Suppose training continues after each failed certification, with at most T attempts, and ships the first model that passes. Then:

```math
\Pr[\text{a bad model ships}]\;\le\;\Pr[\text{some attempt is in }S]+T\,p\,\Phi(D,L)
```

For attempt t, all earlier certification results were “fail”, so they add no branches to the tree. The proof of Theorem 1 applies to each attempt, and the attempts are added up.

### Average leakage

The bound can also be written with information instead of counting. Let q be the false-pass probability, let T be the record of verdicts, and suppose S is empty and q ≥ p. Then:

```math
q\log\frac{q}{p}+(1-q)\log\frac{1-q}{1-p}\;\le\;I(K;T\mid R)\;\le\;\sum_t H(\text{verdict}_t\mid \text{earlier verdicts},R)
```

The first step is the data-processing inequality for each fixed R, followed by convexity. The second is the chain rule. This form is weaker for rare failures, but it counts a nearly predictable verdict as nearly free.

## What the theorem cannot do

**Shared blind spots cannot be ruled out by testing.** Suppose an auditor sees every monitor’s verdict on a finite set of behaviors, and x is a bad behavior outside that set. A world where every monitor flags x and a world where none does look identical to the auditor. So a small p is always an assumption about how untested behavior relates to tested behavior.

- **Real monitors may have a very large L.** For neural network monitors the bound may then be no better than bit counting. Computing or limiting L for useful monitors is the main open problem.
- **p is a worst case.** It covers every policy outside S, which is hard to estimate.
- **It assumes the monitor stays secret.** If the AI learns about K any other way, such as from documents, the bound does not apply.
- **It does not explain [the earlier experiments](../leakage-budget/README.md).** L and D were not measured for those monitors.

## How it was checked

A program computed the best possible attack exactly on small random cases and compared it with Theorem 1. There were no violations in 9,840 cases where the bound was below 1 and smaller than bit counting. A further 20,000 general cases also had none, although the bound was 1 or more in most of them. The program also reproduced the exact values in Theorem 2(a) for L = 1 with M = 6, and for L = 2 with M = 4.

The proofs have not been reviewed by another person or checked in a proof assistant. The consequences and the average-leakage bound were proved by hand only.

## What is new

The ingredients are known. The leaf count is a tree version of the Sauer–Shelah lemma, and adding up over possible transcripts comes from Dwork et al. The contribution is the combination: a certification bound for a monitor reused after training, with shared blind spots separated out, a nearly matching lower bound, and the committee and retry results.

One very recent preprint is close: [The Exact Privacy Cost of Adaptive Queries to a Secret Model](https://doi.org/10.5281/zenodo.25673907), dated December 26, 2026. Its summary describes a similar split, logarithmic against linear cost depending on Littlestone dimension, for privacy instead of certification. Only the summary was read, so its full text should be compared before claiming novelty. The literature search was short.

## Next step

Theorem 3 removes the need for monitors with a small L. The main open question is now how to measure the blind spots that separately built monitors share.
