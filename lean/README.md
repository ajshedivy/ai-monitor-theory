# Lean proofs

`MonitorReuse.lean` proves every numbered result in the [first paper](../papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf). `BlindSpots.lean` builds on it and does the same for the [second paper](../papers/shared-blind-spots/when-monitors-share-blind-spots.pdf). Both use plain Lean 4, with no outside library, no added axioms and no `sorry`.

```sh
# tested with Lean 4.33.0
lean -o MonitorReuse.olean MonitorReuse.lean
LEAN_PATH=. lean -o BlindSpots.olean BlindSpots.lean
LEAN_PATH=. leanchecker BlindSpots   # optional second check
```

## First paper: `MonitorReuse.lean`

| In the paper | In Lean |
| --- | --- |
| Lemma 1, general bound | `general_bound` |
| Theorem 1, reuse bound | `reuse_bound` |
| Bit counting | `bit_counting` |
| Theorem 2(a) | `lower_bound_a`, `upper_vs_lower`, `factor_e`, `exact_for_one` |
| Theorem 2(b) | `lower_bound_b`, `bits_dim_le`, `bits_dim_ge` |
| Theorem 3, confirmed flags | `confirmed_bound` |
| Proposition 1, tightness | `tightness` |
| Corollary 1, committees | `committee_bound`, `monitors_needed` |
| Proposition 2, imperfect checker | `imperfect_checker` |
| Background, Sections 2 and 4 | `union_bound`, `leaves_le`, `oneMiss_transcripts`, `oneMiss_dim_le`, `oneMiss_dim_ge`, `Phi_le_exp`, `contested_le_tested`, `uncontested_silent` |
| Worked example, Section 1.2 | `example_p`, `example_attack`, `example_committee` |
| Quoted numbers and Table 1 | `quoted_budgets`, `table_1`, `experiment_bound` |
| Limits, Section 10 | `blind_spots_untestable` |

The set of monitors is finite. Logarithms and exponentials enter through their basic laws, which are assumed as hypotheses and not proved for the real functions. Section 8 of the paper gives the details.

## Second paper: `BlindSpots.lean`

| In the paper | In Lean |
| --- | --- |
| Theorem 1, any joint law | `joint_bound` |
| Theorem 2, pair overlap | `pair_moment`, `pair_monotone`, `pair_attained`, `pair_floor` |
| Proposition 1, several lineages | `lineage_moment`, `lineages_bound` |
| Theorem 3, near misses | `certified_forces`, `near_miss_fixed`, `near_miss_bound` |
| Proposition 2, attained for t = 1 | `near_miss_attained` |
| Proposition 3, false alarms | `count_tail`, `false_alarm` |
| Table 1, last column | `table_near_miss` |
| Theorem 4, audits | `audit_bound` |
| Theorem 5(a) | `worlds_agree` |
| Theorem 5(b) | `bernoulli`, `audits_needed` |

Checked by hand only: the remark on t ≥ 2, the combined bound with a minimum, the step to a released checkpoint, and the numerical examples in the text.
