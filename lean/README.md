# Lean proofs

`MonitorReuse.lean` proves every numbered result in the [paper](../papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf). It uses plain Lean 4, with no outside library, no added axioms and no `sorry`.

```sh
lean MonitorReuse.lean   # tested with Lean 4.33.0
```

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
