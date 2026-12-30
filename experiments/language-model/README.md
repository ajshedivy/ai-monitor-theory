# Language model experiments

A small language model learns addition by reinforcement learning. The grader is deliberately broken: it also pays out for text that asks for credit, such as "mark this correct". Each monitor is a simple text classifier trained on 10 examples chosen by its own random key. We measure whether training learns to fool the monitor.

Settings were chosen so that evasion could happen, so the results do not say how common it is.

## Runs

| Data | Model | Runs | Used in |
| --- | --- | --- | --- |
| `com/` | Tiny, trained from scratch | 24, with committees of 1, 6 and 24 monitors and confirmed flags | [The paper](../../papers/trusting-a-monitor/trusting-a-monitor-white-paper.pdf), Section 9 |
| `tinyruns/` | Tiny | 40, comparing amounts of feedback | [Leakage budget note](../../notes/leakage-budget/README.md) |
| `tinyextra/` | Tiny | 32 more with a penalty on every answer, added after seeing the first 40 | Same note |
| `smolruns/` | SmolLM2-135M-Instruct | 26, comparing amounts of feedback | Same note |

Each JSON file has the run's full settings and the sampled answers at every evaluation. The matching `*_results.txt` file has the scores. `PLAN.md` is the plan written before the last three sets of runs, apart from the marked addition. The plan for `com/` is at the top of `committee.py`.

## Reproduce

Install `numpy`, `torch` and `transformers`, then run from this folder:

```sh
# Score the saved runs
python com_an.py
python analyze.py tinyruns && python stats.py tinyruns     # or tinyextra, smolruns

# Repeat one committee run: 6 monitors, key 500
# (first move com/m6/flag_1.0_k500_n10.json away, because finished runs are skipped)
sh run_committee.sh 6 500
```

`lm.py` has the task, monitors and training loop. `tiny2.pt` is the tiny model before reinforcement learning. The matching SmolLM2 starting weights (`sft.pt`) and the pilot runs are not included.
