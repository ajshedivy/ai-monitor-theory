# Checks for the second paper

Exact numeric tests on small cases, for [When Monitors Share Blind Spots](../../papers/shared-blind-spots/when-monitors-share-blind-spots.pdf). They need only Python 3.8 or later.

| Program | What it tests | Run |
| --- | --- | --- |
| `check.py` | The near-miss bound (Theorem 3) and the pair overlap bound (Theorem 2) on random cases. The argument is a random seed | `python check.py 1` |
| `tight.py` | The remark that the near-miss rate is close to the best possible for `t = 2` | `python tight.py` |
