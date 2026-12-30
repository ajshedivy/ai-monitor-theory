# Searching for counterexamples

These programs compute the best possible attack exactly in small random cases and compare it with the bounds. They need only Python 3.10 or later. The first argument is a random seed.

| Program | What it tests | Run |
| --- | --- | --- |
| `check3.py` | Lemma 1, which includes the confirmed-flag bound (uses `check2lib.py`) | `python check3.py 1` |
| `check2.py` | Theorem 1, in cases where it beats counting bits | `python check2.py 1` |
| `check.py` | Theorem 1 in general, and with seed 0 the tight examples | `python check.py 0 2000` |

`check2.py` and `check3.py` search for a fixed time, about 45 seconds, so the number of cases depends on the computer. The paper reports 86,155 cases of Lemma 1 with no violations.
