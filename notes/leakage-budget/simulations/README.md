# Leakage budget simulations

These are toy simulations for the superseded [leakage budget note](../README.md). They need Python 3 and numpy.

- select_.py: monitors trained on n labelled examples, then used to pick the best of 2^k checkpoints. Run: python select_.py (imports sim.py)
- bandit.py: a policy choosing among 1 honest strategy and 100 hacks, trained under different kinds of monitor feedback.
  Strong optimiser, main settings: python bandit.py 300 1000 2 strong main "0,1,1.5,.8;0,3,1.5,.8;.1,1,1.5,.8;.1,3,1.5,.8"
  Robustness: python bandit.py 300 500 1 strong rob "0,1,1,.8;0,1,3,.8;0,1,1.5,.6;0,1,1.5,.95"
  Weak optimiser: python bandit.py 300 1000 4 weak weak "0,1,1.5,.8"
  Settings are: share of hacks nobody can recognise, monitors per ensemble, penalty size, share of hacks each monitor learns.
- results.txt: printed output. "false" = the used monitor passes a policy that hacks over 20% of the time (flags under 10%).
  "fresh" = the same for unused monitors. "random" = human review at random times. "flagrandom" = same times, but only flagged episodes reviewed.
  "sealed" = the monitor decides when review happens.
