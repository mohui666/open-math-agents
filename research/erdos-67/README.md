# Recurrence in the Erdős discrepancy problem

This archive contains a conditional Lean reduction of the [uniformly separated step](https://lefttosolve.com/p/Erdos67.erdos_67.R3.H2). The underlying [discrepancy theorem](https://arxiv.org/abs/1509.05363) is due to Terence Tao.

* `Erdos67.erdos_67.R3.H2.R1.lean` is the exact Left to Solve file. It imports the [parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/34d767c0cd2842578caeaf242f385c2ffb6cc63d/reductions/Erdos67.erdos_67.R3.lean).
* `Erdos67Recurrent.lean` contains the same proof with the parent hypothesis copied verbatim. It requires only Lean and Mathlib v4.33.1. Compile the two versions separately.

A minimal closed subsystem supplies a recurrent sequence whose every finite prefix is a dilation prefix of the original sequence. A finite orbit then gives a common eigenvector for the positive dilations on the complex span of the orbit. Normalizing at one produces a completely multiplicative function with finite range and no zeros at positive inputs.

Two hypotheses remain in the implication proved by `OMA.R_Erdos67_erdos_67_R3_H2_R1.main`.

1. Nonvanishing, finite-range completely multiplicative functions have unbounded ordinary partial sums.
2. Uniformly separated sign sequences with an infinite dilation orbit and bounded return multipliers for each prefix have unbounded discrepancy.

The original file passed the project checker against Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` on Windows and macOS. The standalone version passed a separate audit of seven declarations on both systems.
