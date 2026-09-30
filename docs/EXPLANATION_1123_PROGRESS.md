# Explanation 1123: actual cluster free-piece connectivity

Consumer: Section 14.3 Point 5's native connected DOWN/no-Four and good
counting, toward (14.30), (14.28), P6.1 and Theorem 1.

Original C-ports on one segment stay together after root regularization:
the existing C endpoint uniqueness handles the root segment, and the
proved unchanged-segment map handles every other segment. Original
C-skeleton adjacencies therefore lift to intact current-state ov-adjacencies.
Lift each original C-cluster path while keeping every path vertex in the
literal cluster piece.

If a non-root cluster has C-atoms, its joining O-atom's current branch
contains one and provides an actual current-state adjacency to it. If it
has none, the piece is just the joining O-atom. The root piece is C-only.
These cases prove restricted connectivity of each selected piece in its
actual remaining state. Apply the existing actual fixed-then-free output
connectivity theorem; no native connectivity premise is introduced.

Strict Lean 4.32.1 trust zero, warnings as errors, autoImplicit false and
default budgets: four targets PASS on first attempts in 27.538 / 22.561 /
26.224 / 25.477 seconds. The modified root-degree source has 1123-prefixed
evidence preserving 1122. Isolated five-declaration audit PASS in 20.140 seconds; only propext,
Classical.choice and Quot.sound.

Native rho identification and complete Choice 2 good amplification,
positive physical IN, (14.28), P6.1 and chapter closure remain open.
