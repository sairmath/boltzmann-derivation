# Explanation batch 114: exact Stage 5 C-atom classification

The same original upper cleanup now has both missing directions from
batch 113. Its deleted C-atoms are exactly original X0, every original X1
atom survives, and its terminal degree-three C-atoms are exactly original
X1. These are finite-set equalities on the same cuts and Run.remaining.

An actual degree-two O-cut cannot break an intact segment incident to a
different surviving atom: its serial partner would be forced to be both
fixed and nonfixed. An induction on the literal cleanup trace consequently
preserves every original intact segment that avoids lower and X0, whenever
it meets a surviving C-atom. A new fixed port at such an atom must therefore
see a source lower/X0 child. If a C-atom becomes degree two, the original
degree law gives either one new port from degree three or two from degree
four. The latter ports have distinct original particle lines by serial
branch uniqueness. These are exactly the two original X0 generation rules.

The final source theorem calls batch 113's producer once and proves the
classification for that same trace and Run. Its only additional source
input is original upper absence of degree two, already part of the Stage 4
UD conclusion. No output classification, X1-survival or count certificate
is supplied. Existing public statements are unchanged.

The new module and its four public declarations pass pinned Lean 4.32.1
trust-zero checks with warnings as errors, no auto-implicit parameters,
default budgets and linters. The axiom audit uses only propext,
Classical.choice and Quot.sound.

Stage 5 still needs its lower cutting producer, the component containing
each X1 atom to have at least two degree-three atoms, the ov-component
comparison including O-atoms, and the 3COMPUP counting connection. Full
MAINUD, Stage 3's native bridge and the original Proposition 12.18 assembly
also remain. Chapter closure is not claimed.
