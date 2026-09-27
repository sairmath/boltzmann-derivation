# Explanation batch 278: same original power constants pay the entire small-source execution

Reuse the independently reviewed original-power module from C993, exact blob 6e6fda8101d1480e3637b048754aafa62ddd5b90. Apply its scalar theorem at cTwo/2 and compare the original powers cThree=cTwo^100, cFour=cThree^100, cFive=cFour^100. The resulting explicit sufficiently-large cTwo threshold pays Stage1 loss, SELECT loss, Stage4 loss and the entire prefix-inclusive (12.26) hierarchy. No algorithm, source threshold or original power is changed.

Specialize the Stage1–6 source theorem with these derived inequalities. The original-D complete cutting no longer takes separate scalar budget/hierarchy assumptions; they follow from the displayed original power choices and sufficient cTwo size. The produced Stage2 small test remains the branch condition. Earlier source-large alternatives and original13.13/13.23 remain open.

Three targets and the isolated four-declaration audit pass pinned Lean 4.32.1 trust=0, warnings as errors, no auto-implicit parameters and default budgets. The two reused and two new public declarations are registered and use only std3. This imports the exact existing proof rather than re-proving the reviewed constant module.
