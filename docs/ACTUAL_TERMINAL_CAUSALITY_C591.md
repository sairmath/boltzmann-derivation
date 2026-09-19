# C591: Actual terminal coordinates, ordered evaluation and causal boundaries

Baseline: verified/pushed C590 `82bd179016264d6991abc6cf3b72f60c67622a45`.
Source: Definition8.16, Remark8.17 and the Proposition8.18 induction on
printed p74, read in the complete pp68--75 context of locked paper SHA256
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
PDF inspection preserves the printed free-outer/fixed-inner operator order.

## Exact results

[Actual terminal coordinates](../Boltzmann/Molecule/Definition818ActualTerminalCoordinateChart.lean)
construct a measurable equivalence from the original associated variables
to the literal dependent family of ALL terminal complete-component variables.
The leaf chart is C590's actual component chart; a cut uses the existing
actual free/fixed chart followed by both child charts. Reindexing uses the
existing global terminalEquivFin and orderedTerminalData. Literal inverse,
phase/time and rank readbacks are proved, without measure assumptions.

[Direct ordered evaluation](../Boltzmann/Molecule/Definition818ActualOrderedCutEvaluator.lean)
is defined by successive integrals, not as the integral of the already
constructed tree kernel. At leaves it uses all independently normalized
component laws in the existing order. At cuts it evaluates the free subtree
outside the fixed subtree, whose boundary comes from THAT SAME free output.
Tree induction identifies this evaluator with the component-refined kernel.
The fixed-child induction hypothesis and s-finite kernel integration prove
the continuation measurability needed for the free-child induction step;
no assumed evaluator-measurability or cut-law premise is introduced.
Joint fixed-input measurability follows. The original-source corollary
retains all-C, positive epsilon and measurable pointwise-finite profiles.

[Actual boundary causality](../Boltzmann/Molecule/Definition818ActualTerminalBoundaryCausality.lean)
constructs the fixed tuple at every terminal through those literal readers.
Agreement of two terminal configurations at every STRICTLY earlier rank
implies equality of the current terminal fixed tuple. At a fixed child,
all coordinates needed to reconstruct its free sibling are earlier by the
proved free-before-fixed order. At a free child, its inherited boundary
does not read sibling coordinates. This removes the actual future-coordinate
dependence question; empty and atom-free components are not discarded.

## Remaining scope

The recursive ordered evaluator is not yet a single flat Fin-prefix loop.
That stronger presentation still needs measurable prefix descent and
dependency-preserving block concatenation. No global independent product
measure or commutation of dependent child operators is asserted.
Coordinate causality does not yet exhibit each copied fixed edge's literal
earlier terminal edge/bond from Remark8.17. The inherited singleton-lowest-C
printed-bottom anchor correspondence remains separate. No native mixed-fixed
singular composition, general C/O source law, physical Q convergence,
unrestricted Delta or full Proposition8.18 is claimed.
Sections3--5 and new BFK/Sections12--15 retain their external proof owners;
Section6 P6.1--P6.3 still depend on later chapters.

## Verification

Three modules, 570 lines, 20 public declarations, zero private declarations.
Exact scratch strict checks exited zero in24.704s,20.076s,18.810s. Production
promotion changes only scratch imports and scratch-status/comment references.
[Source freeze](ACTUAL_TERMINAL_CAUSALITY_C591_SHA256.txt) and
[transport and receipts](ACTUAL_TERMINAL_CAUSALITY_C591_TRANSPORT.json)
record source identity. Registries contain each new public name once:
4020 imports, 30600 blueprint entries, 28448 audit entries. All previous
sources and the protected main work-split edit are unchanged. Actual-path
production build exited zero in85.493s and all five strict checks exited
zero in114.929s, using --trust=0 -DwarningAsError=true -DautoImplicit=false.
Root receipt/compiler/standard-axiom QA passed on the exact intended tree
f93b1952a961d4c6843bb1770ffd98363d85e59a. The final unchanged full verification
must pass on the stable evidence-updated index before commit/push; its
actual receipt belongs to the commit message. Scratch success is not
counted as either production or full verification.
