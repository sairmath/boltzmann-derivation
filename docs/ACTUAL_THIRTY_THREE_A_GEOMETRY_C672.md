# C672: Actual whole33A geometry from the original cut

## Locked paper and scope

arXiv:2408.07818v3, actual Definition8.11 and Figure15, printed71,
and complete Proposition9.3(1), printed78--79. Original cutting,
regularity, path, parent-acyclicity and fixed-end conventions are retained.
PDF SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
The actual whole-piece predicates are used, not an abstract two-atom
record with assumed unique bond or absent spectators. Isolated empty
edges remain in the original edge carrier until explicitly counted.

## Four exact structural reductions

1. `OriginalThirtyThreeAUniqueBond.existsUnique_original_bond` takes
   original path, parent-acyclicity, regularity and actual whole
   `PieceIsThirtyThreeA univ univ`. Actual degree3-to2 of its auxiliary
   cut gives exactly one newly fixed port. Every original bond joins
   the actual two atoms; parent acyclicity excludes self-bonds and
   inconsistent opposite orientations. At C-atoms and bottom O ports,
   the surviving bond port itself is newly fixed. At a top O port,
   its actual serial bottom partner is newly fixed, and the original
   path condition makes this assignment injective. Thus there is a
   unique original bond. No native arity, seven-edge, noEmpty, NoTwo,
   fixed_shape or source premise is required; empty edges are unrestricted.
2. `OriginalFixedPortPresentation.exists_anchored_original_fixed_ports`
   takes actual whole33, the original path condition and two top/two
   bottom ports per atom. The existing original fixed-carrier theorem
   yields distinct exhaustive atoms, their actual fixed ports and sides,
   different fixed edge labels and the exact complete fixedEndEdges
   carrier. Genuine atom presentations can be chosen to anchor the
   first fixed port at slot0 and the second at slot1 on those ORIGINAL
   sides, using simultaneous serial swaps and a family update. This
   existential atom order is not yet asserted to be the parent order.
   No unique-bond, noEmpty, seven-edge, regularity or atom-kind premise
   is added. No source-law identity is asserted here.
3. `OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_add_emptyEndEdges_card`
   combines actual whole33A, original path/parent-acyclicity/regularity
   and native two-top/two-bottom arities. Actual shape yields exactly
   two atoms; step1 yields a singleton original bond set. The existing
   original edge/line and bond/line cardinal identities then prove
   `M.edgeCount = 7 + M.emptyEndEdges.card`, retaining EVERY empty edge.
   `edgeCount_eq_seven_iff_no_empty` gives the exact equivalence with
   absence of empty-form original edges under these same hypotheses.
   Neither result assumes uniqueBond, a separate two-atom carrier or
   noEmpty. They justify the no-empty reduction when the paper's
   explicit seven-edge condition is supplied; not from seven alone.
4. `OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports`
   combines steps1--2 with actual whole33A and original geometry.
   It returns distinct exhaustive F,G ordered by an actual
   `ParentVia bond F G` (F.bottom/G.top), the original unique-bond IFF,
   actual fixed ports and sides, a genuine presentation family with
   F fixed slot0/G fixed slot1, different original fixed labels and
   the complete original fixed carrier IFF. Native two-port arities
   also provide literal Fin2 bond slots. If step2's atom order is
   reversed, BOTH serial branches are swapped and atom argument roles
   exchanged to reanchor fixed slots. Original labels, flags, sides,
   kinds and molecules are unchanged. No noEmpty/seven-edge assumption
   or source-measure identity is used.

## Promotion and verification

Four modules664lines5public10private. All four CURRENT scratch hashes
passed strict trust0/warningAsError/autoImplicitfalse checks with empty
logs: C1151 15.587s, C1152 16.309s, C1153 14.282s, C1154 13.891s.
Root and independent complete source/API reviews passed. The
[transport](ACTUAL_THIRTY_THREE_A_GEOMETRY_C672_TRANSPORT.json) records
exact source hashes, commands and actual completed receipts; the
[freeze](ACTUAL_THIRTY_THREE_A_GEOMETRY_C672_SHA256.txt) pins production.
C1153's initial failed attempt contained a redundant non-definitional
change command; removing that line let the existing cardinal arithmetic
close directly. Its statement and premises were not weakened. Failed
receipts remain ignored and are not counted as successful gates.
Promotion changes only scratch import names and obsolete UNCOMPILED
status. Five explicit public declarations occur once in each registry;
ten private helpers are excluded.
Production67011 completed actual0: build54.23s and all6 actual-path
strict checks124.6s (four sources, umbrella, audit).
Source and umbrella logs are empty. All5 new public declarations
use only standard axioms; root and independent receipt QA PASS.
Strict index tree: `4e021785beb6749b06db4ed7e3c5b9a3572948f2`.
Completion SHA256: `05eb99e41478512b0be768ec33a72ee691cbc8c99c3436a6cf4f4f1000662994`.
Results SHA256: `e05a9ab9b582071de79d165b01e221dcfbdd84e275796d7d66006557e7993700`.
Strict-results SHA256: `eac26328619f4714f7de08af9360ab19d3a80e21ed65da98ff478fa6377a1d08`.
Environment SHA256: `1145a091b32c84637dcb9b324606bba611c9a060eb4339a0a26b60fb6ce382cd`.
Compiler SHA256: `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`.
Only these five evidence/resumption documents change before the final gate;
proofs, registries, imports, freeze and transport remain unchanged.
Unchanged stable full verification and final QA remain required before
checkpoint. No C672 completed full gate, commit or push is claimed yet.

## Remaining dependencies

The next direct paper step is finite orientation/kind dispatch into the
already proved native analytic estimates, including exact presentation
choice transport and a common threshold. This structural milestone does
not itself prove an analytic bound, physical test/Delta correspondence,
an ambient essential-input trace, fullP9.3/P9.7 or the real Section6
estimates. Native-volume AE RN conclusions are not every-physical-fiber
identities; support alone does not determine a singular measure.
External Sections3--5/12--15, new Alexander/BFK providers and Fable
counting retain their ownership. No independent-first-eight closure.
