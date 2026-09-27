# Chapter 5: faithful original target coverage and a constructed right inverse

Every class in the ENTIRE original exact-F root fiber is now the genuine
glued output of an original recursive `SourceChoice`, for every choice of
representative sections. The witness starts with an actual original
representative, its genuine temporal cuts and full canonical initial
forest. Every original source condition is derived. This construction
requires no deletion family, Full/consumed-free restriction, changed end
convention or target-coverage assumption.

[Equation587OriginalSequenceSections](../Boltzmann/HardSphere/Equation587OriginalSequenceSections.lean)
constructs `throughRepresentative` on the EXISTING original quotient: at
the supplied representative's own class it selects that representative,
and elsewhere it keeps the ordinary quotient section. `sequenceSections`
extends the choices at the actual sequence pieces to ALL original classes
at every layer and root set. `sequenceSections_choose` proves exact
representative equality at each actual piece, rather than selecting an
unrelated representative with the same counts.

[Equation587OriginalSequenceEncoding](../Boltzmann/HardSphere/Equation587OriginalSequenceEncoding.lean)
constructs prefixes of the original dependent `Tree`. At each positive
layer it inserts the actual original piece class and its literal previous
root set through the existing `choiceLiteralEquiv`. Original root descent
supplies the selected-subset condition. The bottom witness is the supplied
complete forest, with its full realization on the actual first piece.
The induction proves that every root and piece reader returns the input
sequence's literal data. Full leaf realization then gives `RealizesFirst`
for the constructed `sourceChoice`. `sequence_sourceChoice` proves that
the whole realized sequence is literally the original input sequence.
This is an encoding in the existing source carrier, not a new quotient.

[Equation587OriginalTargetCoverage](../Boltzmann/HardSphere/Equation587OriginalTargetCoverage.lean)
first encodes an actual representative input and uses the proved full
original section equivalence to obtain `ofInput` for arbitrary sections.
Its genuine glued-output law and the complete native candidate isomorphisms
prove `glued_ofInput`. Terminal anchoring is compared to the original input
through actual coherent piece maps; its kernel is derived and the original
input kernel is used exactly where required by that existing constructor.

`ofMolecule` applies this encoding specifically to the existing
`layerCutLiteralForestRepresentativeInput`: the ACTUAL qualified temporal
cuts, literal root family, complete canonical forest, full first-piece
realization, inherited-label kernel and cap all come from the supplied
ORIGINAL exact-F representative. The existing full cut-reassembly
isomorphism proves `glued_ofMolecule`. Quotient induction then proves
`glued_surjective` on the entire original target root fiber. The original
terminal cap is precisely the cap already required by the `glued` map;
no new source or target qualification is imposed. `rightInverse` chooses
from these proved source witnesses, and `glued_rightInverse` proves its
right-inverse law. Neither that law nor coverage is supplied as a premise.

[Equation587OriginalCompleteTargetSum](../Boltzmann/HardSphere/Equation587OriginalCompleteTargetSum.lean)
uses this faithful coverage to identify `outputs` with the ENTIRE original
target carrier. The existing exact finite grouping now gives
`sourceSum_eq_targetFiberSum` over all original target classes. The existing
one-conull-set canonical-weight comparison gives
`ae_sourceSum_targetCanonicalFibers` over that same entire target carrier.
Each inner fiber still contains ALL original source preimages and their
individual coefficient-one contributions. Nothing selects only the right
inverse's image, cancels multiplicity, assumes fiber weight equality, or
replaces a complete fiber by one target term.

The [actual glued-output and complete fiber naturality](CHAPTER5_ORIGINAL_GLUED_NATURALITY_PROGRESS.md)
and faithful target coverage are therefore complete in their stated
scopes. What remains is the existence of the original deletion family on
the unrestricted source domain and evaluation of each COMPLETE weighted
fiber as the actual paper target contribution, including the genuine
geometric operator/integral comparison required there. Surjectivity and
section independence alone do not prove this weighted equality or (5.88).
The full target sum above deliberately retains the unresolved inner sums.

All four modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources.
The integration reviewer owns full-project verification and publication.

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalSequenceSections | ch5-original-sequence-sections02 | 23.599 | b9fd470ad0ce3aa4c81105c1064f3e1bf427066cc942308502f11f02405eb452 |
| Equation587OriginalSequenceEncoding | ch5-original-sequence-encoding04 | 17.477 | dd73bbc8ab5ff1308c9542c63b5555e93e2113e02088fe06d6f1c6bd808bd825 |
| Equation587OriginalTargetCoverage | ch5-original-target-coverage01 | 17.576 | d0307cad5eb3c59d3dcab6dffd5efcc8b568b2c9bdc1b709a823464213fd2491 |
| Equation587OriginalCompleteTargetSum | ch5-original-complete-target-sum01 | 16.021 | 9f1bc4a674c89ac0f26793c9214bbdc08b762294359613eae17226804f6f6a69 |

All 17 explicit public declarations and four modules are registered
centrally. Frozen sources and evidence are in
`tmp/CHAPTER5_ORIGINAL_TARGET_COVERAGE_BATCH`.

The `ch5-original-target-coverage-axioms01` audit passes in 16.607 seconds.
All 17 public declarations use only `propext`, `Classical.choice` and
`Quot.sound`. Every registration is unique. Documentation links pass
(969 files, 6921 local links), and `git diff --check` passes. No new axiom,
`sorry`, resource increase or linter suppression was introduced.
