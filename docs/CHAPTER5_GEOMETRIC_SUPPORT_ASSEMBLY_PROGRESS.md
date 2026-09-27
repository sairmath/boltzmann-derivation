# Chapter 5: genuine geometric piece supports assemble an original reduction

Actual ordered geometric piece supports now produce a physical reduction
of the complete original glued molecule, with its original initial state
and particle labels. The construction retains every original C/O atom
clock. Its conull set is on the original full initial volume and precedes
all choices of the actual piece reductions.

[Section5GeometricSpliceInitialReadback](../Boltzmann/HardSphere/Section5GeometricSpliceInitialReadback.lean)
proves that every stage before a global particle's birth preserves its
original T1 coordinate. `geometricStage_birth_readback` undoes exactly
that birth shear and recovers the original initial phase, pointwise.
`actualGeometricPieceReductions_splice_bottomPhases` applies the actual
structural edge and port readers to reductions initialized at the genuine
geometric prefix states. Compatible physical endpoints carry the same
phase through empty prefixes; all-empty global lines keep their own
original phase. The result reads every actual global bottom edge.

The private structural port, empty-prefix and bottom-edge arguments are
the same physical structural arguments used for the earlier stages.
Here the actual prefix and birth reader are reconstructed using genuine
geometric trajectories. No equality with the old causal flow is used.

[Section5GeometricSupportAssembly](../Boltzmann/HardSphere/Section5GeometricSupportAssembly.lean)
combines that initial reader with the accepted actual structural splice
construction. The previously proved
[geometric-stage common conull set](CHAPTER5_GEOMETRIC_SOURCE_STAGES_PROGRESS.md)
supplies regular contacts, the strict domain, and injective clocks on all
piece inputs. Their adjacent physical endpoint matching comes from the
literal geometric prefix fold. The compression phases are therefore
compatible, and the actual structural state constructs a whole-molecule
associated reduction with the original initial configuration and labels.
`ae_geometricStages_originalReduction` retains every original C/O clock
under the actual candidate atom map.

`ae_geometricPieceSupport_originalReduction` applies this construction
directly to the EXISTING geometric support sets of all original pieces.
The reductions and their particle names are obtained from those supports;
there is no assumed whole support, matching, regularity or assembled
reduction in its hypotheses. Original pieces, deleted molecules, labels,
boundary conventions and source multiplicities are unchanged.

The conclusion is an actual original physical reduction. It does not
identify that reduction with the global SELECTED geometric trajectory.
The reverse geometric gate comparison, global support equivalence,
equations (5.94)/(5.92), complete nested integral, and each complete
weighted fiber's equality with the paper target contribution remain
separate obligations. Original unrestricted deletion-family existence
also remains open. No totalized Bochner Fubini step or within-fiber
collapse is inferred from this support construction.

Both modules use strict frontend checking with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources.
All four explicit public declarations are registered centrally.
Frozen source and receipts are in
`tmp/CHAPTER5_GEOMETRIC_SUPPORT_ASSEMBLY_BATCH`.
The integration reviewer owns full-project verification and publication.

| Module | Strict receipt | Seconds |
| --- | --- | ---: |
| Section5GeometricSpliceInitialReadback | ch5-geometric-splice-initial02 | 19.544 |
| Section5GeometricSupportAssembly | ch5-geometric-support-assembly02 | 18.072 |

All four public declarations pass the axiom audit in 18.041 seconds,
using only `propext`, `Classical.choice` and `Quot.sound`. Registrations
are unique; documentation links pass (972 files, 6934 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increase or
linter suppression was introduced. The manifest records source hashes
and matching before/after compile receipts.
