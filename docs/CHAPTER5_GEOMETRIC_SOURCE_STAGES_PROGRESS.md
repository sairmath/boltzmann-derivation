# Chapter 5: actual geometric source stages and conull inputs

The original structural sequence now has ordered prefix stages built
from the actual Definition-3.17 geometric mixed trajectories, beginning
with its original T1 shear. The complete physical particle carrier of
each piece is embedded into the actual glued carrier; other coordinates
stay fixed. Original labels, every piece, and its supplied complete
O-deletion remain explicit.

[Section5GeometricFlowInjection](../Boltzmann/HardSphere/Section5GeometricFlowInjection.lean)
defines the actual geometric update on a physical particle embedding.
`injectedFlow_on` reads the identical selected geometric trajectory at
every included particle. `ae_injectedFlow_preserves` proves conull
pullback for the actual ambient update. It splits included and remaining
coordinates with product-volume charts. On the selected coordinates,
actual physical collision words cover the regular Alexander trajectories;
their restricted volume preservation supplies the required null-set
pullback, including products with the untouched coordinates. This proof
requires no selected-flow measurability assumption.

[Section5GeometricSourceStages](../Boltzmann/HardSphere/Section5GeometricSourceStages.lean)
constructs the actual `pieceEmbedding`, `pieceFlow` and original-T1
`stage`. `pieceFlow_on_line` retains each original physical line.
`adjacent_matching` proves the next piece's initial phase equals the
preceding piece's terminal phase on every original root interface.
This follows from the actual structural pushout identification and
literal prefix fold, and holds pointwise even on exceptional fallback
inputs. Matching is a proved result, not an additional hypothesis.

[Section5GeometricSourceStagesAE](../Boltzmann/HardSphere/Section5GeometricSourceStagesAE.lean)
proves `ae_stage_preserves` for every actual prefix. The physical particle
projection and this conull pullback give `ae_inputs`: one original-initial
conull set supplies all prescribed conull piece-input conditions.
`ae_actualReduction_genericity` applies the existing physical initial
nullity theorem to obtain regular contacts, the complete strict time
domain, and injective original atom clocks for every actual mixed
reduction at every such input. `ae_geometric_collision_iff` supplies the
actual geometric collision test, admissibility and regularity for all
piece trajectories and every query on one original-initial conull set.
The width is fixed before this set because the prefix inputs depend on
that width. No exchange with an uncountable width quantifier is claimed.

All trajectories here use the actual geometric governing property. The
older causal source-stage theorems are not used to identify these flows.
The private collision-word and coordinate-chart arguments are general
physical measure arguments, instantiated with the geometric property.
No global support equivalence, equation (5.92), nested-integral identity,
or complete-fiber evaluation is asserted by this batch. The original
unrestricted deletion-family existence also remains open. The accepted
[full original target coverage](CHAPTER5_ORIGINAL_TARGET_COVERAGE_PROGRESS.md)
and [fixed-boundary naturality](CHAPTER5_ORIGINAL_FIXED_BOUNDARY_PROGRESS.md)
are unchanged.

The three modules are checked with `--trust=0`, `warningAsError=true`,
`autoImplicit=false` and default resources. All explicit public
declarations are registered centrally. Frozen sources and receipts are
in `tmp/CHAPTER5_GEOMETRIC_SOURCE_STAGES_BATCH`. The integration reviewer
owns full-project verification and publication.

| Module | Strict receipt | Seconds |
| --- | --- | ---: |
| Section5GeometricFlowInjection | ch5-geometric-flow-injection01 | 44.914 |
| Section5GeometricSourceStages | ch5-geometric-source-stages03 | 35.740 |
| Section5GeometricSourceStagesAE | ch5-geometric-source-stages-ae02 | 21.886 |

All 12 explicit public declarations pass the axiom audit in 17.892 seconds
and use only `propext`, `Classical.choice` and `Quot.sound`. Registrations
are unique; documentation links pass (971 files, 6931 local links), and
`git diff --check` passes. No new axioms, `sorry`, resource increase or
linter suppression was introduced. Source SHA-256 values and unchanged
before/after compile receipts are recorded in the manifest.
