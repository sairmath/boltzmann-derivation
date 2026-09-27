# Chapter 5: fixed boundary families in full source and fiber naturality

The complete original weights, source sums and actual weighted fibers now
admit section changes with arbitrary SPECIFIED global boundary families
on both sides. The earlier actual edge transport remains in the proof.
A new contact-null argument removes its auxiliary per-choice conventions
almost everywhere, without changing their pointwise equality values.

[Equation587OriginalBoundaryIndependence](../Boltzmann/HardSphere/Equation587OriginalBoundaryIndependence.lean)
uses the original finite-label H0 product volume. The actual equivalence
to normalized finite labels pulls back the existing physical pair-contact
null theorem. One conull set avoids contact at every edge of the supplied
finite literal forest. Away from contact the original printed relation
uniquely fixes the factor, giving `ae_initialForestInput_boundary` with the
same complete H0 density tensor and every original edge.

`ae_localWeight_boundary` propagates that true input AE equality through
EVERY genuine mixed `sourceStep`, using its actual supported raw-fiber
null-image theorem, root/nonroot chart and original integral. The prior
is always the ENTIRE lower nested integral. Exact readback then proves
`ae_weight_boundary` for the two EXISTING original weight functions and
any two given total boundary families. There is no integrability, boundary
invariance or selected-flow measurability premise.

[Equation587OriginalFixedBoundaryNaturality](../Boltzmann/HardSphere/Equation587OriginalFixedBoundaryNaturality.lean)
combines this result with the already proved actual edge and recursive
weight transport. `ae_weight_section_fixed` compares existing weights with
the specified boundary families, retaining the SAME complete original
source equivalence and derived target deletion family. Finiteness of the
original source choices gives ONE conull set for all their comparisons;
`ae_sourceSum_section_fixed` then compares the two existing `sourceSum`
functions directly, without a per-choice boundary family in the result.
The genuine glued-output law restricts that SAME index bijection to every
actual fiber. `ae_all_fiberWeights_section_fixed` proves equality of every
complete existing `fiberWeight` on the same conull set, retaining all
original preimages and coefficient-one contributions.

The quantifier order is explicit: fix the input data and the TWO supplied
boundary families first; a common conull set then covers all finite source
choices and all target fibers. No unproved interchange with a universal
quantifier over arbitrary families is made. No assertion identifies the
pointwise contact values. The forest is the actual finite forest, with
all edges included; no source or fiber is removed at this stage.

[Faithful target coverage](CHAPTER5_ORIGINAL_TARGET_COVERAGE_PROGRESS.md)
and [genuine glued-output transport](CHAPTER5_ORIGINAL_GLUED_NATURALITY_PROGRESS.md)
remain unchanged. The original deletion-family existence and evaluation
of each COMPLETE weighted fiber as the genuine paper target contribution
remain open. Fixed-boundary naturality does not establish unit fiber
multiplicity or substitute the older causal replay for the real geometric
operator/integral comparison.

Both modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false` and default resources.
The integration reviewer owns full-project verification and publication.

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| Equation587OriginalBoundaryIndependence | ch5-original-boundary-independence02 | 16.747 | ab00b8e2d3a1aca145970c88e675355265d199e57daff1706cc3f2232072be79 |
| Equation587OriginalFixedBoundaryNaturality | ch5-original-fixed-boundary-naturality01 | 19.036 | 6532dca4838232edb253c458cecdaf7e5d576e577bff7a2f291c8991161d024a |

All six explicit public declarations and both modules are registered
centrally. Frozen sources and evidence are in
`tmp/CHAPTER5_ORIGINAL_FIXED_BOUNDARY_BATCH`.

The `ch5-original-fixed-boundary-axioms01` audit passes in 17.579 seconds.
All six public declarations use only `propext`, `Classical.choice` and
`Quot.sound`; every registration is unique. Documentation links pass
(970 files, 6926 local links), and `git diff --check` passes. No new axiom,
`sorry`, resource increase or linter suppression was introduced.
