# Actual correlation input and the complete marked-step majorant

Parent: `7ddf77248979f290c25e5ec66eecb7ba7fa30774`. This batch contains one new module and one necessary extension of an existing module. It does not close Chapter 5.

## Concrete result

[Section5ActualCorrelationMarkedInput](../Boltzmann/HardSphere/Section5ActualCorrelationMarkedInput.lean) proves an inequality for the actual signed correlation of the original previous truncated iterate under the SAME complete native paper operator. Its explicit induction hypothesis is the previous-layer expansion (5.40), including the residual `Err`. Every original subset `H` of the molecule particle labels remains in the finite sum. The conclusion bounds the operator applied to the absolute correlation by all original (5.42) absolute marked inputs plus the same operator applied to the absolute residual.

The new [marked-step consumer](../Boltzmann/HardSphere/Section5MarkedPaperStepHistory.lean#L310) transfers this bound to the original nonroot integrals at almost every literal Q-root configuration. It retains the epsilon factor, complete fibers, and all marked subsets. Previous factor/cumulant/residual L1 supplies joint output L1 through existing tensor and native contraction results; neither output integrability nor an all-root section property is assumed. Actual native physical covariance compares the original O indexing with the indexing used in the existing marked step.

## Reuse and limits

The existing marked root/nonroot chart and its measure preservation are reused inside the same module. All earlier definitions and proof bodies in that module are preserved. The earlier two-step result is not changed or recompiled for packaging. The original actual correlation expansion, native finite-fiber/null-image laws, complete-weight covariance, tensor input integrability and native contraction are unchanged dependencies.

The molecule carrier here is the original regular `Definition514MarkedExactFAtRoot`. This does not claim the broad error-class carrier. The previous-layer expansion and L1 of its factors, cumulants and residual remain explicit induction inputs; this does not construct E_H or prove the next-layer expansion. The actual complete signed ambient Penrose-to-marked-component readback, the original recursive class identity, exceptional-terminal forward geometry and final AE-root error synthesis remain required. Existing finite class reindexing and coefficient-one results should be consumed, not reproved. Chapters 3 and 4 remain closed; Chapters 6 and 7 are not started by this batch.

## Validation

Both affected modules pass the default strict checker (`--trust=0`, warnings as errors, auto-implicit disabled). Only the two new public declarations receive the scoped standard-axiom audit. One necessary changed old module is compiled; unchanged old module compiles, old PASS reruns for packaging and object copies are all zero. The batch manifest pins sources, objects, dependency receipts, the audit and the delivered commit.
