module

public import Boltzmann.HardSphere.ExactPenroseEquation510CoherenceDerivation

/-!
# Audit: the chart-free ambient coherence forces label preservation

Every ambient realization pins its particle set to the literal image of
the molecule's line labels, so the label-intertwining clause of the
chart-free ambient coherence boundary forces the physical labels to be
preserved, line by line, along every order-preserving non-root
relabeling.  Genuine non-root relabelings change labels, so no uniform
family can satisfy the boundary once the layer admits a pair of distinct
labeled molecules related by an order-preserving non-root relabeling:
the boundary is stronger than the paper's representation independence,
which compares the two boundaries only up to the induced permutation of
the ambient particles.

This file records the forcing as a theorem; the correction — restating
ambient coherence with an explicit ambient particle permutation
conjugating the shared configuration — is staged work.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

namespace Definition57ExactEquation510AmbientCoherenceBoundary

/-- The label-intertwining clause forces literal label preservation along
every order-preserving non-root relabeling: any inhabitant of the
chart-free ambient coherence boundary collapses the relabeling freedom.
This records that the stated boundary is strictly stronger than the
paper's representation independence. -/
theorem labels_preserved
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    (coherence : Definition57ExactEquation510AmbientCoherenceBoundary
      truncated family)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (line : source.molecule.data.incidence.Line) :
    target.molecule.labels
        (relabeling.dataIso.incidenceIso.lineEquiv line) =
      source.molecule.labels line := by
  have hval := congrArg Subtype.val
    (coherence.lineLabel_intertwine relabeling line)
  rw [(family target).ambient.label_eq, (family source).ambient.label_eq]
    at hval
  exact hval

end Definition57ExactEquation510AmbientCoherenceBoundary

end

end Boltzmann.HardSphere
