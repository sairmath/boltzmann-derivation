module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalAlignedPairDocking
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalSwappedPairDocking
public import Boltzmann.HardSphere.ExactPenroseEquation510OrientedPairDocking

/-!
# Canonical oriented joined-pair docking

Transport of an unordered joined cluster-edge pair has exactly two possible
presentation orientations.  Splitting the presentation dichotomy and using
the corresponding canonical aligned or swapped constructor gives oriented
docking pointwise, and hence for every relabeling and joined-pair index.

Combining this family with canonical cluster docking discharges the complete
permuted ambient coherence boundary.  The all-O-deletion normal-form witness,
partial-dynamics relabel covariance, and rule equivariance remain explicit.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ}

set_option maxHeartbeats 1000000 in
/-- Pointwise canonical oriented docking, obtained by splitting the exact
aligned-or-swapped presentation dichotomy for one transported unordered pair.
The dichotomy is proposition-valued, so the branchwise docking datum is first
packaged as nonempty and then selected noncomputably. -/
noncomputable def definition57ExactCanonicalOrientedJoinedPairDocking
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (pair : Definition57ExactJoinedClusterEdgePair source) :
    Definition57ExactEquation510OrientedJoinedPairDocking
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective)
      relabeling pair :=
  Classical.choice (by
    rcases definition57ExactJoinedPairPresentation_aligned_or_swapped
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective)
        relabeling pair with aligned | swapped
    · exact ⟨.aligned
        (definition57ExactCanonicalAlignedJoinedPairDocking
          labelBounds labelInjective witness pair aligned.1 aligned.2)⟩
    · exact ⟨.swapped
        (definition57ExactCanonicalSwappedJoinedPairDocking
          labelBounds labelInjective witness pair swapped.1 swapped.2)⟩)

set_option maxHeartbeats 1000000 in
/-- Canonical oriented joined-pair docking for every relabeling and every
joined-pair index.  The normal-form compatibility witness remains explicit. -/
noncomputable def definition57ExactCanonicalOrientedJoinedPairDockingFamily
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (canonicalWitness : ∀
      {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling) :
    ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (pair : Definition57ExactJoinedClusterEdgePair source),
      Definition57ExactEquation510OrientedJoinedPairDocking
        (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
          globalDeletion labelBounds labelInjective)
        relabeling pair :=
  fun relabeling pair ↦
    definition57ExactCanonicalOrientedJoinedPairDocking
      labelBounds labelInjective (canonicalWitness relabeling) pair

variable {d : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

set_option maxHeartbeats 1000000 in
/-- Permuted ambient coherence of the canonical carrier family.  Beyond the
selected deletions, their label hypotheses, and the canonical normal-form
witness, the only inputs are partial-dynamics relabel covariance and rule
equivariance. -/
theorem definition57ExactCanonicalPermutedAmbientCoherenceBoundary
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (canonicalWitness : ∀
      {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling) :
    Definition57ExactEquation510PermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective) :=
  Definition57ExactEquation510PermutedAmbientCoherenceBoundary.of_orientedDocking
    hcovariant hequivariant
    (definition57ExactCanonicalClusterMoleculeDockingFamily
      globalDeletion labelBounds labelInjective canonicalWitness)
    (definition57ExactCanonicalOrientedJoinedPairDockingFamily
      globalDeletion labelBounds labelInjective canonicalWitness)

end

end Boltzmann.HardSphere
