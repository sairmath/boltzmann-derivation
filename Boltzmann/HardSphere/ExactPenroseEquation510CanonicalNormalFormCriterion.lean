module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalOrientedPairDocking

/-!
# Canonical docking from the all-O normal-form criterion

The global all-O-deletion normal-form criterion supplies a normal-form witness
for every order-preserving non-root relabeling and the two selected deletions.
Choosing those witnesses pointwise gives the canonical docking-witness family.

Substitution into canonical oriented joined-pair docking then supplies the full
permuted ambient coherence boundary.  The normal-form criterion remains an
explicit premise; this module does not assert or prove it.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {N ell : ℕ}

/-- The all-O normal-form criterion supplies the canonical docking witness for
every order-preserving non-root relabeling. -/
noncomputable def
    definition57ExactCanonicalDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
    (criterion : AllODeletionIsoNormalFormCriterion)
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data) :
    ∀ {source target : Definition57OneLayerMolecule ell}
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule),
      Definition57ExactCanonicalDockingWitness globalDeletion relabeling :=
  fun {source} {target} relabeling ↦
    { normalForm := Classical.choice
        (criterion relabeling.dataIso
          (globalDeletion source).deletion
          (globalDeletion target).deletion) }

variable {d : ℕ} {epsilonT : ℝ} {tauT : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilonT}

set_option maxHeartbeats 1000000 in
/-- Canonical permuted ambient coherence with the explicit witness family
replaced by the single all-O-deletion normal-form criterion. -/
theorem
    definition57ExactCanonicalPermutedAmbientCoherenceBoundary_ofAllODeletionIsoNormalFormCriterion
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilonT tauT Lambda Gamma rule}
    (globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ (M : Definition57OneLayerMolecule ell)
      (line : M.molecule.data.incidence.Line),
      M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : ∀ M : Definition57OneLayerMolecule ell,
      Function.Injective M.molecule.labels)
    (criterion : AllODeletionIsoNormalFormCriterion)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (hequivariant : Definition51RuleRelabelEquivariance rule) :
    Definition57ExactEquation510PermutedAmbientCoherenceBoundary
      truncated
      (definition57ExactCanonicalUniformCarrierBoundaryFamily_of_labels
        globalDeletion labelBounds labelInjective) :=
  definition57ExactCanonicalPermutedAmbientCoherenceBoundary
    globalDeletion labelBounds labelInjective hcovariant hequivariant
    (definition57ExactCanonicalDockingWitnessFamily_ofAllODeletionIsoNormalFormCriterion
      criterion globalDeletion)

end

end Boltzmann.HardSphere
