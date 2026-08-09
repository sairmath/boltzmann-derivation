import Boltzmann.HardSphere.RootedPenroseCreationDeletion
import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalCarrierBoundary

/-!
# The canonical carrier boundary at creation-trace molecules

A Proposition-5.10 creation trace supplies everything the canonical
per-molecule carrier boundary consumes: its reverse deletion is a concrete
all-O-deletion realization whose target is literally the base C-molecule,
and the physical labels of the created molecule are the base labels of the
transported lines, hence bounded by the ambient particle number and
injective.  Consequently every creation-trace molecule has an
unconditional canonical equation-(5.10) carrier boundary, and every exact
cluster of such a molecule is reconstructible outright.

The reconstructed cluster carrier at the trace deletion is definitionally
the canonical component restriction of the base itself, which is the
data-level docking point between the Lemma-5.5 canonical component family
over the base and the equation-(5.10) reconstruction family of the
created molecule.

Everything here is proved; no boundary is consumed.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  (M : Definition57OneLayerMolecule ell)
  (trace : Definition510CreationTrace base G schedule M.molecule)

include trace in
/-- The labels of a creation-trace molecule are ambient labels of the
base, hence within the ambient particle range. -/
theorem definition510CreationTrace_labelBounds
    (line : M.molecule.data.incidence.Line) :
    M.molecule.labels line ∈ Finset.Icc 1 N := by
  rw [trace.label_allODeletion_lineEquiv line]
  exact (base.1.lineLabelEquiv (trace.allODeletion.lineEquiv line)).1.2

include trace in
/-- The labels of a creation-trace molecule are injective: they factor the
injective base labeling through the reverse-deletion line equivalence. -/
theorem definition510CreationTrace_labelInjective :
    Function.Injective M.molecule.labels := by
  intro first second heq
  rw [trace.label_allODeletion_lineEquiv first,
    trace.label_allODeletion_lineEquiv second] at heq
  exact trace.allODeletion.lineEquiv.injective
    ((definition510BaseLineLabeling base).toEmbedding.injective heq)

/-- The unconditional canonical equation-(5.10) carrier boundary of a
creation-trace molecule. -/
def definition510CreationTrace_carrierBoundary :
    Definition57ExactEquation510CarrierBoundary N ell M :=
  definition57ExactCanonicalCarrierBoundary_of_labels M
    trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace)
    (definition510CreationTrace_labelInjective M trace)

include trace in
/-- Every exact cluster of a creation-trace molecule is reconstructible
outright. -/
theorem definition510CreationTrace_isReconstructible
    (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterIsReconstructible N M cluster :=
  definition57ExactClusterIsReconstructible_of_labels M
    trace.allODeletedCMolecule
    (definition510CreationTrace_labelBounds M trace)
    (definition510CreationTrace_labelInjective M trace) cluster

/-- The reconstructed cluster carrier at the trace deletion is
definitionally the canonical component restriction of the base itself:
the data-level docking of the equation-(5.10) reconstruction with the
Lemma-5.5 canonical components of the base. -/
theorem definition510CreationTrace_reconstructionData_eq
    (cluster : Definition57ExactCluster M.molecule) :
    definition57ExactClusterReconstructionData M
        trace.allODeletedCMolecule cluster =
      componentRestrictionData base.1.data base.1.wellFormed
        {definition57ExactClusterTargetComponent M
          trace.allODeletedCMolecule cluster} :=
  rfl

end

end Boltzmann.HardSphere
