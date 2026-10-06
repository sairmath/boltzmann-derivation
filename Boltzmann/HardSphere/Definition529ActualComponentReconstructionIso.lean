module

public import Boltzmann.HardSphere.AllODeletionRestrictedClusterIdentification
public import Boltzmann.HardSphere.Definition529ActualComponentClusterTransport
public import Boltzmann.HardSphere.Equation510ArbitraryReconstructionCanonicalIso

/-!
# Full actual component reconstruction comparison

Each actual Definition-5.14 component reconstruction is fully isomorphic to
the corresponding ORIGINAL supplied reconstruction. Both stored complete
deletions remain unchanged. First canonicalize each reconstruction against
its own deletion, compare the actual singleton terminal restrictions using
proved whole-component localization and normal forms, and undo the original
reconstruction's canonicalization.

The full data isomorphism has exactly the previously proved physical line
correspondence. This is proved through the original source-line readers,
not inferred from equal cardinalities or from equal particle supports.
Every original particle label is consequently preserved, including labels
of non-root and atom-free lines. No prescribed-flow, reduction-indicator,
certified-order, or equation-(5.59) identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)

private abbrev localReconstruction :=
  (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.realizes cluster

private abbrev originalReconstruction :=
  realization.equation510Boundary.clusters.realizes
    (realization.retainedActualComponentClusterEquiv Hprev part cluster).1

/-- The canonical comparison uses the two ORIGINAL stored deletions, with
the exact original-cluster singleton established by restriction transport. -/
private def actualComponentCanonicalComparison :
    MoleculeDataIso
      (definition57ExactClusterReconstructionData
        (definition514ActualComponentOneLayerMolecule realization.retainedExactFAtRoot Hprev part)
        (localReconstruction realization Hprev part cluster).globalDeletion cluster)
      (definition57ExactClusterReconstructionData realization.retained
        (originalReconstruction realization Hprev part cluster).globalDeletion
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1) := by
  cases part with
  | none =>
      exact (AllODeletion.restrictedClusterPhysicalIso realization.retained.molecule
        (originalReconstruction realization Hprev none cluster).globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev none)
        (localReconstruction realization Hprev none cluster).globalDeletion.deletion cluster).dataIso
  | some root =>
      exact (AllODeletion.restrictedClusterPhysicalIso realization.retained.molecule
        (originalReconstruction realization Hprev (some root) cluster).globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev (some root))
        (localReconstruction realization Hprev (some root) cluster).globalDeletion.deletion
        cluster).dataIso

/-- The canonical comparison reads the actual original source line through
the given local and original complete deletions. -/
private theorem actualComponentCanonicalComparison_targetLine
    (line : (definition57ExactClusterReconstructionData
      (definition514ActualComponentOneLayerMolecule realization.retainedExactFAtRoot Hprev part)
      (localReconstruction realization Hprev part cluster).globalDeletion cluster).incidence.Line) :
    (definition57ExactClusterTargetLineEquiv realization.retained
      (originalReconstruction realization Hprev part cluster).globalDeletion
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
      ((actualComponentCanonicalComparison realization Hprev part cluster
        ).incidenceIso.lineEquiv line)).1 =
      (originalReconstruction realization Hprev part cluster).globalDeletion.deletion.lineEquiv
        ((definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part
          ).lineEquiv.symm
          ((localReconstruction realization Hprev part cluster).globalDeletion.deletion.lineEquiv.symm
            (definition57ExactClusterTargetLineEquiv
              (definition514ActualComponentOneLayerMolecule
                realization.retainedExactFAtRoot Hprev part)
              (localReconstruction realization Hprev part cluster).globalDeletion cluster line
                ).1)).1 := by
  cases part with
  | none =>
      exact AllODeletion.restrictedClusterPhysicalIso_line_source realization.retained.molecule
        (originalReconstruction realization Hprev none cluster).globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev none)
        (localReconstruction realization Hprev none cluster).globalDeletion.deletion cluster line
  | some root =>
      exact AllODeletion.restrictedClusterPhysicalIso_line_source realization.retained.molecule
        (originalReconstruction realization Hprev (some root) cluster).globalDeletion.deletion
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev (some root))
        (localReconstruction realization Hprev (some root) cluster).globalDeletion.deletion
        cluster line

/-- Full molecule-data comparison from the actual local reconstructed
cluster to the corresponding arbitrary ORIGINAL supplied reconstruction. -/
def retainedActualComponentReconstructionDataIso :
    MoleculeDataIso
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        cluster).data
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).data :=
  (localReconstruction realization Hprev part cluster).canonicalDataIso.trans
    ((actualComponentCanonicalComparison realization Hprev part cluster).trans
      (originalReconstruction realization Hprev part cluster).canonicalDataIso.symm)

/-- The full data comparison preserves the original retained source-line
reader, including the actual component embedding and both stored reconstructions. -/
theorem retainedActualComponentReconstructionDataIso_sourceLine
    (line : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Line) :
    ((realization.equation510Boundary.clusters.realizes
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).lineEquiv
      ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
        ).incidenceIso.lineEquiv line)).1 =
      definition514ComponentLineEmbedding realization.retainedExactFAtRoot Hprev part
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.realizes cluster).lineEquiv line).1 := by
  let localR := localReconstruction realization Hprev part cluster
  let originalR := originalReconstruction realization Hprev part cluster
  let middle := actualComponentCanonicalComparison realization Hprev part cluster
  apply originalR.globalDeletion.deletion.lineEquiv.injective
  calc
    _ = (originalR.targetLineEquiv
        ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
          ).incidenceIso.lineEquiv line)).1 :=
      (originalR.targetLineEquiv_source _).symm
    _ = (definition57ExactClusterTargetLineEquiv realization.retained originalR.globalDeletion
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
        (middle.incidenceIso.lineEquiv
          (localR.canonicalDataIso.incidenceIso.lineEquiv line))).1 := by
      rw [← originalR.canonicalDataIso_targetLine]
      change (definition57ExactClusterTargetLineEquiv realization.retained originalR.globalDeletion
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
        (originalR.canonicalDataIso.incidenceIso.lineEquiv
          (originalR.canonicalDataIso.incidenceIso.lineEquiv.symm
            (middle.incidenceIso.lineEquiv
              (localR.canonicalDataIso.incidenceIso.lineEquiv line))))).1 = _
      rw [Equiv.apply_symm_apply]
    _ = originalR.globalDeletion.deletion.lineEquiv
        ((definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part
          ).lineEquiv.symm
          (localR.globalDeletion.deletion.lineEquiv.symm
            (definition57ExactClusterTargetLineEquiv
              (definition514ActualComponentOneLayerMolecule
                realization.retainedExactFAtRoot Hprev part)
              localR.globalDeletion cluster
              (localR.canonicalDataIso.incidenceIso.lineEquiv line)).1)).1 :=
      actualComponentCanonicalComparison_targetLine realization Hprev part cluster
        (localR.canonicalDataIso.incidenceIso.lineEquiv line)
    _ = _ := by
      rw [localR.canonicalDataIso_targetLine, localR.targetLineEquiv_source,
        Equiv.symm_apply_apply, definition514ActualComponentRestriction_line_source]

/-- The full data isomorphism realizes EXACTLY the existing actual line
correspondence, not merely some physical-label-preserving permutation. -/
theorem retainedActualComponentReconstructionDataIso_line_eq
    (line : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Line) :
    (realization.retainedActualComponentReconstructionDataIso Hprev part cluster
      ).incidenceIso.lineEquiv line =
      realization.retainedActualComponentReconstructedLineEquiv Hprev part cluster line := by
  apply (realization.equation510Boundary.clusters.realizes
    (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).lineEquiv.injective
  apply Subtype.ext
  rw [realization.retainedActualComponentReconstructionDataIso_sourceLine,
    realization.retainedActualComponentReconstructedLineEquiv_source]

/-- Every original one-based physical particle label is preserved by the
full data comparison, without any normalization or new label premise. -/
theorem retainedActualComponentReconstructionDataIso_particleLabel
    (line : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Line) :
    ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        cluster).particleLabel line =
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).particleLabel
        ((realization.retainedActualComponentReconstructionDataIso Hprev part cluster
          ).incidenceIso.lineEquiv line) := by
  rw [realization.retainedActualComponentReconstructionDataIso_line_eq]
  exact realization.retainedActualComponentReconstructedLineEquiv_particleLabel
    Hprev part cluster line

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
