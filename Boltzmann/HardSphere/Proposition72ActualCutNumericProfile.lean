module

public import Boltzmann.HardSphere.Proposition72FixedCodeCoordinates
public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds
public import Boltzmann.Molecule.ActualLayerRawRecollisionTransport

/-!
# Actual cut-code counts are the original atom and recollision profile

The code is produced on the actual singleton temporal cut. Its atom and
extra-bond indices must therefore be related back to the ORIGINAL layer,
not silently substituted by whole-molecule counts. Existing literal cut
carriers and original rank transport give both exact identities. Canonical
line coordinates have precisely the complete original occurring-line count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private def allLayerAtomBondIso (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ M.data.layers.atomsAt layer) :
    FiniteUndirectedMultigraphIso
      (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
      (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation) where
  vertexEquiv := (proposition72AllLayerAtomEquiv M layer allAtoms).symm
  edgeEquiv := (proposition72AllLayerBondEquiv M layer allAtoms).symm
  endpoints_map _ := rfl

/-- A complete singleton presentation's recollision number is exactly its
whole actual bond rank; all original edge identities remain present. -/
theorem proposition72SingleLayerRecollision_eq_atomBondRank (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (allAtoms : ∀ atom, atom ∈ M.data.layers.atomsAt layer) :
    M.layerRecollisionNumber layer =
      (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation).circuitRank := by
  rw [LabeledMolecule.layerRecollisionNumber,
    ← RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact (allLayerAtomBondIso M layer allAtoms).circuitRank_eq

/-- The actual cut's singleton recollision index is the SAME original
induced-layer recollision number, including atom-empty layers. -/
theorem proposition72ActualCutRecollision_eq_original (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.layerCut layer).layerRecollisionNumber (M.data.layerCutSoleLayer layer) =
      M.layerRecollisionNumber layer := by
  rw [proposition72SingleLayerRecollision_eq_atomBondRank (M.layerCut layer)
    (M.data.layerCutSoleLayer layer) (proposition72ActualCut_allAtoms M layer)]
  exact ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber
    M.data M.wellFormed layer

/-- The actual sized cut code stores exactly the original layer atom count. -/
theorem proposition72ActualCutIncidenceCode_atoms (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (proposition72ActualCutIncidenceCode M layer).1.1 = (M.data.layers.atomsAt layer).card := by
  change Fintype.card ((M.layerCut layer).data.incidence.AtomIn
    ((M.layerCut layer).data.layers.atomsAt (M.data.layerCutSoleLayer layer))) = _
  rw [← Fintype.card_congr (proposition72AllLayerAtomEquiv (M.layerCut layer)
    (M.data.layerCutSoleLayer layer) (proposition72ActualCut_allAtoms M layer)), Identity.card]
  change Fintype.card (M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) = _
  exact Fintype.card_coe _

/-- The actual sized cut code stores exactly the original nonnegative
extra-edge count, not a rank from a different or simplified graph. -/
theorem proposition72ActualCutIncidenceCode_extra (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (proposition72ActualCutIncidenceCode M layer).1.2.1 = (M.layerRecollisionNumber layer).toNat :=
  congrArg Int.toNat (proposition72ActualCutRecollision_eq_original M layer)

/-- The actual cut-code atom profile sums to the ORIGINAL total atom count. -/
theorem proposition72ActualCutIncidenceCode_atoms_sum (M : LabeledMolecule) :
    (∑ layer : AtomLayer M.data.layers.bounds, (proposition72ActualCutIncidenceCode M layer).1.1) =
      M.data.incidence.atomCount := by
  simp only [proposition72ActualCutIncidenceCode_atoms]
  exact M.data.atomCount_eq_sum_card_atomsAt.symm

/-- The same canonical coordinate carrier has exactly the actual complete
raw line count for every presentation in its fixed code fiber. -/
theorem Proposition72PresentationOfCode.lines_card {code : Proposition72RealizedIncidenceCode}
    (presentation : Proposition72PresentationOfCode code) :
    Fintype.card code.Line = presentation.1.molecule.data.incidence.lineCount := by
  rw [← Fintype.card_congr presentation.lines, Identity.card]

/-- The actual cut's common code-dependent line carrier has the original
full occurring-line cardinality, including every atom-free line. -/
theorem proposition72ActualCutCanonicalLines_card (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fintype.card (proposition72ActualCutPresentation M layer).realizedCode.Line =
      (M.data.layers.linesOccurringAt layer).card := by
  rw [(proposition72ActualCutPresentation M layer).lineCoordinates_card]
  change Fintype.card (M.data.ExactLayerLine layer) = _
  exact Fintype.card_coe _

end
end Boltzmann.HardSphere
