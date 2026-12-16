module

public import Boltzmann.Molecule.LayerCutSubmoleculeRealization
public import Boltzmann.Molecule.SubmoleculeRealizationComposition

/-!
# Rebase an actual induced realization onto the original temporal layer

An atom subset of the actual temporal cut pulls back to original ambient
atoms. Any genuine realization of those original atoms is therefore also
a genuine realization relative to that ACTUAL temporal cut. Exact inverse
cut carrier maps supply the new atom/port/edge equivalences, and the proved
recutting edge-form identity supplies all boundary statuses. Original
lifespans derive the incident-line inclusion into the temporal carrier.

The target realization against the whole ambient is the input, not the
desired realization against the local layer. No carrier alignment, line
occurrence, recut form or local seriality is an extra hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (layer : AtomLayer data.layers.bounds)
  (selected : AtomSubmolecule (data.layerCutMoleculeData wellFormed layer))
  {target : MoleculeData}

local notation "Cut" => data.layerCutMoleculeData wellFormed layer
local notation "CutMap" => data.layerCutAtomSubmoleculeRealization wellFormed layer

private def rebaseRetainedEdge
    (edge : RetainedSubmoleculeEdge data ((CutMap).cutAtoms selected)) :
    RetainedSubmoleculeEdge data (data.layers.atomsAt layer) :=
  ⟨edge.1, by
    obtain ⟨port, atEdge, member⟩ := edge.2
    exact ⟨port, atEdge, (CutMap).cutAtoms_subset selected member⟩⟩

private theorem rebase_cut_serial_iff
    (atom : RetainedSubmoleculeAtom data ((CutMap).cutAtoms selected))
    (lower upper : RetainedSubmoleculeEdge data ((CutMap).cutAtoms selected)) :
    (Cut).incidence.SerialAt ((CutMap).cutAtomEquiv selected atom).1
        ((CutMap).cutEdgeEquiv selected lower).1 ((CutMap).cutEdgeEquiv selected upper).1 ↔
      data.incidence.SerialAt atom.1 lower.1 upper.1 :=
  (CutMap).serialAt_map_iff ⟨atom.1, (CutMap).cutAtoms_subset selected atom.2⟩
    (rebaseRetainedEdge data wellFormed layer selected lower)
    (rebaseRetainedEdge data wellFormed layer selected upper)

private def rebaseSourceLayerLine
    (realization : AtomSubmoleculeRealization data target ((CutMap).cutAtoms selected))
    (line : AtomIncidentTargetLine target) : data.ExactLayerLine layer :=
  ⟨realization.lineSource line, by
    obtain ⟨edge, owner⟩ := line.2
    let original := realization.edgeEquiv.symm edge
    obtain ⟨port, atEdge, member⟩ := original.2
    have inLayer := (data.layers.mem_atomsAt layer _).mp
      ((CutMap).cutAtoms_subset selected member)
    have same : (realization.edgeEquiv original).line = line := by
      apply Subtype.ext
      change target.incidence.lineOfEdge
        (realization.edgeEquiv (realization.edgeEquiv.symm edge)).1 = line.1
      rw [Equiv.apply_symm_apply]
      exact owner
    have originalOwner : realization.lineSource line = data.incidence.lineOfEdge original.1 := by
      rw [← same]
      exact realization.lineOfEdge_map original
    rw [originalOwner]
    exact (data.exactLayerLineOfAtomOnLine wellFormed layer
      (data.incidence.portAtom port) inLayer (data.incidence.lineOfEdge original.1)
      ⟨port, rfl, congrArg data.incidence.lineOfEdge atEdge⟩).2⟩

/-- Transfer an actual whole-ambient induced realization to the SAME
original temporal cut, proving every local incidence-core clause. -/
def rebaseSubmoleculeRealizationToLayerCut
    (realization : AtomSubmoleculeRealization data target ((CutMap).cutAtoms selected)) :
    AtomSubmoleculeRealization Cut target selected where
  ambientWellFormed := data.layerCutMoleculeData_wellFormed wellFormed layer
  targetWellFormed := realization.targetWellFormed
  atomEquiv := ((CutMap).cutAtomEquiv selected).symm.trans realization.atomEquiv
  edgeEquiv := ((CutMap).cutEdgeEquiv selected).symm.trans realization.edgeEquiv
  portEquiv := ((CutMap).cutPortEquiv selected).symm.trans realization.portEquiv
  lineSource line := data.layerCutLineEquivIdentity layer
    (rebaseSourceLayerLine data wellFormed layer selected realization line)
  atomKind_map atom := by
    obtain ⟨original, rfl⟩ := ((CutMap).cutAtomEquiv selected).surjective atom
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
      (realization.atomKind_map original).trans
        (((CutMap).cut_incidence_readers selected).1 original).symm
  edgeForm_map edge := by
    obtain ⟨original, rfl⟩ := ((CutMap).cutEdgeEquiv selected).surjective edge
    have same := (realization.edgeForm_map original).unique
      (data.allLineAtomPrefixEdgeForm_retained ((CutMap).cutAtoms selected) original)
    have localForm := (Cut).allLineAtomPrefixEdgeForm_retained selected
      ((CutMap).cutEdgeEquiv selected original)
    rw [(CutMap).cut_edgeForm selected original, ← same] at localForm
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using localForm
  portEdge_map port := by
    obtain ⟨original, rfl⟩ := ((CutMap).cutPortEquiv selected).surjective port
    have same := ((CutMap).cut_incidence_readers selected).2.2.1 original
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, same] using
      realization.portEdge_map original
  portAtom_map port := by
    obtain ⟨original, rfl⟩ := ((CutMap).cutPortEquiv selected).surjective port
    have same := ((CutMap).cut_incidence_readers selected).2.1 original
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, same] using
      realization.portAtom_map original
  portSide_map port := by
    obtain ⟨original, rfl⟩ := ((CutMap).cutPortEquiv selected).surjective port
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
      (realization.portSide_map original).trans
        (((CutMap).cut_incidence_readers selected).2.2.2 original).symm
  lineOfEdge_map edge := by
    obtain ⟨original, rfl⟩ := ((CutMap).cutEdgeEquiv selected).surjective edge
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    apply (data.layerCutLineEquivIdentity layer).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    change realization.lineSource (realization.edgeEquiv original).line =
      (CutMap).lineSource
        ((CutMap).edgeEquiv (rebaseRetainedEdge data wellFormed layer selected original)).line
    exact (realization.lineOfEdge_map original).trans
      ((CutMap).lineOfEdge_map (rebaseRetainedEdge data wellFormed layer selected original)).symm
  serialAt_map_iff atom lower upper := by
    obtain ⟨originalAtom, rfl⟩ := ((CutMap).cutAtomEquiv selected).surjective atom
    obtain ⟨originalLower, rfl⟩ := ((CutMap).cutEdgeEquiv selected).surjective lower
    obtain ⟨originalUpper, rfl⟩ := ((CutMap).cutEdgeEquiv selected).surjective upper
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
      (realization.serialAt_map_iff originalAtom originalLower originalUpper).trans
        (rebase_cut_serial_iff data wellFormed layer selected
          originalAtom originalLower originalUpper).symm

end
end Boltzmann.Molecule.MoleculeData
