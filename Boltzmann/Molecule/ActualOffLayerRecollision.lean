module

public import Boltzmann.Molecule.ODeletionExactLayerReaders
public import Boltzmann.Molecule.ActualLayerRawRecollisionTransport
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.CollisionEventClusterRank

/-!
# An actual off-layer O-deletion preserves the original whole-layer rho

Definition 12.8 and Proposition 12.9, complete proof Parts 1--3,
printed pages 137--139 of arXiv:2408.07818v3. Refining one physical layer
must keep the original rho budget of every different physical layer.
The actual layer cut retains the same occurring lines and layer atoms
under the actual surgery, so its literal line/collision graph is unchanged
up to the existing names. Existing whole-cut bond/line rank and original
induced-bond rank identities then give the ORIGINAL integer rho equality.

Every occurring empty line is retained. No descendant-closed selection,
forest, all-C, target source-family, or rank certificate is assumed.
This is a one-step off-layer result, not the full multi-layer budget,
thin-layer construction, or Proposition 12.9(8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}

private theorem c2641_layer_member_iff (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (atom : RetainedODeletionAtom deletion.site) :
    deletion.atomEquiv atom ∈ target.layers.atomsAt
        (AtomLayer.cast deletion.bounds_eq layer) ↔
      atom.val ∈ source.layers.atomsAt layer := by
  rw [target.layers.mem_atomsAt, source.layers.mem_atomsAt, deletion.atomLayer_map]
  constructor
  · intro equal
    apply Subtype.ext
    have values := congrArg Subtype.val equal
    simpa only [AtomLayer.val_cast] using values
  · exact congrArg (AtomLayer.cast deletion.bounds_eq)

private def c2641_retainedLayerAtom (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (atom : source.incidence.AtomIn (source.layers.atomsAt layer)) :
    RetainedODeletionAtom deletion.site :=
  ⟨atom.val, by
    intro equal
    apply outside
    rw [← equal]
    exact (source.layers.mem_atomsAt layer atom.val).mp atom.property⟩

/-- The SAME actual atom map restricts to all atoms of an unaffected
physical layer. The only removed atom is outside this exact layer. -/
def offLayerAtomEquiv (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    source.incidence.AtomIn (source.layers.atomsAt layer) ≃
      target.incidence.AtomIn
        (target.layers.atomsAt (AtomLayer.cast deletion.bounds_eq layer)) where
  toFun atom :=
    ⟨deletion.atomEquiv (c2641_retainedLayerAtom deletion layer outside atom),
      (c2641_layer_member_iff deletion layer _).mpr atom.property⟩
  invFun atom :=
    ⟨(deletion.atomEquiv.symm atom.val).val,
      (c2641_layer_member_iff deletion layer _).mp (by
        simpa only [Equiv.apply_symm_apply] using atom.property)⟩
  left_inv atom := by
    apply Subtype.ext
    exact congrArg (fun kept : RetainedODeletionAtom deletion.site => kept.val)
      (deletion.atomEquiv.symm_apply_apply
        (c2641_retainedLayerAtom deletion layer outside atom))
  right_inv atom := by
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply atom.val

/-- The literal line/collision graphs of the two ACTUAL temporal cuts
are isomorphic through the original surgery's line and atom names.
This retains all occurring atom-free lines and every atom-edge identity. -/
def offLayerLayerCutLineGraphIso (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    FiniteUndirectedMultigraphIso
      ((source.layerCutMoleculeData deletion.sourceWellFormed layer).incidence.lineCollisionGraph
        (source.layerCutMoleculeData_wellFormed
          deletion.sourceWellFormed layer).atomsHaveTwoBottomPorts)
      ((target.layerCutMoleculeData deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)).incidence.lineCollisionGraph
        (target.layerCutMoleculeData_wellFormed deletion.targetWellFormed
          (AtomLayer.cast deletion.bounds_eq layer)).atomsHaveTwoBottomPorts) := by
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let sourceCut := source.layerCutMoleculeData deletion.sourceWellFormed layer
  let targetCut := target.layerCutMoleculeData deletion.targetWellFormed targetLayer
  let sourceWF := source.layerCutMoleculeData_wellFormed deletion.sourceWellFormed layer
  let targetWF := target.layerCutMoleculeData_wellFormed deletion.targetWellFormed targetLayer
  let atoms : sourceCut.incidence.Atom ≃ targetCut.incidence.Atom :=
    ((source.layerCutAtomEquivIdentity layer).symm.trans
      (deletion.offLayerAtomEquiv layer outside)).trans
        (target.layerCutAtomEquivIdentity targetLayer)
  let lines : sourceCut.incidence.Line ≃ targetCut.incidence.Line :=
    ((source.layerCutLineEquivIdentity layer).symm.trans
      (deletion.exactLayerLineEquiv layer)).trans
        (target.layerCutLineEquivIdentity targetLayer)
  have incidence (atom : sourceCut.incidence.Atom) (line : sourceCut.incidence.Line) :
      targetCut.incidence.AtomOnLine (atoms atom) (lines line) ↔
        sourceCut.incidence.AtomOnLine atom line := by
    let originalAtom := (source.layerCutAtomEquivIdentity layer).symm atom
    let originalLine := (source.layerCutLineEquivIdentity layer).symm line
    have sourceRead := source.layerCutRawIncidence_atomOnLine_naming_iff
      deletion.sourceWellFormed layer (source.layerCutInitialLinkCount layer)
      originalAtom originalLine
    have targetRead := target.layerCutRawIncidence_atomOnLine_naming_iff
      deletion.targetWellFormed targetLayer (target.layerCutInitialLinkCount targetLayer)
      (deletion.offLayerAtomEquiv layer outside originalAtom)
      (deletion.exactLayerLineEquiv layer originalLine)
    calc
      _ ↔ target.incidence.AtomOnLine
          (deletion.offLayerAtomEquiv layer outside originalAtom).val
          (deletion.exactLayerLineEquiv layer originalLine).val := targetRead
      _ ↔ source.incidence.AtomOnLine originalAtom.val originalLine.val :=
        deletion.atomOnLine_atomEquiv_iff
          (c2641_retainedLayerAtom deletion layer outside originalAtom) originalLine.val
      _ ↔ _ := by
        simpa only [originalAtom, originalLine, Equiv.apply_symm_apply,
          sourceCut, MoleculeData.layerCutMoleculeData_incidence] using sourceRead.symm
  refine { vertexEquiv := lines, edgeEquiv := atoms, endpoints_map := ?_ }
  intro atom
  change targetCut.incidence.lineEndpoints targetWF.atomsHaveTwoBottomPorts (atoms atom) =
    Sym2.map lines (sourceCut.incidence.lineEndpoints sourceWF.atomsHaveTwoBottomPorts atom)
  apply Sym2.ext
  intro line
  rw [targetCut.incidence.mem_lineEndpoints_iff_atomOnLine
    targetWF.linePathWellFormed targetWF.atomsHaveTwoTopPorts
    targetWF.atomsHaveTwoBottomPorts]
  constructor
  · intro targetOn
    have sourceOn := (incidence atom (lines.symm line)).mp (by
      simpa only [Equiv.apply_symm_apply] using targetOn)
    exact Sym2.mem_map.mpr ⟨lines.symm line,
      (sourceCut.incidence.mem_lineEndpoints_iff_atomOnLine
        sourceWF.linePathWellFormed sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts atom _).mpr sourceOn,
      lines.apply_symm_apply line⟩
  · intro member
    obtain ⟨original, originalMember, named⟩ := Sym2.mem_map.mp member
    have originalOn := (sourceCut.incidence.mem_lineEndpoints_iff_atomOnLine
      sourceWF.linePathWellFormed sourceWF.atomsHaveTwoTopPorts
      sourceWF.atomsHaveTwoBottomPorts atom original).mp originalMember
    exact named ▸ (incidence atom original).mpr originalOn

/-- Deleting an O-atom outside the queried original physical layer
preserves its WHOLE original Definition-3.13 recollision number, as an
integer. No target rank or forest premise is supplied. -/
theorem original_layer_recollisionNumber_eq_of_site_not_mem
    (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (outside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    target.incidence.recollisionNumber deletion.targetWellFormed.bondOrientation
        (target.layers.atomsAt (AtomLayer.cast deletion.bounds_eq layer)) =
      source.incidence.recollisionNumber deletion.sourceWellFormed.bondOrientation
        (source.layers.atomsAt layer) := by
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let sourceCut := source.layerCutMoleculeData deletion.sourceWellFormed layer
  let targetCut := target.layerCutMoleculeData deletion.targetWellFormed targetLayer
  let sourceWF := source.layerCutMoleculeData_wellFormed deletion.sourceWellFormed layer
  let targetWF := target.layerCutMoleculeData_wellFormed deletion.targetWellFormed targetLayer
  calc
    _ = (targetCut.incidence.atomBondMultigraph targetWF.bondOrientation).circuitRank :=
      (ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber
        target deletion.targetWellFormed targetLayer).symm
    _ = (targetCut.incidence.lineCollisionGraph targetWF.atomsHaveTwoBottomPorts).circuitRank :=
      targetCut.incidence.circuitRank_atomBond_eq_lineCollision_of_linePath
        targetWF.linePathWellFormed targetWF.atomsHaveTwoTopPorts targetWF.atomsHaveTwoBottomPorts
    _ = (sourceCut.incidence.lineCollisionGraph sourceWF.atomsHaveTwoBottomPorts).circuitRank :=
      (deletion.offLayerLayerCutLineGraphIso layer outside).circuitRank_eq.symm
    _ = (sourceCut.incidence.atomBondMultigraph sourceWF.bondOrientation).circuitRank :=
      (sourceCut.incidence.circuitRank_atomBond_eq_lineCollision_of_linePath
        sourceWF.linePathWellFormed sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts).symm
    _ = _ :=
      ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber
        source deletion.sourceWellFormed layer

end
end Boltzmann.Molecule.ODeletion
