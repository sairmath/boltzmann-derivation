module

public import Boltzmann.Molecule.AllODeletionConstructedLayerCutComparison
public import Boltzmann.Molecule.AllODeletionSourceIsoTransport

/-!
# The constructed cut/deletion comparison on an original source piece

An actual complete data isomorphism from the original mixed temporal cut
to a source piece transports the piece's genuine deletion chain. The
constructed physical comparison then composes with the actual terminal
isomorphism. Both original line and original link maps commute exactly.
The zero-step chain keeps the source isomorphism, as required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Complete source-isomorphism transport preserves the original link
square as well as its previously proved original-line square. -/
theorem transportSourceIso_linkEquiv_map
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) (link : source.incidence.Link) :
    (transportSourceIso sourceIso deletion).targetIso.incidenceIso.linkEquiv
        ((transportSourceIso sourceIso deletion).transported.linkEquiv link) =
      deletion.linkEquiv (sourceIso.incidenceIso.linkEquiv link) := by
  cases deletion <;> rfl

/-- Compare the native cut of the whole deletion target directly with the
actual original piece's deletion target. Only the existing complete source
cut/piece isomorphism is supplied; no target isomorphism or target history
is a premise. The constructed comparison retains exact original line and
link maps, hence also all original roots and unordered link endpoints. -/
theorem exists_originalSourcePiece_cutAllO_dataIso
    {source target piece pieceTarget : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (full : source.IsFull)
    (layer : AtomLayer source.layers.bounds) (lowest : 1 ≤ layer.1)
    (cutIso : MoleculeDataIso
      (source.layerCutMoleculeData deletion.source_wellFormed layer) piece)
    (pieceDeletion : AllODeletion piece pieceTarget)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 2 ≤ d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (distinct : Function.Injective state.2) :
    ∃ iso : MoleculeDataIso
        (target.layerCutMoleculeData deletion.target_wellFormed
          (AtomLayer.cast deletion.bounds_eq layer)) pieceTarget,
      iso.incidenceIso.lineEquiv = (deletion.layerCutOriginalLineEquiv layer).symm.trans
        (cutIso.incidenceIso.lineEquiv.trans pieceDeletion.lineEquiv) ∧
      iso.incidenceIso.linkEquiv = (deletion.layerCutOriginalLinkEquiv layer).symm.trans
        (cutIso.incidenceIso.linkEquiv.trans pieceDeletion.linkEquiv) := by
  let transported := transportSourceIso cutIso pieceDeletion
  obtain ⟨nativeReduction, localReduction, comparison, _nativeReader, _localReader,
      _nativeDomain, _localDomain, lines, links, _times⟩ :=
    deletion.exists_layerCut_sourceAllO_constructed_dataIso full layer lowest
      transported.transported labels Identity.equivFin Identity.equivFin
      presentations tau positive dimension state regular domain distinct
  refine ⟨comparison.trans transported.targetIso, ?_, ?_⟩
  · apply Equiv.ext
    intro line
    change transported.targetIso.incidenceIso.lineEquiv (comparison.incidenceIso.lineEquiv line) = _
    rw [lines]
    exact transported.lineEquiv_map ((deletion.layerCutOriginalLineEquiv layer).symm line)
  · apply Equiv.ext
    intro link
    change transported.targetIso.incidenceIso.linkEquiv (comparison.incidenceIso.linkEquiv link) = _
    rw [links]
    exact transportSourceIso_linkEquiv_map cutIso pieceDeletion
      ((deletion.layerCutOriginalLinkEquiv layer).symm link)

end
end Boltzmann.Molecule.AllODeletion
