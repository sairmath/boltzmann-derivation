module

public import Boltzmann.Molecule.LayerCutMolecule

/-!
# Actual temporal cut line carriers and both exact adjacency relations

The complete original occurring-line subtype is equivalent to the
complete actual cut line subtype at its sole physical layer. Every
actual cut line occurs there, so no empty-line representative is lost.
Both whole-layer adjacency and retained-C adjacency are reflected and
preserved through actual named atoms and original AtomOnLine witnesses.
No F qualification, component equivalence or target certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Exact original occurring lines are precisely the actual cut's occurring
lines at the sole layer, via the fixed actual finite line naming. -/
noncomputable def layerCutExactLineEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.ExactLayerLine layer ≃
      (data.layerCutMoleculeData h layer).ExactLayerLine (data.layerCutSoleLayer layer) where
  toFun line := ⟨data.layerCutLineEquivIdentity layer line,
    (data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer)).mem_linesOccurringAt
      (data.layerCutSoleLayer layer) _ |>.mpr
        (data.layerCutLayerData_lineOccursAt_soleLayer h layer
          (data.layerCutInitialLinkCount layer) _)⟩
  invFun line := (data.layerCutLineEquivIdentity layer).symm line.1
  left_inv line := (data.layerCutLineEquivIdentity layer).symm_apply_apply line
  right_inv line := Subtype.ext ((data.layerCutLineEquivIdentity layer).apply_symm_apply line.1)

/-- The exact line-carrier equivalence retains the fixed raw line name. -/
@[simp] theorem layerCutExactLineEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.ExactLayerLine layer) :
    (data.layerCutExactLineEquiv h layer line).1 =
      data.layerCutLineEquivIdentity layer line := rfl

/-- Its inverse is exactly the original occurring-line decoder. -/
@[simp] theorem layerCutExactLineEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : (data.layerCutMoleculeData h layer).ExactLayerLine
      (data.layerCutSoleLayer layer)) :
    (data.layerCutExactLineEquiv h layer).symm line =
      (data.layerCutLineEquivIdentity layer).symm line.1 := rfl

/-- Adjacency through any actual cut atom is exactly original layer adjacency. -/
theorem layerCutExactLayerAdjacent_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).ExactLayerAdjacent
        (data.layerCutSoleLayer layer)
        (data.layerCutExactLineEquiv h layer first)
        (data.layerCutExactLineEquiv h layer second) ↔
      data.ExactLayerAdjacent layer first second := by
  constructor
  · rintro ⟨namedAtom, _, firstOnLine, secondOnLine⟩
    obtain ⟨atom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective namedAtom
    refine ⟨atom.1, (data.layers.mem_atomsAt layer atom.1).mp atom.2, ?_, ?_⟩
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) atom first).mp firstOnLine
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) atom second).mp secondOnLine
  · rintro ⟨atom, inLayer, firstOnLine, secondOnLine⟩
    let retained : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
      ⟨atom, (data.layers.mem_atomsAt layer atom).mpr inLayer⟩
    refine ⟨data.layerCutAtomEquivIdentity layer retained, ?_, ?_, ?_⟩
    · exact data.layerCutLayerData_atomLayer_naming h layer
        (data.layerCutInitialLinkCount layer) retained
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) retained first).mpr firstOnLine
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) retained second).mpr secondOnLine

/-- Adjacency through a retained actual C-atom is exactly original layer C-adjacency. -/
theorem layerCutExactLayerCAdjacent_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).ExactLayerCAdjacent
        (data.layerCutSoleLayer layer)
        (data.layerCutExactLineEquiv h layer first)
        (data.layerCutExactLineEquiv h layer second) ↔
      data.ExactLayerCAdjacent layer first second := by
  constructor
  · rintro ⟨namedAtom, _, kind, firstOnLine, secondOnLine⟩
    obtain ⟨atom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective namedAtom
    refine ⟨atom.1, (data.layers.mem_atomsAt layer atom.1).mp atom.2, ?_, ?_, ?_⟩
    · exact (data.layerCutRawIncidence_atomKind_naming h layer
        (data.layerCutInitialLinkCount layer) atom).symm.trans kind
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) atom first).mp firstOnLine
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) atom second).mp secondOnLine
  · rintro ⟨atom, inLayer, kind, firstOnLine, secondOnLine⟩
    let retained : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer} :=
      ⟨atom, (data.layers.mem_atomsAt layer atom).mpr inLayer⟩
    refine ⟨data.layerCutAtomEquivIdentity layer retained, ?_, ?_, ?_, ?_⟩
    · exact data.layerCutLayerData_atomLayer_naming h layer
        (data.layerCutInitialLinkCount layer) retained
    · exact (data.layerCutRawIncidence_atomKind_naming h layer
        (data.layerCutInitialLinkCount layer) retained).trans kind
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) retained first).mpr firstOnLine
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) retained second).mpr secondOnLine

end Boltzmann.Molecule.MoleculeData
