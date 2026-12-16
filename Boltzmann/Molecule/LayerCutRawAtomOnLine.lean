module

public import Boltzmann.Molecule.LayerCutRawRelations

/-!
# Exact atom-on-line incidence in the named temporal layer

Complete atomic port witnesses are carried in both directions through the
fixed finite port equivalence. Atom and actual line-owner equality are
reflected by their fixed naming equivalences. The port-edge naming always
uses its retained original edge, never the synthetic empty branch.

No target line-path certificate, target atom-coverage assertion, target
well-formedness, or choice of the arbitrary initial-link count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Named atom-on-line incidence is exactly original atom-on-line incidence,
with a genuine original port retained in each direction. -/
theorem layerCutRawIncidence_atomOnLine_naming_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (line : data.ExactLayerLine layer) :
    (data.layerCutRawIncidence h layer linkCount).AtomOnLine
        (data.layerCutAtomEquivIdentity layer atom)
        (data.layerCutLineEquivIdentity layer line) ↔
      data.incidence.AtomOnLine atom.1 line.1 := by
  rw [RawIncidence.atomOnLine_iff, RawIncidence.atomOnLine_iff]
  constructor
  · rintro ⟨rawPort, atomEq, ownerEq⟩
    obtain ⟨port, rfl⟩ := (data.layerCutPortEquivIdentity layer).surjective rawPort
    rw [data.layerCutRawIncidence_portAtom_naming] at atomEq
    rw [data.layerCutRawIncidence_portEdge_naming,
      data.layerCutRawIncidence_lineOfEdge_naming] at ownerEq
    exact ⟨port.1,
      congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).injective atomEq),
      congrArg Subtype.val ((data.layerCutLineEquivIdentity layer).injective ownerEq)⟩
  · rintro ⟨port, atomEq, ownerEq⟩
    have retained : data.layers.atomLayer (data.incidence.portAtom port) = layer := by
      rw [atomEq]
      exact (data.layers.mem_atomsAt layer atom.1).mp atom.2
    let layerPort : data.LayerPort layer := ⟨port, retained⟩
    refine ⟨data.layerCutPortEquivIdentity layer layerPort, ?_, ?_⟩
    · rw [data.layerCutRawIncidence_portAtom_naming]
      apply congrArg (data.layerCutAtomEquivIdentity layer)
      exact Subtype.ext atomEq
    · rw [data.layerCutRawIncidence_portEdge_naming,
        data.layerCutRawIncidence_lineOfEdge_naming]
      apply congrArg (data.layerCutLineEquivIdentity layer)
      exact Subtype.ext ownerEq

end Boltzmann.Molecule.MoleculeData
