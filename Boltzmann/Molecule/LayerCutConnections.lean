module

public import Boltzmann.Molecule.LayerCutAtomComponents

/-!
# Exact Definition-3.19 intersections and connections in the temporal cut

The complete actual atom map preserves and reflects original AtomOnLine
incidence. The real atom-induced component equivalence then transports
line intersection, connection via the selected layer, and intersection
with a specified component. Every direction retains its actual atom and
port incidence witnesses; an isolated empty line remains nonintersecting.
No reflexive line-component identity substitutes for an atom intersection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Actual atom-set intersection is preserved exactly, including the
absence of any intersection witness for an induced empty line. -/
theorem layerCutLineIntersectsAtomSet_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (line : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).incidence.LineIntersectsAtomSet
        ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer))
        (data.layerCutLineEquivIdentity layer line) ↔
      data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line.1 := by
  constructor
  · rintro ⟨atom, _, onLine⟩
    obtain ⟨original, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective atom
    exact ⟨original.1, original.2,
      (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) original line).mp onLine⟩
  · rintro ⟨atom, member, onLine⟩
    let targetAtom := data.layerCutLayerAtomEquiv h layer ⟨atom, member⟩
    exact ⟨targetAtom.1, targetAtom.2,
      (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) ⟨atom, member⟩ line).mpr onLine⟩

/-- Both lines must actually meet the same atom-induced component;
the complete cut connection is equivalent to the original layer connection. -/
theorem layerCutLinesConnectedVia_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).incidence.LinesConnectedVia
        ((data.layerCutMoleculeData h layer).layers.atomsAt (data.layerCutSoleLayer layer))
        (data.layerCutLineEquivIdentity layer first)
        (data.layerCutLineEquivIdentity layer second) ↔
      data.incidence.LinesConnectedVia (data.layers.atomsAt layer) first.1 second.1 := by
  constructor
  · rintro ⟨firstAtom, secondAtom, firstMember, secondMember,
      firstOnLine, secondOnLine, connected⟩
    let sourceFirst := (data.layerCutLayerAtomEquiv h layer).symm
      ⟨firstAtom, firstMember⟩
    let sourceSecond := (data.layerCutLayerAtomEquiv h layer).symm
      ⟨secondAtom, secondMember⟩
    have firstName : data.layerCutAtomEquivIdentity layer sourceFirst = firstAtom :=
      congrArg Subtype.val ((data.layerCutLayerAtomEquiv h layer).apply_symm_apply
        ⟨firstAtom, firstMember⟩)
    have secondName : data.layerCutAtomEquivIdentity layer sourceSecond = secondAtom :=
      congrArg Subtype.val ((data.layerCutLayerAtomEquiv h layer).apply_symm_apply
        ⟨secondAtom, secondMember⟩)
    refine ⟨sourceFirst.1, sourceSecond.1, sourceFirst.2, sourceSecond.2, ?_, ?_, ?_⟩
    · apply (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) sourceFirst first).mp
      rwa [firstName]
    · apply (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) sourceSecond second).mp
      rwa [secondName]
    · exact data.layerCutSameBondComponentWithin_ofCut h layer _ _ connected
  · rintro ⟨firstAtom, secondAtom, firstMember, secondMember,
      firstOnLine, secondOnLine, connected⟩
    let targetFirst := data.layerCutLayerAtomEquiv h layer ⟨firstAtom, firstMember⟩
    let targetSecond := data.layerCutLayerAtomEquiv h layer ⟨secondAtom, secondMember⟩
    refine ⟨targetFirst.1, targetSecond.1, targetFirst.2, targetSecond.2, ?_, ?_, ?_⟩
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) ⟨firstAtom, firstMember⟩ first).mpr firstOnLine
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) ⟨secondAtom, secondMember⟩ second).mpr secondOnLine
    · exact data.layerCutSameBondComponentWithin_toCut h layer _ _ connected

/-- Intersection with one specified atom-bond component is transported
through its actual quotient equivalence and an actual incident atom. -/
theorem layerCutLineMeetsLayerComponent_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) (line : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).LineMeetsLayerComponent
        (data.layerCutSoleLayer layer)
        (data.layerCutLayerComponentEquiv h layer component)
        (data.layerCutLineEquivIdentity layer line) ↔
      data.LineMeetsLayerComponent layer component line.1 := by
  constructor
  · rintro ⟨atom, ⟨member, componentEq⟩, onLine⟩
    let original := (data.layerCutLayerAtomEquiv h layer).symm ⟨atom, member⟩
    have atomName : data.layerCutLayerAtomEquiv h layer original = ⟨atom, member⟩ :=
      (data.layerCutLayerAtomEquiv h layer).apply_symm_apply _
    refine ⟨original.1, ⟨original.2, ?_⟩, ?_⟩
    · apply (data.layerCutLayerComponentEquiv h layer).injective
      rw [layerCutLayerComponentEquiv_atomBondComponent, atomName]
      exact componentEq
    · apply (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) original line).mp
      have atomNameVal : data.layerCutAtomEquivIdentity layer original = atom :=
        congrArg Subtype.val atomName
      rwa [atomNameVal]
  · rintro ⟨atom, ⟨member, componentEq⟩, onLine⟩
    let targetAtom := data.layerCutLayerAtomEquiv h layer ⟨atom, member⟩
    refine ⟨targetAtom.1, ⟨targetAtom.2, ?_⟩, ?_⟩
    · exact congrArg (data.layerCutLayerComponentEquiv h layer) componentEq
    · exact (data.layerCutRawIncidence_atomOnLine_naming_iff h layer
        (data.layerCutInitialLinkCount layer) ⟨atom, member⟩ line).mpr onLine

end Boltzmann.Molecule.MoleculeData
