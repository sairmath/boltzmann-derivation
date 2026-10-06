module

public import Boltzmann.Molecule.Section14DescendantIncidenceCoordinates

/-! # Proposition 14.4: actual independent child layer data -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)

private theorem descendantClosed {ancestor descendant : source.incidence.Atom}
    (member : ancestor ∈ source.incidence.descendantsOf child)
    (below : source.incidence.IsDescendant descendant ancestor) :
    descendant ∈ source.incidence.descendantsOf child :=
  (source.incidence.mem_descendantsOf child descendant).mpr
    (RawIncidence.IsDescendant.trans source.incidence below
      ((source.incidence.mem_descendantsOf child ancestor).mp member))

private abbrev originalPrefix := source.allLineAtomPrefixOriginalBoundsMolecule hWF
  (source.incidence.descendantsOf child) (descendantClosed source child)

private theorem originalPrefixWF : (originalPrefix source hWF child).WellFormed :=
  source.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF
    (source.incidence.descendantsOf child) (descendantClosed source child)

private def rootComponent : (originalPrefix source hWF child).incidence.MoleculeComponent :=
  let P := originalPrefix source hWF child
  let root := source.allLineAtomPrefixAtomEquivIdentity (source.incidence.descendantsOf child)
    ⟨child, source.incidence.self_mem_descendantsOf child⟩
  P.incidence.moleculeComponentOfEdge
    (P.incidence.portEdge (P.incidence.bottomPortPair
      (originalPrefixWF source hWF child).atomsHaveTwoBottomPorts root).first)

private def actualRestriction : ComponentRestrictionRealization
    (originalPrefix source hWF child) (molecule source hWF child) {rootComponent source hWF child} :=
  ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    (originalPrefixWF source hWF child) {rootComponent source hWF child}

/-- Each actual descendant atom retains its literal original numerical
layer. The original prefix and actual component restriction both supply
the layer transport, rather than assuming a first-layer child. -/
theorem atomLayerValue (atom : RetainedSubmoleculeAtom source (source.incidence.descendantsOf child)) :
    ((molecule source hWF child).layers.atomLayer (atomEquiv source hWF child atom)).val =
      (source.layers.atomLayer atom.val).val := by
  let R := actualRestriction source hWF child
  have reader : (R.atomEquiv.symm (atomEquiv source hWF child atom)).val =
      source.allLineAtomPrefixAtomEquivIdentity (source.incidence.descendantsOf child) atom := by
    change (R.atomEquiv.symm (R.atomEquiv _)).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  have layers := R.atomLayer_map (R.atomEquiv.symm (atomEquiv source hWF child atom))
  rw [Equiv.apply_symm_apply] at layers
  have numeric := congrArg (fun layer => layer.val) layers
  change ((molecule source hWF child).layers.atomLayer (atomEquiv source hWF child atom)).val =
    ((originalPrefix source hWF child).layers.atomLayer (R.atomEquiv.symm (atomEquiv source hWF child atom)).val).val at numeric
  rw [reader] at numeric
  exact numeric.trans (congrArg (fun layer => layer.val)
    (source.allLineAtomPrefixOriginalBoundsLayerData_atomLayer_naming (source.incidence.descendantsOf child) atom))

/-- An actual child of an original first-layer tree is itself a first-layer
tree in its independently constructed layer data. -/
theorem singleLayer (original : ∀ atom : source.incidence.Atom, (source.layers.atomLayer atom).val = 1) :
    ∀ atom : (molecule source hWF child).incidence.Atom,
      ((molecule source hWF child).layers.atomLayer atom).val = 1 := by
  intro atom
  obtain ⟨retained, rfl⟩ := (atomEquiv source hWF child).surjective atom
  exact (atomLayerValue source hWF child retained).trans (original retained.val)

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
