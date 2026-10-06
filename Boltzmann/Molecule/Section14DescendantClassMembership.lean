module

public import Boltzmann.Molecule.Section14DescendantRootedMolecule

/-! # Definition 14.1: actual child interval and absence of initial links -/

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

/-- The actual completed child retains the full original layer interval. -/
theorem bounds_eq : (molecule source hWF child).layers.bounds = source.layers.bounds :=
  (actualRestriction source hWF child).bounds_eq.symm

/-- An original link-free tree produces an actual link-free child; the
completed prefix and component restriction create no initial links. -/
theorem linkCount_zero (noLinks : source.incidence.linkCount = 0) :
    (molecule source hWF child).incidence.linkCount = 0 := by
  rw [(actualRestriction source hWF child).linkCount_eq_card]
  apply Nat.eq_zero_of_le_zero
  have bound : ((originalPrefix source hWF child).initialLinksInternalToMoleculeComponents
      {rootComponent source hWF child}).card ≤ source.incidence.linkCount := by
    change ((originalPrefix source hWF child).initialLinksInternalToMoleculeComponents
      {rootComponent source hWF child}).card ≤ (originalPrefix source hWF child).incidence.linkCount
    simpa only [Identity.card] using Finset.card_le_univ
      ((originalPrefix source hWF child).initialLinksInternalToMoleculeComponents {rootComponent source hWF child})
  exact bound.trans_eq noLinks

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
