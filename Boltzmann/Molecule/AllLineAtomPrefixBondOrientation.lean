module

public import Boltzmann.Molecule.AllLineAtomPrefixParentAcyclic

/-!
# Actual oriented bonds of the all-line raw atom prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(1b)--(2) and
Definition 8.1(3), printed pages 25--26 and 67--68. Each actual target
bond decodes to an INTERNAL original bond. Therefore every original port
on that bond is retained, including its original side. The entire target
side-port fiber is explicitly equivalent to the original side-port fiber.

Original bond orientation then gives exactly one target port on EACH
side. This is not inferred from total two-port arity. The synthetic empty
edges on the remaining original lines cannot be bonds. The construction
requires no descendant closure, target path or target well-formedness.
No layer, initial-link endpoint, full molecule, history oracle or physical
trajectory is assigned by this raw orientation result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- On an actual internal original bond, naming preserves the COMPLETE
port fiber on each original side, not merely its cardinality. -/
def allLineAtomPrefixInternalBondSidePortEquiv (data : MoleculeData)
    (selected : AtomSubmolecule data) (edge : RetainedSubmoleculeEdge data selected)
    (internal : BondInternalToAtomSubmolecule data selected edge.1) (side : Side) :
    {port : (data.allLineAtomPrefixRawIncidence selected).Port //
      port ∈ (data.allLineAtomPrefixRawIncidence selected).portsOfEdgeOnSide
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)) side} ≃
      {port : data.incidence.Port // port ∈ data.incidence.portsOfEdgeOnSide edge.1 side} := by
  let decoded :
      {port : (data.allLineAtomPrefixRawIncidence selected).Port //
        port ∈ (data.allLineAtomPrefixRawIncidence selected).portsOfEdgeOnSide
          (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)) side} ≃
        {port : RetainedSubmoleculePort data selected //
          port.edge = edge ∧ data.incidence.portSide port.1 = side} := by
    refine Equiv.subtypeEquiv (data.allLineAtomPrefixPortEquivIdentity selected).symm ?_
    intro port
    rw [RawIncidence.mem_portsOfEdgeOnSide]
    change (data.allLineAtomPrefixEdgeEquivIdentity selected
        (.inl ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).edge) =
          data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge) ∧
        data.incidence.portSide ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).1 =
          side) ↔ _
    constructor
    · rintro ⟨sameEdge, sameSide⟩
      exact ⟨Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective sameEdge),
        sameSide⟩
    · rintro ⟨sameEdge, sameSide⟩
      exact ⟨congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected)
        (congrArg Sum.inl sameEdge), sameSide⟩
  refine decoded.trans
    { toFun := fun port ↦ ⟨port.1.1,
        (data.incidence.mem_portsOfEdgeOnSide edge.1 side port.1.1).mpr
          ⟨congrArg Subtype.val port.2.1, port.2.2⟩⟩
      invFun := fun port ↦ by
        have original := (data.incidence.mem_portsOfEdgeOnSide edge.1 side port.1).mp port.2
        have retained := internal.2 port.1
          ((data.incidence.mem_portsOfEdge edge.1 port.1).mpr original.1)
        exact ⟨⟨port.1, retained⟩, Subtype.ext original.1, original.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Every actual target bond has exactly one port on each specified side,
derived through its exact original internal-bond side-port equivalence. -/
theorem allLineAtomPrefixRawIncidence_portsOfEdgeOnSide_card_of_bond
    (data : MoleculeData) (selected : AtomSubmolecule data)
    (orientation : data.incidence.BondOrientationWellFormed)
    (edge : (data.allLineAtomPrefixRawIncidence selected).Edge)
    (bond : (data.allLineAtomPrefixRawIncidence selected).edgeForm edge = .bond)
    (side : Side) :
    ((data.allLineAtomPrefixRawIncidence selected).portsOfEdgeOnSide edge side).card = 1 := by
  obtain ⟨retained, decode, internal⟩ :=
    data.allLineAtomPrefixRawIncidence_bond_decode selected edge bond
  have naming : edge = data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained) := by
    exact ((congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected) decode).symm.trans
      ((data.allLineAtomPrefixEdgeEquivIdentity selected).apply_symm_apply edge)).symm
  rw [naming]
  calc
    _ = (data.incidence.portsOfEdgeOnSide retained.1 side).card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr
        (data.allLineAtomPrefixInternalBondSidePortEquiv selected retained internal side)
    _ = 1 := by
      cases side with
      | bottom => exact orientation.bottomPort_card retained.1 internal.1
      | top => exact orientation.topPort_card retained.1 internal.1

/-- The actual raw target has the two separate original bond-orientation
clauses, without assuming any target path or deriving sides from valence. -/
theorem allLineAtomPrefixRawIncidence_bondOrientationWellFormed
    (data : MoleculeData) (selected : AtomSubmolecule data)
    (orientation : data.incidence.BondOrientationWellFormed) :
    (data.allLineAtomPrefixRawIncidence selected).BondOrientationWellFormed where
  bottomPort_card edge bond :=
    data.allLineAtomPrefixRawIncidence_portsOfEdgeOnSide_card_of_bond
      selected orientation edge bond .bottom
  topPort_card edge bond :=
    data.allLineAtomPrefixRawIncidence_portsOfEdgeOnSide_card_of_bond
      selected orientation edge bond .top

end

end Boltzmann.Molecule.MoleculeData
