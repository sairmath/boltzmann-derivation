module

public import Boltzmann.Molecule.Cutting.OvSegmentBondPortCoordinates
public import Boltzmann.Molecule.Definition812OrderedPortIndex

/-!
# Ordered cut ports are the literal original bond-associated ports

Compose the explicit bond/side index map, the original bond enumeration,
and the original port-orientation equivalence. This identifies every ordered
port with a literal M.Port, retaining its side and actual atom identity.
The atom statement uses the incidence-derived original indexed endpoints.

Inherited-end ports are outside this bond-associated block; they are not
deleted or identified with these ports. Global output assembly and its
well-formedness remain separate from this exact source-port bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalPortBridge

open Definition812OrderedCut.Incidence Definition812OrderedCut.PortIndex

noncomputable section

variable {M : RawIncidence}

/-- Every ordered bond-associated port is exactly an original source port. -/
def orderedOriginalBondPortEquiv (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    OrderedPort (bondEdgesHighToLow segment).length ≃ OriginalBondPort segment :=
  (bondPortIndexEquiv (bondEdgesHighToLow segment).length).symm.trans
    ((Equiv.prodCongr (bondIndexEquiv segment) (Equiv.refl Side)).trans
      (originalBondPortEquiv hpath segment))

/-- The coordinate map reads the exact original port of the exact bond. -/
theorem orderedOriginalBondPortEquiv_apply_bond_side
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (index : Fin (bondEdgesHighToLow segment).length) (side : Side) :
    (orderedOriginalBondPortEquiv hpath segment
      (bondPortIndexEquiv (bondEdgesHighToLow segment).length (index, side))).val =
        hpath.bondOrientation.portOnSide (bondIndexEquiv segment index).val side := by
  simp only [orderedOriginalBondPortEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply]
  rfl

/-- Original source edge identity is unchanged at every ordered port. -/
theorem orderedOriginalBondPortEquiv_edge
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (index : Fin (bondEdgesHighToLow segment).length) (side : Side) :
    M.portEdge (orderedOriginalBondPortEquiv hpath segment
      (bondPortIndexEquiv (bondEdgesHighToLow segment).length (index, side))).val =
        (bondIndexEquiv segment index).val.val := by
  rw [orderedOriginalBondPortEquiv_apply_bond_side]
  exact hpath.bondOrientation.portEdge_portOnSide _ side

/-- The ordered local side is the original raw port side. -/
theorem orderedOriginalBondPortEquiv_side
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (port : OrderedPort (bondEdgesHighToLow segment).length) :
    M.portSide (orderedOriginalBondPortEquiv hpath segment port).val = port.val.2 := by
  obtain ⟨⟨index, side⟩, rfl⟩ :=
    (bondPortIndexEquiv (bondEdgesHighToLow segment).length).surjective port
  rw [orderedOriginalBondPortEquiv_apply_bond_side,
    hpath.bondOrientation.portSide_portOnSide, bondPortIndexEquiv_side]

/-- The ordered owner is the SAME original atom, as proved by joint
incidence order rather than any same-cardinality identification. -/
theorem orderedOriginalBondPortEquiv_atom
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (port : OrderedPort (bondEdgesHighToLow segment).length) :
    M.portAtom (orderedOriginalBondPortEquiv hpath segment port).val =
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms port.val.1).val := by
  obtain ⟨⟨index, side⟩, rfl⟩ :=
    (bondPortIndexEquiv (bondEdgesHighToLow segment).length).surjective port
  rw [orderedOriginalBondPortEquiv_apply_bond_side]
  cases side with
  | bottom =>
      exact parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
        hpath hacyclic segment hmax nonemptyAtoms index
  | top =>
      exact childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
        hpath hacyclic segment hmax nonemptyAtoms index

/-- The inverse also retains the actual original side label. -/
theorem orderedOriginalBondPortEquiv_symm_side
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
    (port : OriginalBondPort segment) :
    ((orderedOriginalBondPortEquiv hpath segment).symm port).val.2 =
      M.portSide port.val := by
  have identity := orderedOriginalBondPortEquiv_side hpath segment
    ((orderedOriginalBondPortEquiv hpath segment).symm port)
  simpa only [Equiv.apply_symm_apply] using identity.symm

/-- Reading the inverse ordered owner gives the actual source atom. -/
theorem orderedOriginalBondPortEquiv_symm_atom
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (port : OriginalBondPort segment) :
    (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
      ((orderedOriginalBondPortEquiv hpath segment).symm port).val.1).val =
        M.portAtom port.val := by
  have identity := orderedOriginalBondPortEquiv_atom hpath hacyclic segment hmax nonemptyAtoms
    ((orderedOriginalBondPortEquiv hpath segment).symm port)
  simpa only [Equiv.apply_symm_apply] using identity.symm

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalPortBridge
