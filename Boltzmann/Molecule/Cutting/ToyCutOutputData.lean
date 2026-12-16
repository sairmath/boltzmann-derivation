module

public import Boltzmann.Molecule.Cutting.ToyCutOutputComponents

/-!
# Canonical standalone free and fixed cut outputs

Apply the existing complete-component restriction to the actual relined
whole cut. Its source certificate is the well-formed whole-cut data; the
output certificate is proved by the native restriction construction. The
three carrier equivalences below decode its names to the exact original
side atoms, ports and edge copies. Internal links are retained by that
construction. Cross-side links remain in the whole cut and are not asserted
to be the union of the standalone link carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (A : Finset M.Atom)
  (layers : LayerData (M.toyCutRaw A).toyCutReline)
  (links : InitialLinkData (M.toyCutRaw A).toyCutReline)

private abbrev cutSource : MoleculeData :=
  ⟨(M.toyCutRaw A).toyCutReline, layers, links⟩

variable (hcut : (cutSource M A layers links).WellFormed) (side : Bool)

/-- The native component restriction to one actual side of the whole cut. -/
def toyCutOutputData : MoleculeData :=
  componentRestrictionData (cutSource M A layers links) hcut
    (M.toyCutOutputComponents A side)

/-- The standalone output is well formed by the native restriction theorem. -/
theorem toyCutOutputData_wellFormed :
    (M.toyCutOutputData A layers links hcut side).WellFormed :=
  ComponentRestrictionConstruction.canonicalRestrictionWellFormed hcut _

/-- All native carrier, layer and internal-link maps form a genuine restriction. -/
def toyCutOutputRealization :
    ComponentRestrictionRealization (cutSource M A layers links)
      (M.toyCutOutputData A layers links hcut side) (M.toyCutOutputComponents A side) :=
  ComponentRestrictionConstruction.canonicalComponentRestrictionRealization hcut _

include hcut in
private theorem atom_selected (atom : M.Atom) :
    atom ∈ (cutSource M A layers links).atomsInMoleculeComponents
      (M.toyCutOutputComponents A side) ↔ decide (atom ∈ A) = side := by
  rw [MoleculeData.mem_atomsInMoleculeComponents_iff]
  exact M.toyCutOutput_atom_component_mem_iff A hcut.atomsHaveTwoBottomPorts side atom

private theorem port_selected (port : M.Port) :
    port ∈ (cutSource M A layers links).portsInMoleculeComponents
      (M.toyCutOutputComponents A side) ↔ decide (M.portAtom port ∈ A) = side := by
  rw [MoleculeData.mem_portsInMoleculeComponents_iff]
  exact M.toyCutOutput_port_component_mem_iff A side port

private theorem edge_selected (edge : (M.toyCutRaw A).toyCutReline.Edge) :
    edge ∈ (cutSource M A layers links).edgesInMoleculeComponents
      (M.toyCutOutputComponents A side) ↔ (M.toyCutEdgeEquiv A edge).1.2 = side := by
  rw [MoleculeData.mem_edgesInMoleculeComponents_iff]
  exact M.toyCutOutput_component_mem_iff A side edge

/-- Decode an output atom to precisely its original atom on this cut side. -/
def toyCutOutputAtomEquiv :
    (M.toyCutOutputData A layers links hcut side).incidence.Atom ≃
      {atom : M.Atom // decide (atom ∈ A) = side} :=
  (componentRestrictionAtomNaming (cutSource M A layers links)
    (M.toyCutOutputComponents A side)).symm.trans
      (Equiv.subtypeEquivRight (atom_selected M A layers links hcut side))

/-- Decode an output port to precisely its original port on this cut side. -/
def toyCutOutputPortEquiv :
    (M.toyCutOutputData A layers links hcut side).incidence.Port ≃
      {port : M.Port // decide (M.portAtom port ∈ A) = side} :=
  (componentRestrictionPortNaming (cutSource M A layers links)
    (M.toyCutOutputComponents A side)).symm.trans
      (Equiv.subtypeEquivRight (port_selected M A layers links side))

/-- Decode an output edge to its actual whole-cut copy with the specified side. -/
def toyCutOutputEdgeEquiv :
    (M.toyCutOutputData A layers links hcut side).incidence.Edge ≃
      {edge : (M.toyCutRaw A).toyCutReline.Edge //
        (M.toyCutEdgeEquiv A edge).1.2 = side} :=
  (componentRestrictionEdgeNaming (cutSource M A layers links)
    (M.toyCutOutputComponents A side)).symm.trans
      (Equiv.subtypeEquivRight (edge_selected M A layers links side))

/-- Decoding preserves original atom kinds. -/
@[simp] theorem toyCutOutput_atomKind
    (atom : (M.toyCutOutputData A layers links hcut side).incidence.Atom) :
    (M.toyCutOutputData A layers links hcut side).incidence.atomKind atom =
      M.atomKind (M.toyCutOutputAtomEquiv A layers links hcut side atom).1 := rfl

/-- Decoding preserves the actual cut copy's complete edge form. -/
@[simp] theorem toyCutOutput_edgeForm
    (edge : (M.toyCutOutputData A layers links hcut side).incidence.Edge) :
    (M.toyCutOutputData A layers links hcut side).incidence.edgeForm edge =
      (M.toyCutRaw A).edgeForm
        (M.toyCutOutputEdgeEquiv A layers links hcut side edge).1 := rfl

/-- Actual output incidences decode to their original atom, side, and edge copy. -/
theorem toyCutOutput_port_incidence
    (port : (M.toyCutOutputData A layers links hcut side).incidence.Port) :
    (M.toyCutOutputAtomEquiv A layers links hcut side
      ((M.toyCutOutputData A layers links hcut side).incidence.portAtom port)).1 =
        M.portAtom (M.toyCutOutputPortEquiv A layers links hcut side port).1 ∧
    (M.toyCutOutputData A layers links hcut side).incidence.portSide port =
        M.portSide (M.toyCutOutputPortEquiv A layers links hcut side port).1 ∧
    (M.toyCutOutputEdgeEquiv A layers links hcut side
      ((M.toyCutOutputData A layers links hcut side).incidence.portEdge port)).1 =
        (M.toyCutRaw A).portEdge
          (M.toyCutOutputPortEquiv A layers links hcut side port).1 := by
  constructor
  · change ((componentRestrictionAtomNaming (cutSource M A layers links)
      (M.toyCutOutputComponents A side)).symm
        ((componentRestrictionAtomNaming (cutSource M A layers links)
          (M.toyCutOutputComponents A side)) _)).1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  constructor
  · rfl
  · change ((componentRestrictionEdgeNaming (cutSource M A layers links)
      (M.toyCutOutputComponents A side)).symm
        ((componentRestrictionEdgeNaming (cutSource M A layers links)
          (M.toyCutOutputComponents A side)) _)).1 = _
    rw [Equiv.symm_apply_apply]
    rfl

end

end Boltzmann.Molecule.RawIncidence
