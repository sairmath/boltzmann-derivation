module

public import Boltzmann.Molecule.LayerCutRawIncidence

/-!
# Actual raw arity for the finitely named temporal-layer incidence

The two explicit restricted port equivalences below transport COMPLETE
raw edge fibers and COMPLETE raw atom-side fibers to their existing
literal counterparts. Pointwise CYCLE-226 arities then establish the five
actual RawIncidence.ArityWellFormed clauses. Edge-form identification uses
the existing exact naming theorem, including both free and fixed ends.

The supplied initial-link count remains arbitrary. No link endpoints,
line-end certificate, oriented path, layer assignment, parent acyclicity,
or complete target molecule well-formedness is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The complete raw port fiber of a named edge equals its complete
literal layer-port fiber, through the actual inverse port naming. -/
def layerCutRawEdgePortFiberEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) :
    {port : (data.layerCutRawIncidence h layer linkCount).Port //
      port ∈ (data.layerCutRawIncidence h layer linkCount).portsOfEdge
        (data.layerCutEdgeEquivIdentity layer edge)} ≃
      {port : data.LayerPort layer // data.layerPortCutEdge layer port = edge} := by
  refine Equiv.subtypeEquiv (data.layerCutPortEquivIdentity layer).symm ?_
  intro port
  rw [RawIncidence.mem_portsOfEdge]
  change data.layerCutEdgeEquivIdentity layer
      (data.layerPortCutEdge layer ((data.layerCutPortEquivIdentity layer).symm port)) =
        data.layerCutEdgeEquivIdentity layer edge ↔ _
  constructor
  · intro sameEdge
    exact (data.layerCutEdgeEquivIdentity layer).injective sameEdge
  · exact congrArg (data.layerCutEdgeEquivIdentity layer)

/-- The fiber equivalence uses precisely the previously fixed port decoder. -/
@[simp] theorem layerCutRawEdgePortFiberEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer)
    (port : {port : (data.layerCutRawIncidence h layer linkCount).Port //
      port ∈ (data.layerCutRawIncidence h layer linkCount).portsOfEdge
        (data.layerCutEdgeEquivIdentity layer edge)}) :
    (data.layerCutRawEdgePortFiberEquiv h layer linkCount edge port).1 =
      (data.layerCutPortEquivIdentity layer).symm port.1 := rfl

/-- The actual raw edge count is transported only after proving the full fiber equivalence. -/
theorem layerCutRawIncidence_portsOfEdge_card_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) :
    ((data.layerCutRawIncidence h layer linkCount).portsOfEdge
      (data.layerCutEdgeEquivIdentity layer edge)).card =
      Fintype.card {port : data.LayerPort layer // data.layerPortCutEdge layer port = edge} := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (data.layerCutRawEdgePortFiberEquiv h layer linkCount edge)

/-- Complete atom-side raw port fibers are identified by the same exact
port decoder and the actual atom naming, with the original side unchanged. -/
def layerCutRawAtomSidePortFiberEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) (side : Side) :
    {port : (data.layerCutRawIncidence h layer linkCount).Port //
      port ∈ (data.layerCutRawIncidence h layer linkCount).portsAtAtomOnSide
        (data.layerCutAtomEquivIdentity layer atom) side} ≃
      {port : data.LayerPort layer // data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = side} := by
  refine Equiv.subtypeEquiv (data.layerCutPortEquivIdentity layer).symm ?_
  intro port
  rw [RawIncidence.mem_portsAtAtomOnSide]
  change (data.layerCutAtomEquivIdentity layer
      (data.layerPortAtom layer ((data.layerCutPortEquivIdentity layer).symm port)) =
        data.layerCutAtomEquivIdentity layer atom ∧
      data.incidence.portSide ((data.layerCutPortEquivIdentity layer).symm port).1 = side) ↔ _
  constructor
  · rintro ⟨sameAtom, sameSide⟩
    exact ⟨(data.layerCutAtomEquivIdentity layer).injective sameAtom, sameSide⟩
  · rintro ⟨sameAtom, sameSide⟩
    exact ⟨congrArg (data.layerCutAtomEquivIdentity layer) sameAtom, sameSide⟩

/-- The side-resolved fiber equivalence uses the identical complete raw port decoder. -/
@[simp] theorem layerCutRawAtomSidePortFiberEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) (side : Side)
    (port : {port : (data.layerCutRawIncidence h layer linkCount).Port //
      port ∈ (data.layerCutRawIncidence h layer linkCount).portsAtAtomOnSide
        (data.layerCutAtomEquivIdentity layer atom) side}) :
    (data.layerCutRawAtomSidePortFiberEquiv h layer linkCount atom side port).1 =
      (data.layerCutPortEquivIdentity layer).symm port.1 := rfl

/-- Raw atom-side cardinality agrees with its already exact literal fiber. -/
theorem layerCutRawIncidence_portsAtAtomOnSide_card_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atom : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) (side : Side) :
    ((data.layerCutRawIncidence h layer linkCount).portsAtAtomOnSide
      (data.layerCutAtomEquivIdentity layer atom) side).card =
      Fintype.card {port : data.LayerPort layer // data.layerPortAtom layer port = atom ∧
        data.incidence.portSide port.1 = side} := by
  simpa only [Fintype.card_coe] using Fintype.card_congr
    (data.layerCutRawAtomSidePortFiberEquiv h layer linkCount atom side)

/-- Every actual raw bond has exactly two ports. -/
theorem layerCutRawIncidence_bondsHaveTwoPorts (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).BondsHaveTwoPorts := by
  intro rawEdge bond
  obtain ⟨edge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective rawEdge
  rw [data.layerCutRawIncidence_edgeForm_naming] at bond
  rw [data.layerCutRawIncidence_portsOfEdge_card_naming]
  exact data.layerCutPortFiber_card_of_bond h layer edge bond

/-- Every actual free or fixed raw nonempty end has exactly one port. -/
theorem layerCutRawIncidence_nonemptyEndsHaveOnePort (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).NonemptyEndsHaveOnePort := by
  intro rawEdge status nonempty
  obtain ⟨edge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective rawEdge
  rw [data.layerCutRawIncidence_edgeForm_naming] at nonempty
  rw [data.layerCutRawIncidence_portsOfEdge_card_naming]
  exact data.layerCutPortFiber_card_of_nonemptyEnd h layer edge status nonempty

/-- Every actual raw empty end has no atomic port. -/
theorem layerCutRawIncidence_emptyEndsHaveNoPorts (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).EmptyEndsHaveNoPorts := by
  intro rawEdge empty
  obtain ⟨edge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective rawEdge
  rw [data.layerCutRawIncidence_edgeForm_naming] at empty
  rw [data.layerCutRawIncidence_portsOfEdge_card_naming]
  exact data.layerCutPortFiber_card_of_emptyEnd h layer edge empty

/-- Each actual raw atom retains its two original top-side ports. -/
theorem layerCutRawIncidence_atomsHaveTwoTopPorts (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).AtomsHaveTwoTopPorts := by
  intro rawAtom
  obtain ⟨atom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective rawAtom
  change ((data.layerCutRawIncidence h layer linkCount).portsAtAtomOnSide
    (data.layerCutAtomEquivIdentity layer atom) .top).card = 2
  rw [data.layerCutRawIncidence_portsAtAtomOnSide_card_naming]
  exact data.card_layerPortAtomTopFiber h layer atom

/-- Each actual raw atom retains its two original bottom-side ports. -/
theorem layerCutRawIncidence_atomsHaveTwoBottomPorts (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).AtomsHaveTwoBottomPorts := by
  intro rawAtom
  obtain ⟨atom, rfl⟩ := (data.layerCutAtomEquivIdentity layer).surjective rawAtom
  change ((data.layerCutRawIncidence h layer linkCount).portsAtAtomOnSide
    (data.layerCutAtomEquivIdentity layer atom) .bottom).card = 2
  rw [data.layerCutRawIncidence_portsAtAtomOnSide_card_naming]
  exact data.card_layerPortAtomBottomFiber h layer atom

/-- All five actual RawIncidence arity clauses hold, without a target
path, target layer assignment, or full target well-formedness assumption. -/
theorem layerCutRawIncidence_arityWellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).ArityWellFormed :=
  ⟨data.layerCutRawIncidence_bondsHaveTwoPorts h layer linkCount,
    data.layerCutRawIncidence_nonemptyEndsHaveOnePort h layer linkCount,
    data.layerCutRawIncidence_emptyEndsHaveNoPorts h layer linkCount,
    data.layerCutRawIncidence_atomsHaveTwoTopPorts h layer linkCount,
    data.layerCutRawIncidence_atomsHaveTwoBottomPorts h layer linkCount⟩

end

end Boltzmann.Molecule.MoleculeData
