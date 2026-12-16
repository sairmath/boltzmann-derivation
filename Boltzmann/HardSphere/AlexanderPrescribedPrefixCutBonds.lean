module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixOrder

/-!
# Literal top boundary of a parsed source prefix

A parsed atom subset is descendant-closed. Hence a retained parent of an
ambient bond forces its child to be retained. A bond crossing the prefix
boundary therefore retains exactly its child-side TOP port and omits its
parent-side BOTTOM port. This proves the side of the new free end and its
one-port carrier before taking a cardinality.

Only the ambient bond-orientation law is used besides the actual parse;
no acyclicity, layer-order or assumed prefix-boundary certificate is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}
  {labels : NormalizedLineLabeling data.incidence}
  {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}

/-- Each literal bond port is the canonical port on its actual local side. -/
theorem bondPort_eq_portOnSide (orientation : data.incidence.BondOrientationWellFormed)
    (bond : data.incidence.BondEdge) {port : data.incidence.Port}
    (incident : data.incidence.portEdge port = bond.1) :
    port = orientation.portOnSide bond (data.incidence.portSide port) := by
  have card : (data.incidence.portsOfEdgeOnSide bond.1 (data.incidence.portSide port)).card = 1 := by
    cases side : data.incidence.portSide port with
    | bottom => exact orientation.bottomPort_card bond.1 bond.2
    | top => exact orientation.topPort_card bond.1 bond.2
  exact (Finset.card_eq_one_iff_existsUnique.mp card).unique
    ((data.incidence.mem_portsOfEdgeOnSide _ _ _).mpr ⟨incident, rfl⟩)
    (orientation.portOnSide_mem bond _)

/-- A retained parent forces its actual bonded child to be retained. -/
theorem child_mem_of_parent_mem
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (bond : data.incidence.BondEdge) (parent : orientation.parentAtom bond ∈ completed) :
    orientation.childAtom bond ∈ completed :=
  parsed.descendant_mem parent
    (data.incidence.isDescendant_of_parent ⟨bond.1, orientation.parentVia_endpoints bond⟩)

/-- A crossing bond has exactly a retained child and an omitted parent. -/
theorem crossingBond_child_mem_parent_not_mem
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (bond : data.incidence.BondEdge)
    (crossing : BondCrossesAtomSubmolecule data completed bond.1) :
    orientation.childAtom bond ∈ completed ∧ orientation.parentAtom bond ∉ completed := by
  have parentOutside : orientation.parentAtom bond ∉ completed := by
    intro parentInside
    have childInside := child_mem_of_parent_mem parsed orientation bond parentInside
    obtain ⟨port, incident, outside⟩ := crossing.2.2
    have same := bondPort_eq_portOnSide orientation bond
      ((data.incidence.mem_portsOfEdge _ _).mp incident)
    apply outside
    rw [same]
    cases data.incidence.portSide port with
    | bottom => exact parentInside
    | top => exact childInside
  refine ⟨?_, parentOutside⟩
  obtain ⟨port, incident, inside⟩ := crossing.2.1
  have same := bondPort_eq_portOnSide orientation bond
    ((data.incidence.mem_portsOfEdge _ _).mp incident)
  rw [same] at inside
  cases side : data.incidence.portSide port with
  | bottom =>
      rw [side] at inside
      exact False.elim (parentOutside inside)
  | top =>
      rw [side] at inside
      exact inside

/-- A retained incidence of a crossing bond is literally its top-side
source port; no arbitrary one-port representative is chosen. -/
theorem crossingBond_retainedPort_eq_top
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (bond : data.incidence.BondEdge)
    (crossing : BondCrossesAtomSubmolecule data completed bond.1)
    {port : data.incidence.Port} (incident : data.incidence.portEdge port = bond.1)
    (inside : data.incidence.portAtom port ∈ completed) : port = orientation.portOnSide bond .top := by
  have endpoints := crossingBond_child_mem_parent_not_mem parsed orientation bond crossing
  have same := bondPort_eq_portOnSide orientation bond incident
  cases side : data.incidence.portSide port with
  | bottom =>
      rw [side] at same
      rw [same] at inside
      exact False.elim (endpoints.2 inside)
  | top => simpa only [side] using same

/-- The retained port carrier of a crossing bond is exactly the singleton
containing its original top port. In particular its orientation is fixed. -/
theorem crossingBond_retainedPorts_eq_singleton
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (bond : data.incidence.BondEdge)
    (crossing : BondCrossesAtomSubmolecule data completed bond.1) :
    (data.incidence.portsOfEdge bond.1).filter
        (fun port => data.incidence.portAtom port ∈ completed) =
      {orientation.portOnSide bond .top} := by
  ext port
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨incident, inside⟩
    exact crossingBond_retainedPort_eq_top parsed orientation bond crossing
      ((data.incidence.mem_portsOfEdge _ _).mp incident) inside
  · intro same
    subst port
    exact ⟨(data.incidence.mem_portsOfEdge _ _).mpr (orientation.portEdge_portOnSide bond .top),
      (crossingBond_child_mem_parent_not_mem parsed orientation bond crossing).1⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
