module

public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Actual four-port presentations of physical collision-word atoms

Locked source: arXiv:2408.07818v3, Definition 3.1(1a), (5), printed
pages 25--26, and Definition 7.3. At each original list position the two
participant slots give the two literal bottom ports and the two literal top
ports. Their serial pairing is the SAME physical participant, not a pairing
chosen from a previously assumed particle-line path.

This module constructs the actual Definition73AtomBranchPresentation and
proves both atom-side arities. It also proves distinct incident edge identities
on each side from distinct physical owners. It does not prove bond/end
arities, line paths, acyclicity, layers, trajectory realization or reduction.
Repeated physical pairs retain their separate original event identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- The complete side fiber is the two SAME-event, original-slot ports. -/
theorem physicalCollisionWordRawIncidence_portsAtAtomOnSide_eq_pair
    (event : Fin word.length) (side : Side) :
    (physicalCollisionWordRawIncidence word).portsAtAtomOnSide
        (physicalCollisionWordAtomEquivIdentity word event) side =
      {physicalCollisionWordPortEquivIdentity word (event, false, side),
        physicalCollisionWordPortEquivIdentity word (event, true, side)} := by
  ext port
  obtain ⟨⟨actualEvent, slot, actualSide⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity word).surjective port
  constructor
  · intro member
    obtain ⟨eventEq, sideEq⟩ :=
      (physicalCollisionWordRawIncidence_port_mem_atSide_iff word
        (actualEvent, slot, actualSide) event side).mp member
    dsimp only at eventEq sideEq
    subst actualEvent
    subst actualSide
    cases slot with
    | false => exact Finset.mem_insert_self _ _
    | true => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro member
    rcases Finset.mem_insert.mp member with first | second
    · rw [first]
      exact (physicalCollisionWordRawIncidence_port_mem_atSide_iff word
        (event, false, side) event side).mpr ⟨rfl, rfl⟩
    · rw [Finset.mem_singleton.mp second]
      exact (physicalCollisionWordRawIncidence_port_mem_atSide_iff word
        (event, true, side) event side).mpr ⟨rfl, rfl⟩

/-- Different participant slots have distinct physical owners, even across sides. -/
theorem physicalCollisionWordRawIncidence_port_owners_distinct
    (event : Fin word.length) (firstSide secondSide : Side) :
    (physicalCollisionWordRawIncidence word).lineOfEdge
        ((physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word (event, false, firstSide))) ≠
      (physicalCollisionWordRawIncidence word).lineOfEdge
        ((physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word (event, true, secondSide))) := by
  rw [physicalCollisionWordRawIncidence_port_owner,
    physicalCollisionWordRawIncidence_port_owner]
  exact fun same => physicalCollisionWordParticipant_distinct word event
    ((physicalCollisionWordLineEquivIdentity word).injective same)

/-- The two participant incidences cannot collapse to one edge identity. -/
theorem physicalCollisionWordRawIncidence_portEdges_distinct
    (event : Fin word.length) (firstSide secondSide : Side) :
    (physicalCollisionWordRawIncidence word).portEdge
        (physicalCollisionWordPortEquivIdentity word (event, false, firstSide)) ≠
      (physicalCollisionWordRawIncidence word).portEdge
        (physicalCollisionWordPortEquivIdentity word (event, true, secondSide)) := by
  intro same
  exact physicalCollisionWordRawIncidence_port_owners_distinct word event firstSide secondSide
    (congrArg (physicalCollisionWordRawIncidence word).lineOfEdge same)

/-- In particular the two raw ports on each side are distinct. -/
theorem physicalCollisionWordRawIncidence_ports_distinct
    (event : Fin word.length) (side : Side) :
    physicalCollisionWordPortEquivIdentity word (event, false, side) ≠
      physicalCollisionWordPortEquivIdentity word (event, true, side) := by
  intro same
  exact physicalCollisionWordRawIncidence_portEdges_distinct word event side side
    (congrArg (physicalCollisionWordRawIncidence word).portEdge same)

/-- Same-event, SAME-slot bottom/top ports form the exact intrinsic serial pair. -/
theorem physicalCollisionWordRawIncidence_serialPair
    (event : Fin word.length) (slot : Bool) :
    (physicalCollisionWordRawIncidence word).Definition73SerialPairAt
      (physicalCollisionWordAtomEquivIdentity word event)
      (physicalCollisionWordPortEquivIdentity word (event, slot, .bottom))
      (physicalCollisionWordPortEquivIdentity word (event, slot, .top)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (physicalCollisionWordRawIncidence_port_mem_atSide_iff word
      (event, slot, .bottom) event .bottom).mpr ⟨rfl, rfl⟩
  · exact (physicalCollisionWordRawIncidence_port_mem_atSide_iff word
      (event, slot, .top) event .top).mpr ⟨rfl, rfl⟩
  · rw [physicalCollisionWordRawIncidence_port_owner,
      physicalCollisionWordRawIncidence_port_owner]

/-- The literal four-port presentation is constructed BEFORE any path certificate. -/
def physicalCollisionWordAtomBranchPresentation (event : Fin word.length) :
    (physicalCollisionWordRawIncidence word).Definition73AtomBranchPresentation
      (physicalCollisionWordAtomEquivIdentity word event) where
  bottomFirst := physicalCollisionWordPortEquivIdentity word (event, false, .bottom)
  bottomSecond := physicalCollisionWordPortEquivIdentity word (event, true, .bottom)
  topFirst := physicalCollisionWordPortEquivIdentity word (event, false, .top)
  topSecond := physicalCollisionWordPortEquivIdentity word (event, true, .top)
  bottomFirst_mem := (physicalCollisionWordRawIncidence_serialPair word event false).1
  bottomSecond_mem := (physicalCollisionWordRawIncidence_serialPair word event true).1
  topFirst_mem := (physicalCollisionWordRawIncidence_serialPair word event false).2.1
  topSecond_mem := (physicalCollisionWordRawIncidence_serialPair word event true).2.1
  bottomFirst_ne_second := physicalCollisionWordRawIncidence_ports_distinct word event .bottom
  topFirst_ne_second := physicalCollisionWordRawIncidence_ports_distinct word event .top
  first_serial := physicalCollisionWordRawIncidence_serialPair word event false
  second_serial := physicalCollisionWordRawIncidence_serialPair word event true
  bottom_exhaustive := by
    intro port member
    change port ∈ (physicalCollisionWordRawIncidence word).portsAtAtomOnSide
      (physicalCollisionWordAtomEquivIdentity word event) .bottom at member
    rw [physicalCollisionWordRawIncidence_portsAtAtomOnSide_eq_pair] at member
    exact Finset.mem_insert.mp member |>.imp_right Finset.mem_singleton.mp
  top_exhaustive := by
    intro port member
    change port ∈ (physicalCollisionWordRawIncidence word).portsAtAtomOnSide
      (physicalCollisionWordAtomEquivIdentity word event) .top at member
    rw [physicalCollisionWordRawIncidence_portsAtAtomOnSide_eq_pair] at member
    exact Finset.mem_insert.mp member |>.imp_right Finset.mem_singleton.mp

/-- All four presentation coordinates retain the SAME event and original slot. -/
theorem physicalCollisionWordAtomBranchPresentation_ports (event : Fin word.length) :
    (physicalCollisionWordAtomBranchPresentation word event).bottomFirst =
        physicalCollisionWordPortEquivIdentity word (event, false, .bottom) ∧
      (physicalCollisionWordAtomBranchPresentation word event).bottomSecond =
        physicalCollisionWordPortEquivIdentity word (event, true, .bottom) ∧
      (physicalCollisionWordAtomBranchPresentation word event).topFirst =
        physicalCollisionWordPortEquivIdentity word (event, false, .top) ∧
      (physicalCollisionWordAtomBranchPresentation word event).topSecond =
        physicalCollisionWordPortEquivIdentity word (event, true, .top) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Each actual atom-side fiber has exactly two ports. -/
theorem physicalCollisionWordRawIncidence_portsAtAtomOnSide_card
    (event : Fin word.length) (side : Side) :
    ((physicalCollisionWordRawIncidence word).portsAtAtomOnSide
      (physicalCollisionWordAtomEquivIdentity word event) side).card = 2 := by
  rw [physicalCollisionWordRawIncidence_portsAtAtomOnSide_eq_pair]
  exact Finset.card_pair (physicalCollisionWordRawIncidence_ports_distinct word event side)

/-- Actual top arity for EVERY original atom, not a supplied incidence hypothesis. -/
theorem physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts :
    (physicalCollisionWordRawIncidence word).AtomsHaveTwoTopPorts := by
  intro atom
  obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective atom
  exact physicalCollisionWordRawIncidence_portsAtAtomOnSide_card word event .top

/-- Actual bottom arity for EVERY original atom, independent of a line-path proof. -/
theorem physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts :
    (physicalCollisionWordRawIncidence word).AtomsHaveTwoBottomPorts := by
  intro atom
  obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective atom
  exact physicalCollisionWordRawIncidence_portsAtAtomOnSide_card word event .bottom

/-- The literal incident-edge image has exactly the two displayed edge identities. -/
theorem physicalCollisionWordRawIncidence_sideEdges_eq_pair
    (event : Fin word.length) (side : Side) :
    ((physicalCollisionWordRawIncidence word).portsAtAtomOnSide
      (physicalCollisionWordAtomEquivIdentity word event) side).image
        (physicalCollisionWordRawIncidence word).portEdge =
      {(physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word (event, false, side)),
        (physicalCollisionWordRawIncidence word).portEdge
          (physicalCollisionWordPortEquivIdentity word (event, true, side))} := by
  rw [physicalCollisionWordRawIncidence_portsAtAtomOnSide_eq_pair]
  exact (Finset.image_insert _ _ _).trans
    (congrArg (fun ports => insert _ ports) (Finset.image_singleton _ _))

/-- Two ports at an atom-side give two DISTINCT edges, not just two incidences. -/
theorem physicalCollisionWordRawIncidence_sideEdges_card
    (event : Fin word.length) (side : Side) :
    (((physicalCollisionWordRawIncidence word).portsAtAtomOnSide
      (physicalCollisionWordAtomEquivIdentity word event) side).image
        (physicalCollisionWordRawIncidence word).portEdge).card = 2 := by
  rw [physicalCollisionWordRawIncidence_sideEdges_eq_pair]
  exact Finset.card_pair
    (physicalCollisionWordRawIncidence_portEdges_distinct word event side side)

end

end Boltzmann.Molecule
