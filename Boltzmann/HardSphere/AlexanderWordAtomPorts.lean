module

public import Boltzmann.HardSphere.AlexanderWordIncidence

/-!
# Exact atom ports of a literal collision-word molecule

Each event has precisely the two physical participants on each temporal
side. Uniqueness is proved through the actual particle/visit/side carriers,
not imposed as an arity hypothesis. This includes repeated unordered pairs
at different word positions without identifying their atoms or ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- Physical owner, actual event position and temporal side uniquely
determine a port on the constructed word incidence. -/
theorem port_ext {p q : Port word} (owner : p.1 = q.1)
    (atom : portAtom word p = portAtom word q) (side : portSide word p = portSide word q) :
    p = q := by
  rcases p with ⟨i, k, s⟩
  rcases q with ⟨j, l, t⟩
  change i = j at owner
  subst j
  have index : k = l := visitAt_injective word i atom
  subst l
  have same : s = t := by
    cases s <;> cases t <;> simp_all [portSide]
  subst t
  rfl

/-- The two actual participants' ports: false is the smaller physical
label and true the larger; the second Boolean is the temporal side. -/
def eventPort (atom : Fin word.length) (participant side : Bool) : Port word :=
  portAt word (if participant then (pairAt word atom).1.2 else (pairAt word atom).1.1)
    atom (by cases participant <;> simp) side

/-- An event port retains precisely its original atom occurrence. -/
@[simp] theorem eventPort_atom (atom : Fin word.length) (participant side : Bool) :
    portAtom word (eventPort word atom participant side) = atom := by
  simp [eventPort, portAt, portAtom]

/-- An event port retains its specified temporal side. -/
@[simp] theorem eventPort_side (atom : Fin word.length) (participant side : Bool) :
    portSide word (eventPort word atom participant side) = (if side then .top else .bottom) := rfl

/-- The two participating particles give genuinely distinct port identities. -/
theorem eventPorts_ne (atom : Fin word.length) (side : Bool) :
    eventPort word atom false side ≠ eventPort word atom true side := by
  intro same
  have owner := congrArg (fun p : Port word => p.1) same
  exact (ne_of_lt (pairAt word atom).2) owner

/-- The COMPLETE atom-side carrier is the displayed pair of actual ports. -/
theorem portsAtAtomOnSide_eq (atom : Fin word.length) (side : Bool) :
    (incidence word).portsAtAtomOnSide ⟨atom⟩ (if side then .top else .bottom) =
      {portNaming word (eventPort word atom false side),
        portNaming word (eventPort word atom true side)} := by
  apply Finset.ext
  intro p
  obtain ⟨q, rfl⟩ := (portNaming word).surjective p
  simp
  constructor
  · rintro ⟨atAtom, atSide⟩
    have member : atom ∈ visits word q.1 := atAtom ▸ visitAt_mem word q.1 q.2.1
    rcases (mem_visits word q.1 atom).mp member with first | second
    · exact Or.inl (port_ext word (p := q) (q := eventPort word atom false side)
        (by simpa [eventPort, portAt] using first)
        (by simpa using atAtom) (by simpa using atSide))
    · exact Or.inr (port_ext word (p := q) (q := eventPort word atom true side)
        (by simpa [eventPort, portAt] using second)
        (by simpa using atAtom) (by simpa using atSide))
  · rintro (rfl | rfl) <;> simp

/-- Exact two-port valence on either temporal side follows from the two
distinct physical participants and the explicit carrier identity. -/
theorem atomSide_card (atom : (incidence word).Atom) (side : Side) :
    ((incidence word).portsAtAtomOnSide atom side).card = 2 := by
  rcases atom with ⟨a⟩
  have count (b : Bool) :
      ((incidence word).portsAtAtomOnSide ⟨a⟩ (if b then .top else .bottom)).card = 2 := by
    rw [portsAtAtomOnSide_eq]
    exact Finset.card_pair (fun same => eventPorts_ne word a b ((portNaming word).injective same))
  cases side
  · exact count false
  · exact count true

/-- The source's two top ports are proved, not assumed. -/
theorem atomsHaveTwoTopPorts : (incidence word).AtomsHaveTwoTopPorts :=
  fun atom => atomSide_card word atom .top

/-- The source's two bottom ports are proved, not assumed. -/
theorem atomsHaveTwoBottomPorts : (incidence word).AtomsHaveTwoBottomPorts :=
  fun atom => atomSide_card word atom .bottom

end Boltzmann.HardSphere.AlexanderWordIncidence
