module

public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootStatement
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

/-!
# Section 15 tree, file 10: choosing the artificial roots

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3, Case 2, with `κ` the number of root lines meeting `M_ℓ`.

The `j = 2 − κ` artificial roots are actual lines of the molecule, chosen
from the lines through atoms of the top layer:
* `κ ≥ 2`: no line is chosen;
* `κ = 1`: an atom of the unique top-meeting root carries a second line,
  distinct from the root (Definition 3.1: the two bottom ports of an atom lie
  on distinct lines); it is not a root, since otherwise `κ ≥ 2`;
* `κ = 0`: the two distinct lines through any top atom; neither is a root.

The only requirement is a nonempty top layer (target A1). In the
`ρ(M_ℓ) > Γ` branch it holds, because the recollision number of the empty
atom set is zero (target A1'). Isolated empty top roots are roots and are
never chosen.

Nonclaims: nothing about the qualification of the artificial-root molecule
is stated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

open Classical Boltzmann.Molecule Boltzmann.Estimates.Section15QuantitativeCount

noncomputable section

/-! ## The recollision number of the empty atom set -/

theorem recollisionNumber_empty (M : RawIncidence) (h : M.BondOrientationWellFormed) :
    M.recollisionNumber h ∅ = 0 := by
  have bonds : M.bondNumberWithin h ∅ = 0 := by
    unfold RawIncidence.bondNumberWithin
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro bond member
    exact Finset.notMem_empty _ ((M.mem_bondsWithin h ∅ bond).mp member).1
  have components : M.bondComponentNumber ∅ = 0 := by
    unfold RawIncidence.bondComponentNumber
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun component => Quotient.inductionOn component
      (fun atom => Finset.notMem_empty _ atom.2)⟩
  unfold RawIncidence.recollisionNumber
  rw [bonds, components]
  simp

/-- Target A1'. -/
theorem topNonemptyOfRecollision : TopNonemptyOfRecollision := by
  intro source Gamma large
  by_contra empty
  rw [Finset.not_nonempty_iff_eq_empty] at empty
  rw [empty, recollisionNumber_empty] at large
  omega

/-! ## The two lines through an atom -/

section Lines

variable (source : InitialGainMolecule) (atom : source.molecule.data.incidence.Atom)

/-- The first line through an atom (through its first bottom port). -/
def firstLineAt : source.molecule.data.incidence.Line :=
  source.molecule.data.incidence.lineOfEdge (source.molecule.data.incidence.portEdge
    (source.molecule.data.incidence.bottomPortPair
      source.molecule.wellFormed.atomsHaveTwoBottomPorts atom).first)

/-- The second line through an atom. -/
def secondLineAt : source.molecule.data.incidence.Line :=
  source.molecule.data.incidence.lineOfEdge (source.molecule.data.incidence.portEdge
    (source.molecule.data.incidence.bottomPortPair
      source.molecule.wellFormed.atomsHaveTwoBottomPorts atom).second)

theorem firstLineAt_ne_secondLineAt : firstLineAt source atom ≠ secondLineAt source atom :=
  RawIncidence.BottomPortPair.lineOfPortEdge_ne source.molecule.wellFormed.linePathWellFormed _

theorem atomOnLine_firstLineAt :
    source.molecule.data.incidence.AtomOnLine atom (firstLineAt source atom) := by
  let pair := source.molecule.data.incidence.bottomPortPair
    source.molecule.wellFormed.atomsHaveTwoBottomPorts atom
  exact ⟨pair.first,
    ((source.molecule.data.incidence.mem_bottomPortsAt atom pair.first).mp pair.first_mem).1, rfl⟩

theorem atomOnLine_secondLineAt :
    source.molecule.data.incidence.AtomOnLine atom (secondLineAt source atom) := by
  let pair := source.molecule.data.incidence.bottomPortPair
    source.molecule.wellFormed.atomsHaveTwoBottomPorts atom
  exact ⟨pair.second,
    ((source.molecule.data.incidence.mem_bottomPortsAt atom pair.second).mp pair.second_mem).1, rfl⟩

/-- Every line through an atom is one of its two lines. -/
theorem eq_first_or_second_of_atomOnLine {line : source.molecule.data.incidence.Line}
    (on : source.molecule.data.incidence.AtomOnLine atom line) :
    line = firstLineAt source atom ∨ line = secondLineAt source atom := by
  have member := (source.molecule.data.incidence.mem_lineEndpoints_iff_atomOnLine
    source.molecule.wellFormed.linePathWellFormed source.molecule.wellFormed.atomsHaveTwoTopPorts
    source.molecule.wellFormed.atomsHaveTwoBottomPorts atom line).mpr on
  exact Sym2.mem_iff.mp member

end Lines

/-! ## The selection (target A1) -/

/-- The top-meeting roots. -/
abbrev meetingRoots (source : InitialGainMolecule) : Finset source.molecule.data.incidence.Line :=
  source.molecule.data.layers.rootLines.filter fun line =>
    source.molecule.data.incidence.LineIntersectsAtomSet
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) line

theorem card_meetingRoots (source : InitialGainMolecule) :
    (meetingRoots source).card = truncationTopKappa source := by
  unfold truncationTopKappa
  convert rfl

/-- A line through a top atom which is not a top-meeting root is not a root. -/
theorem not_root_of_meets {source : InitialGainMolecule} {line : source.molecule.data.incidence.Line}
    {atom : source.molecule.data.incidence.Atom}
    (member : atom ∈ source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top)
    (on : source.molecule.data.incidence.AtomOnLine atom line)
    (notMeeting : line ∉ meetingRoots source) :
    ¬ source.molecule.data.layers.IsRootLine line := by
  intro root
  exact notMeeting (Finset.mem_filter.mpr
    ⟨(source.molecule.data.layers.mem_rootLines line).mpr root, ⟨atom, member, on⟩⟩)

theorem artificialSelection_exists (source : InitialGainMolecule)
    (nonempty : (source.molecule.data.layers.atomsAt
      source.molecule.data.layers.bounds.top).Nonempty) :
    Nonempty (ArtificialSelection source) := by
  have kappa := card_meetingRoots source
  rcases Nat.lt_or_ge (truncationTopKappa source) 2 with small | large
  · rcases Nat.lt_or_ge (truncationTopKappa source) 1 with zero | one
    · -- `κ = 0`: the two lines through any top atom.
      obtain ⟨atom, member⟩ := nonempty
      have none : meetingRoots source = ∅ := by
        rw [← Finset.card_eq_zero]
        omega
      refine ⟨⟨{firstLineAt source atom, secondLineAt source atom}, ?_, ?_, ?_⟩⟩
      · rw [Finset.card_pair (firstLineAt_ne_secondLineAt source atom)]
        omega
      · intro line chosen
        rcases Finset.mem_insert.mp chosen with rfl | rest
        · exact not_root_of_meets member (atomOnLine_firstLineAt source atom) (by
            rw [none]
            exact Finset.notMem_empty _)
        · rw [Finset.mem_singleton.mp rest]
          exact not_root_of_meets member (atomOnLine_secondLineAt source atom) (by
            rw [none]
            exact Finset.notMem_empty _)
      · intro line chosen
        rcases Finset.mem_insert.mp chosen with rfl | rest
        · exact ⟨atom, member, atomOnLine_firstLineAt source atom⟩
        · rw [Finset.mem_singleton.mp rest]
          exact ⟨atom, member, atomOnLine_secondLineAt source atom⟩
    · -- `κ = 1`: the other line through an atom of the unique meeting root.
      have single : (meetingRoots source).card = 1 := by omega
      obtain ⟨root, rootSet⟩ := Finset.card_eq_one.mp single
      have rootMember : root ∈ meetingRoots source := by
        rw [rootSet]
        exact Finset.mem_singleton_self root
      obtain ⟨atom, member, on⟩ := (Finset.mem_filter.mp rootMember).2
      have other : ∃ line, line ≠ root ∧ source.molecule.data.incidence.AtomOnLine atom line := by
        rcases eq_first_or_second_of_atomOnLine source atom on with first | second
        · refine ⟨secondLineAt source atom, ?_, atomOnLine_secondLineAt source atom⟩
          rw [first]
          exact (firstLineAt_ne_secondLineAt source atom).symm
        · refine ⟨firstLineAt source atom, ?_, atomOnLine_firstLineAt source atom⟩
          rw [second]
          exact firstLineAt_ne_secondLineAt source atom
      obtain ⟨line, distinct, lineOn⟩ := other
      have notMeeting : line ∉ meetingRoots source := by
        rw [rootSet]
        exact fun equal => distinct (Finset.mem_singleton.mp equal)
      refine ⟨⟨{line}, ?_, ?_, ?_⟩⟩
      · rw [Finset.card_singleton]
        omega
      · intro chosen chosenMember
        rw [Finset.mem_singleton.mp chosenMember]
        exact not_root_of_meets member lineOn notMeeting
      · intro chosen chosenMember
        rw [Finset.mem_singleton.mp chosenMember]
        exact ⟨atom, member, lineOn⟩
  · -- `κ ≥ 2`: no artificial root.
    refine ⟨⟨∅, ?_, fun _ member => absurd member (Finset.notMem_empty _),
      fun _ member => absurd member (Finset.notMem_empty _)⟩⟩
    rw [Finset.card_empty]
    omega

/-- Target A1. -/
theorem artificialSelectionExists : ArtificialSelectionExists :=
  artificialSelection_exists

end

end Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot
