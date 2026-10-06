module

public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder

/-!
# Actual terminal edge counts for Proposition 9.9

Locked arXiv:2408.07818v3, printed94--95, with Definitions3.6 and8.11.
The terminal carrier is the existing CutTree carrier of COMPLETE leaf
components, including every original or cut-produced isolated empty edge.
An atom-bearing component has no empty spectators, so the exact existing
line/edge identities bound its edge count by four times its atom count.
An atom-free complete component is one actual empty edge, not no component.

Thus the literal whole-{2}/{3}/{4} shapes have at most four edges, and all
five Definition8.11 elementary shapes have at most eight. Every component
outside an arbitrary selected terminal set contributes at most eight edges
when it is elementary or empty. Their total edge count is therefore at
most eight times the ACTUAL number K of unselected complete components.
No new covering record, supplied edge count, no-empty premise, or terminal
atom-conservation law is introduced.

The complete representation may retain arbitrarily many empty components.
Consequently its subsequent ambient-coordinate bound may use N+K rather
than charging every empty coordinate to N. This preserves the paper's
output form: the extra fixed constant to the power K is absorbed into
the existing logarithmic K-loss once the logarithmic base exceeds that
constant. This file does not remove coordinates, construct the contraction
matrix P, prove its exploration termination, or claim Proposition9.9.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualElementaryEdgeCap

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open scoped BigOperators

noncomputable section

private theorem canonical_zero_atoms_edgeCount_eq_one
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (zero : (componentRestrictionData source wellFormed {component}).incidence.atomCount = 0) :
    (componentRestrictionData source wellFormed {component}).incidence.edgeCount = 1 := by
  obtain ⟨edge, rfl⟩ := Quotient.exists_rep component
  let component := source.incidence.moleculeComponentOfEdge edge
  let target := componentRestrictionData source wellFormed {component}
  let realization := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    wellFormed {component}
  have cardinal : Fintype.card target.incidence.Atom = 0 := by
    simpa only [Identity.card, target, component, RawIncidence.moleculeComponentOfEdge] using zero
  letI : IsEmpty target.incidence.Atom := Fintype.card_eq_zero_iff.mp cardinal
  have noPort (port : source.incidence.Port)
      (edgeRead : source.incidence.portEdge port = edge) : False := by
    have retained : source.incidence.portAtom port ∈ source.atomsInMoleculeComponents {component} := by
      apply (source.mem_atomsInMoleculeComponents_iff _ _).mpr
      refine ⟨edge, source.incidence.portSide port, ?_, ?_⟩
      · change source.incidence.moleculeComponentOfEdge edge ∈ {component}
        exact Finset.mem_singleton.mpr rfl
      · exact (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨port, rfl, rfl, edgeRead⟩
    exact isEmptyElim (realization.atomEquiv ⟨source.incidence.portAtom port, retained⟩)
  have empty : source.incidence.edgeForm edge = .emptyEnd := by
    cases form : source.incidence.edgeForm edge with
    | emptyEnd => rfl
    | bond =>
        exact False.elim (noPort
          (wellFormed.linePathWellFormed.bondOrientation.portOnSide ⟨edge, form⟩ .bottom)
          (wellFormed.linePathWellFormed.bondOrientation.portEdge_portOnSide
            ⟨edge, form⟩ .bottom))
    | nonemptyEnd status =>
        have arity := wellFormed.linePathWellFormed.nonemptyEndArity edge status form
        obtain ⟨port, member⟩ := Finset.card_pos.mp
          (by omega : 0 < (source.incidence.portsOfEdge edge).card)
        exact False.elim (noPort port ((source.incidence.mem_portsOfEdge edge port).mp member))
  obtain ⟨targetEdge, _readback, only, _empty, _zero, _full⟩ :=
    ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
      source wellFormed edge empty
  have count : Fintype.card target.incidence.Edge = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨targetEdge, only⟩
  simpa only [Identity.card, target, component, RawIncidence.moleculeComponentOfEdge] using count

private theorem canonical_edgeCount_le_four_atoms_or_one
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent) :
    let target := componentRestrictionData source wellFormed {component}
    target.incidence.edgeCount ≤
      if target.incidence.atomCount = 0 then 1 else 4 * target.incidence.atomCount := by
  let target := componentRestrictionData source wellFormed {component}
  change target.incidence.edgeCount ≤
    if target.incidence.atomCount = 0 then 1 else 4 * target.incidence.atomCount
  by_cases zero : target.incidence.atomCount = 0
  · simpa only [ite_eq_left zero] using
      (canonical_zero_atoms_edgeCount_eq_one source wellFormed component zero).le
  · have targetWellFormed : target.WellFormed :=
      ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
    let atom : target.incidence.Atom := ⟨⟨0, Nat.pos_of_ne_zero zero⟩⟩
    have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
      let realization := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
      let retained := realization.atomEquiv.symm atom
      obtain ⟨anchor, side, selected, incidence⟩ :=
        (source.mem_atomsInMoleculeComponents_iff {component} retained.1).mp retained.2
      refine ⟨retained.1, (source.incidence.mem_moleculeComponentAtoms component retained.1).mpr
        ⟨anchor, side, ?_, incidence⟩⟩
      change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
      exact Finset.mem_singleton.mp selected
    have noEmpty := AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
      source wellFormed component hasAtom
    have emptySet : target.incidence.emptyEndEdges = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro edge member
      exact noEmpty edge ((target.incidence.mem_emptyEndEdges edge).mp member)
    have edgeCount := target.incidence.card_edge_eq_two_mul_card_atom_add_card_line
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
      targetWellFormed.atomsHaveTwoBottomPorts
    have bondCount := target.incidence.card_bondEdges_add_card_line
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
      targetWellFormed.atomsHaveTwoBottomPorts
    simp only [Identity.card, emptySet, Finset.card_empty] at edgeCount bondCount
    simp only [ite_eq_right zero]
    omega

private theorem atomCount_le_two_of_elementary
    (M : RawIncidence) (shape : M.PieceIsElementary Finset.univ Finset.univ) :
    M.atomCount ≤ 2 := by
  have singleton (atom : M.Atom) (allAtoms : (Finset.univ : Finset M.Atom) = {atom}) :
      M.atomCount ≤ 2 := by
    have count := congrArg Finset.card allAtoms
    simp only [Finset.card_univ, Identity.card, Finset.card_singleton] at count
    omega
  have pair (first second : M.Atom)
      (allAtoms : (Finset.univ : Finset M.Atom) = {first, second}) : M.atomCount ≤ 2 := by
    have count := congrArg Finset.card allAtoms
    simp only [Finset.card_univ, Identity.card] at count
    have bound : ({first, second} : Finset M.Atom).card ≤ 2 := Finset.card_le_two
    omega
  rcases shape with two | three | four | thirtyThree | fortyFour
  · obtain ⟨atom, allAtoms, _shape⟩ := two
    exact singleton atom allAtoms
  · obtain ⟨atom, allAtoms, _degree⟩ := three
    exact singleton atom allAtoms
  · obtain ⟨atom, allAtoms, _degree⟩ := four
    exact singleton atom allAtoms
  · obtain ⟨first, second, _different, allAtoms, _rest⟩ := thirtyThree
    exact pair first second allAtoms
  · obtain ⟨first, second, _different, allAtoms, _rest⟩ := fortyFour
    exact pair first second allAtoms

/-- Every actual complete terminal has at most four edges per atom if it
has atoms, and at most one edge otherwise. Empty terminals remain counted. -/
theorem terminal_edgeCount_le_four_atoms_or_one
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.edgeCount ≤
        if (terminalData tree terminal).incidence.atomCount = 0 then 1
        else 4 * (terminalData tree terminal).incidence.atomCount := by
  induction tree with
  | leaf source wellFormed =>
      intro component
      exact canonical_edgeCount_le_four_atoms_or_one source wellFormed component
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

/-- The literal Definition8.11 alternatives, or an atom-free actual
complete terminal, give a uniform eight-edge cap without discarding ends. -/
theorem terminal_edgeCount_le_eight_of_elementary_or_empty
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsElementary
        Finset.univ Finset.univ ∨ (terminalData tree terminal).incidence.atomCount = 0) :
    (terminalData tree terminal).incidence.edgeCount ≤ 8 := by
  have bound := terminal_edgeCount_le_four_atoms_or_one tree terminal
  by_cases zero : (terminalData tree terminal).incidence.atomCount = 0
  · simp only [ite_eq_left zero] at bound
    omega
  · simp only [ite_eq_right zero] at bound
    have elementary := shape.resolve_right zero
    have atoms := atomCount_le_two_of_elementary _ elementary
    omega

/-- All edges outside the selected terminal family number at most eight
times its exact complete-component complement cardinality K. -/
theorem sum_unselected_terminal_edgeCount_le_eight_mul
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (shapes : ∀ terminal : TerminalComponent tree, terminal ∉ selected →
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0) :
    (∑ terminal ∈ (Finset.univ : Finset (TerminalComponent tree)) \ selected,
      (terminalData tree terminal).incidence.edgeCount) ≤
        8 * (((Finset.univ : Finset (TerminalComponent tree)) \ selected).card) := by
  calc
    _ ≤ ∑ _terminal ∈ (Finset.univ : Finset (TerminalComponent tree)) \ selected, 8 :=
      Finset.sum_le_sum (fun terminal member =>
        terminal_edgeCount_le_eight_of_elementary_or_empty tree terminal
          (shapes terminal (Finset.mem_sdiff.mp member).2))
    _ = _ := by simp [Nat.mul_comm]

end

end Boltzmann.Molecule.ActualElementaryEdgeCap
