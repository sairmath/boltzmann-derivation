module

public import Boltzmann.Molecule.AllLineAtomPrefixTraversal
public import Boltzmann.Molecule.AllLineAtomPrefixRegularState
public import Boltzmann.Molecule.Definition73LineTraversalPhasePath

/-!
# Exact phase paths under actual traversal transport

Locked source: arXiv:2408.07818v3, Definition 3.1(2), Definitions
3.7--3.8, Definition 7.3(1)--(2) and Remark 7.4(1), printed pages
26--28 and 64--65. Constructor induction proves covariance of the
literal incoming-valued phase path under `mapOfLocalRelations`.
Phase and time reader equalities are required ONLY on the recorded
edge and atom lists. Other coordinates and total-map defaults are unused.

The generic theorem keeps its actual local serial and parent transport
inputs explicit. The concrete all-line raw-prefix consumer derives those
inputs from original incidences and source well-formedness, and derives
every coordinate equality from the genuine restricted associated state.
It constructs the target walk and its exact mapped lists together with
the full real-time phase-path equality; no target alignment is supplied.

All event values remain incoming, including at real time zero. No time
ordering, nonnegative-time, regular-contact, C-kind, schedule, target
well-formedness, layer assignment, global flow or history-oracle claim is
made. This is an implementation bridge for one actual recorded walk.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence.LineTraversal

/-- Mapping the actual traversal constructors preserves its entire real
phase path when the recorded phase and time coordinates are read exactly. -/
theorem definition73PhasePath_mapOfLocalRelations
    {M N : RawIncidence} {d : ℕ} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (atomMap : M.Atom → N.Atom) (edgeMap : M.Edge → N.Edge)
    (serialMap : ∀ lower atom upper, (lower, atom, upper) ∈ walk.transitions →
      N.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper))
    (parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
      M.ParentVia bond parent child →
        N.ParentVia (edgeMap bond) (atomMap parent) (atomMap child))
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (targetPhases : Definition73AllEdgePhaseConfiguration d N)
    (times : Definition73RealAtomTimes M) (targetTimes : Definition73RealAtomTimes N)
    (phaseReader : ∀ edge ∈ walk.edges, targetPhases (edgeMap edge) = phases edge)
    (timeReader : ∀ atom ∈ walk.atoms, targetTimes (atomMap atom) = times atom) :
    (walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap).definition73PhasePath
        targetPhases targetTimes = walk.definition73PhasePath phases times := by
  induction walk with
  | @finish incoming top start serial =>
      have headTime := timeReader start (by simp)
      have lowerPhase := phaseReader incoming (by simp)
      have upperPhase := phaseReader top (by simp)
      funext query
      simp only [mapOfLocalRelations, definition73PhasePath, headTime, lowerPhase, upperPhase]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have headTime := timeReader child (by simp)
      have lowerPhase := phaseReader incoming (by simp)
      have restEqual := ih
        (fun lower atom upper member ↦ serialMap lower atom upper (by simp [member]))
        (fun edge ancestor descendant edgeMem ancestorMem descendantMem originalParent ↦
          parentMap edge ancestor descendant (by simp [edgeMem])
            (by simp [ancestorMem]) (by simp [descendantMem]) originalParent)
        (fun edge member ↦ phaseReader edge (by simp [member]))
        (fun atom member ↦ timeReader atom (by simp [member]))
      funext query
      by_cases before : query ≤ times child
      · simp only [mapOfLocalRelations, definition73PhasePath, headTime,
          ite_eq_left before, lowerPhase]
      · simpa only [mapOfLocalRelations, definition73PhasePath, headTime,
          ite_eq_right before] using congrFun restEqual query

end RawIncidence.LineTraversal

namespace MoleculeData

/-- A selected original walk has an actual target-prefix traversal with
the exact mapped lists and phase path in the genuine restricted state.
All transport and phase/time reader obligations are derived here. -/
theorem exists_allLineAtomPrefixTraversal_phasePath {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ∃ target : (data.allLineAtomPrefixRawIncidence selected).LineTraversal
        (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms incoming)
        (data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms start)
        (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms top),
      target.edges = walk.edges.map
          (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms) ∧
        target.atoms = walk.atoms.map
          (data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms) ∧
        target.definition73PhasePath
            (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
            (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 =
          walk.definition73PhasePath state.1 state.2 := by
  let atomMap := data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms
  let edgeMap := data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms
  have edgesMeet : ∀ edge ∈ walk.edges, EdgeMeetsAtomSubmolecule data selected edge := by
    intro edge member
    obtain ⟨atom, atomMember, port, atAtom, atEdge⟩ :=
      walk.exists_atom_port_of_mem_edges member
    refine ⟨port, atEdge, ?_⟩
    rw [atAtom]
    exact selectedAtoms atom atomMember
  have serialMap : ∀ lower atom upper, (lower, atom, upper) ∈ walk.transitions →
      (data.allLineAtomPrefixRawIncidence selected).SerialAt
        (atomMap atom) (edgeMap lower) (edgeMap upper) := by
    intro lower atom upper member
    have retainedAtom := selectedAtoms atom (walk.atom_mem_atoms_of_mem_transitions member)
    have edgeMembers := walk.edges_mem_of_mem_transitions member
    have retainedLower := edgesMeet lower edgeMembers.1
    have retainedUpper := edgesMeet upper edgeMembers.2
    dsimp only [atomMap, edgeMap]
    rw [data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms atom retainedAtom,
      data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms lower retainedLower,
      data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms upper retainedUpper]
    exact (data.allLineAtomPrefixRawIncidence_serialAt_iff selected
      ⟨atom, retainedAtom⟩ ⟨lower, retainedLower⟩ ⟨upper, retainedUpper⟩).mpr
        (walk.serialAt_of_mem_transitions member)
  have parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
      data.incidence.ParentVia bond parent child →
        (data.allLineAtomPrefixRawIncidence selected).ParentVia
          (edgeMap bond) (atomMap parent) (atomMap child) := by
    intro bond parent child bondMember parentMember childMember original
    have retainedBond := edgesMeet bond bondMember
    have retainedParent := selectedAtoms parent parentMember
    have retainedChild := selectedAtoms child childMember
    dsimp only [atomMap, edgeMap]
    rw [data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms bond retainedBond,
      data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms parent retainedParent,
      data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms child retainedChild]
    exact data.allLineAtomPrefixRawIncidence_parentVia_of_original hWF selected
      ⟨bond, retainedBond⟩ ⟨parent, retainedParent⟩ ⟨child, retainedChild⟩ original
  refine ⟨walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_atoms atomMap edgeMap serialMap parentMap, ?_⟩
  apply walk.definition73PhasePath_mapOfLocalRelations atomMap edgeMap serialMap parentMap
  · intro edge member
    dsimp only [edgeMap]
    rw [data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms
      edge (edgesMeet edge member)]
    exact data.allLineAtomPrefixRealAssociatedState_retained hWF selected state
      ⟨edge, edgesMeet edge member⟩
  · intro atom member
    dsimp only [atomMap]
    rw [data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms
      atom (selectedAtoms atom member)]
    exact data.allLineAtomPrefixRealAssociatedState_atomTime hWF selected state
      ⟨atom, selectedAtoms atom member⟩

end MoleculeData

end

end Boltzmann.Molecule
