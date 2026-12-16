module

public import Boltzmann.Molecule.Definition73LineTraversalPhasePath
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Literal real-path erasure of a regular overlap branch

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.7--3.8,
3.10(1) and 8.1(1), equation (7.4) and Remark 7.4(1), printed
pages 26--28, 64 and 67--68. A genuine O-serial transition has the
same incoming and outgoing virtual phase in a complete regular state.
Removing its incoming-valued event branch therefore leaves the ENTIRE
real-time traversal phase path unchanged.

For a nonterminal step, the weak ordering of that actual child and its
next actual parent is enough: before the child, the remaining traversal
still reads its incoming edge. A terminal overlap has just one free
transport path on both sides of its event. The actual O-case phase
equalities are derived from the existing regular serial-contact theorem,
not supplied as alignment of some target molecule's phases.

This is a local actual traversal identity, not yet a construction of a
deleted molecule's full traversal or its assembled trajectory. No edge
quotient, atom deletion map, target reduction, particle relabeling,
nonnegative atom clock, measure identity or governing oracle is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- An equal-phase initial event can be removed before the next actual
parent event, as equality of the entire REAL-time phase functions. -/
theorem definition73PhasePath_step_eq_of_phase_eq
    {incoming bond top : M.Edge} {child parent : M.Atom}
    (serial : M.SerialAt child incoming bond)
    (parentVia : M.ParentVia bond parent child)
    (rest : M.LineTraversal bond parent top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (phaseEq : phases incoming = phases bond)
    (ordered : times child ≤ times parent) :
    (LineTraversal.step serial parentVia rest).definition73PhasePath phases times =
      rest.definition73PhasePath phases times := by
  funext query
  change (if query ≤ times child then Kinetic.freeTransport query (phases incoming)
    else rest.definition73PhasePath phases times query) = _
  by_cases before : query ≤ times child
  · rw [ite_eq_left before,
      rest.definition73PhasePath_of_le phases times (before.trans ordered), phaseEq]
  · rw [ite_eq_right before]

/-- A terminal equal-phase event leaves precisely its original incoming
free transport, including the event value and every real query. -/
theorem definition73PhasePath_finish_eq_of_phase_eq
    {incoming top : M.Edge} {atom : M.Atom}
    (serial : M.SerialAt atom incoming top)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M)
    (phaseEq : phases incoming = phases top) :
    (LineTraversal.finish serial).definition73PhasePath phases times =
      fun query ↦ Kinetic.freeTransport query (phases incoming) := by
  funext query
  simp only [definition73PhasePath, phaseEq, ite_self]

/-- A genuine regular O-step is path-invisible, with its exact serial
phase equality DERIVED and only the actual weak parent-time bound needed. -/
theorem definition73PhasePath_step_eq_of_regular_overlap
    {incoming bond top : M.Edge} {child parent : M.Atom}
    (serial : M.SerialAt child incoming bond)
    (parentVia : M.ParentVia bond parent child)
    (rest : M.LineTraversal bond parent top)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hO : M.atomKind child = .O) (ordered : state.2 child ≤ state.2 parent) :
    (LineTraversal.step serial parentVia rest).definition73PhasePath state.1 state.2 =
      rest.definition73PhasePath state.1 state.2 :=
  definition73PhasePath_step_eq_of_phase_eq serial parentVia rest state.1 state.2
    (hpath.definition73EdgePhase_eq_of_regular_oSerialNext
      presentations epsilon state hregular ⟨child, hO, serial⟩) ordered

/-- A genuine regular terminal O-event also disappears from the actual
phase path, without a time-order, diameter or dimension restriction. -/
theorem definition73PhasePath_finish_eq_of_regular_overlap
    {incoming top : M.Edge} {atom : M.Atom}
    (serial : M.SerialAt atom incoming top)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ current,
      state ∈ (presentations current).definition73RegularContactStateSet epsilon)
    (hO : M.atomKind atom = .O) :
    (LineTraversal.finish serial).definition73PhasePath state.1 state.2 =
      fun query ↦ Kinetic.freeTransport query (state.1 incoming) :=
  definition73PhasePath_finish_eq_of_phase_eq serial state.1 state.2
    (hpath.definition73EdgePhase_eq_of_regular_oSerialNext
      presentations epsilon state hregular ⟨atom, hO, serial⟩)

end

end Boltzmann.Molecule.RawIncidence.LineTraversal
