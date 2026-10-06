module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Exact line/bond component counting, including atomless lines

Locked source: arXiv:2408.07818v3, Definition 3.1(2)'s actual particle-line
paths and Definition 3.13--Remark 3.14's bond circuit rank, printed pages
25--29. This is the structural component-count step needed before comparing
closed collision-event graph ranks with complete C-component recollisions.

Every atom on one certified line is connected to every other through actual
parent bonds in that line's traversal. Hence a nonempty line determines one
bond component. At an atom the two line endpoints determine that SAME bond
component. A line carrying no atom instead retains its own original identity.
This gives an actual equivalence between line-graph components and the sum
of bond-graph components and atomless lines, not an assumed cardinal equality.

Together with the existing exact bond/line incidence count, the component
equivalence proves equality of the two GLOBAL circuit ranks. Empty ends are
counted explicitly and cancel. No C-only assumption is needed for this step.
The per-complete-component restriction and identification with Definition
3.13's component recollision number remain separate consumers; no physical
event, history-local oracle, T-measurability or component-rho claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

noncomputable section

variable (M : RawIncidence)

private theorem atomBond_componentOf_eq_of_parent
    (orientation : M.BondOrientationWellFormed) {parent child : M.Atom}
    (related : M.Parent parent child) :
    (M.atomBondMultigraph orientation).componentOf parent =
      (M.atomBondMultigraph orientation).componentOf child := by
  obtain ⟨bond, parent_eq, child_eq⟩ :=
    (orientation.parent_iff_exists_bondEdge parent child).mp related
  apply ((M.atomBondMultigraph orientation).componentOf_eq_iff _ _).mpr
  refine Relation.EqvGen.rel _ _ ⟨bond, ?_⟩
  change Sym2.mk (orientation.parentAtom bond) (orientation.childAtom bond) =
    Sym2.mk parent child
  rw [← parent_eq, ← child_eq]

private theorem traversal_atomBond_componentOf_eq
    (orientation : M.BondOrientationWellFormed)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    ∀ atom ∈ walk.atoms,
      (M.atomBondMultigraph orientation).componentOf start =
        (M.atomBondMultigraph orientation).componentOf atom := by
  induction walk with
  | @finish incoming top start serial =>
      intro atom member
      have equal : atom = start := List.mem_singleton.mp member
      subst atom
      rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro atom member
      rcases List.mem_cons.mp member with equal | member
      · subst atom
        rfl
      · exact (M.atomBond_componentOf_eq_of_parent orientation
          ⟨bond, parentVia⟩).symm.trans (ih atom member)

/-- Atoms on the SAME actual certified line belong to the SAME literal
bond component. The proof follows the existing exhaustive line traversal. -/
theorem atomBond_componentOf_eq_of_atomsOnLine
    (path : M.LinePathWellFormed) (line : M.Line)
    {first second : M.Atom}
    (firstOn : M.AtomOnLine first line)
    (secondOn : M.AtomOnLine second line) :
    (M.atomBondMultigraph path.bondOrientation).componentOf first =
      (M.atomBondMultigraph path.bondOrientation).componentOf second := by
  classical
  have nonemptyBottom : M.edgeForm (path.lineEnds.bottomEndOf line).1 ≠
      .emptyEnd := by
    intro emptyBottom
    have member : first ∈ M.atomsOnLine line :=
      (M.mem_atomsOnLine line first).mpr firstOn
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd path line emptyBottom] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, start, walk, _, _, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line nonemptyBottom
  have firstMem : first ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((M.mem_atomsOnLine line first).mpr firstOn))
  have secondMem : second ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((M.mem_atomsOnLine line second).mpr secondOn))
  exact (M.traversal_atomBond_componentOf_eq path.bondOrientation
      walk first firstMem).symm.trans
    (M.traversal_atomBond_componentOf_eq path.bondOrientation
      walk second secondMem)

private def lineBondTag (orientation : M.BondOrientationWellFormed)
    (line : M.Line) :
    (M.atomBondMultigraph orientation).Component ⊕
      {line : M.Line // line ∈ M.atomlessLines} := by
  classical
  exact if nonempty : (M.atomsOnLine line).Nonempty then
    .inl ((M.atomBondMultigraph orientation).componentOf
      (Classical.choose nonempty))
  else .inr ⟨line, (M.mem_atomlessLines line).mpr
    (Finset.not_nonempty_iff_eq_empty.mp nonempty)⟩

private theorem lineBondTag_eq_atom
    (path : M.LinePathWellFormed) (line : M.Line) (atom : M.Atom)
    (onLine : M.AtomOnLine atom line) :
    M.lineBondTag path.bondOrientation line =
      Sum.inl ((M.atomBondMultigraph path.bondOrientation).componentOf atom) := by
  classical
  have nonempty : (M.atomsOnLine line).Nonempty :=
    ⟨atom, (M.mem_atomsOnLine line atom).mpr onLine⟩
  rw [lineBondTag, dite_eq_left nonempty]
  congr 1
  exact M.atomBond_componentOf_eq_of_atomsOnLine path line
    ((M.mem_atomsOnLine line _).mp (Classical.choose_spec nonempty)) onLine

private theorem lineBondTag_eq_atomless
    (orientation : M.BondOrientationWellFormed)
    (line : {line : M.Line // line ∈ M.atomlessLines}) :
    M.lineBondTag orientation line.1 = Sum.inr line := by
  classical
  have empty : M.atomsOnLine line.1 = ∅ := (M.mem_atomlessLines _).mp line.2
  rw [lineBondTag, dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr empty)]

private theorem lineBondTag_eq_of_adjacent
    (path : M.LinePathWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    {first second : M.Line}
    (adjacent : (M.lineCollisionGraph bottom).Adjacent first second) :
    M.lineBondTag path.bondOrientation first =
      M.lineBondTag path.bondOrientation second := by
  obtain ⟨atom, endpoints⟩ := adjacent
  have participates (port : M.Port) (member : port ∈ M.bottomPortsAt atom) :
      M.AtomOnLine atom (M.lineOfEdge (M.portEdge port)) :=
    ⟨port, ((M.mem_bottomPortsAt atom port).mp member).1, rfl⟩
  have firstOn := participates (M.bottomPortPair bottom atom).first
    (M.bottomPortPair bottom atom).first_mem
  have secondOn := participates (M.bottomPortPair bottom atom).second
    (M.bottomPortPair bottom atom).second_mem
  have ordered :
      (M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom).first) = first ∧
        M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom).second) = second) ∨
      (M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom).first) = second ∧
        M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom).second) = first) :=
    Sym2.eq_iff.mp endpoints
  rcases ordered with ⟨first_eq, second_eq⟩ | ⟨first_eq, second_eq⟩
  · rw [M.lineBondTag_eq_atom path first atom (first_eq ▸ firstOn),
      M.lineBondTag_eq_atom path second atom (second_eq ▸ secondOn)]
  · rw [M.lineBondTag_eq_atom path first atom (second_eq ▸ secondOn),
      M.lineBondTag_eq_atom path second atom (first_eq ▸ firstOn)]

private theorem lineBondTag_eq_of_sameComponent
    (path : M.LinePathWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    {first second : M.Line}
    (same : (M.lineCollisionGraph bottom).SameComponent first second) :
    M.lineBondTag path.bondOrientation first =
      M.lineBondTag path.bondOrientation second := by
  induction same with
  | rel first second adjacent =>
      exact M.lineBondTag_eq_of_adjacent path bottom adjacent
  | refl line => rfl
  | symm first second related ih => exact ih.symm
  | trans first middle last firstPath secondPath firstIH secondIH =>
      exact firstIH.trans secondIH

/-- The exact component split, in the orientation of the existing
`surjective_lineComponentSource`: bond components plus literal atomless
lines are equivalent to line/collision components. -/
def lineCollisionComponentEquivBondOrAtomless
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) :
    ((M.atomBondMultigraph path.bondOrientation).Component ⊕
      {line : M.Line // line ∈ M.atomlessLines}) ≃
        (M.lineCollisionGraph bottom).Component := by
  classical
  let source : ((M.atomBondMultigraph path.bondOrientation).Component ⊕
      {line : M.Line // line ∈ M.atomlessLines}) →
        (M.lineCollisionGraph bottom).Component := fun entry =>
    match entry with
    | .inl component => (M.lineCollisionGraph bottom).componentOf
        (M.lineOfAtom bottom (Quotient.out component))
    | .inr line => (M.lineCollisionGraph bottom).componentOf line.1
  let tag : (M.lineCollisionGraph bottom).Component →
      ((M.atomBondMultigraph path.bondOrientation).Component ⊕
        {line : M.Line // line ∈ M.atomlessLines}) :=
    Quotient.lift (M.lineBondTag path.bondOrientation)
      (fun _ _ same => M.lineBondTag_eq_of_sameComponent path bottom same)
  have leftInverse : Function.LeftInverse tag source := by
    intro entry
    cases entry with
    | inl component =>
        change M.lineBondTag path.bondOrientation
          (M.lineOfAtom bottom (Quotient.out component)) = Sum.inl component
        rw [M.lineBondTag_eq_atom path _ (Quotient.out component)
          ((M.mem_linesAtAtom _ _).mp
            (M.lineOfAtom_mem_linesAtAtom bottom (Quotient.out component)))]
        exact congrArg Sum.inl (Quotient.out_eq component)
    | inr line =>
        exact M.lineBondTag_eq_atomless path.bondOrientation line
  exact Equiv.ofBijective source
    ⟨leftInverse.injective, M.surjective_lineComponentSource path top bottom⟩

/-- A bond component maps through an actual representative atom's line,
exactly as in the existing surjectivity theorem. -/
theorem lineCollisionComponentEquivBondOrAtomless_inl
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (component : (M.atomBondMultigraph path.bondOrientation).Component) :
    M.lineCollisionComponentEquivBondOrAtomless path top bottom (.inl component) =
      (M.lineCollisionGraph bottom).componentOf
        (M.lineOfAtom bottom (Quotient.out component)) := rfl

/-- An atomless line retains its literal line-component identity. -/
theorem lineCollisionComponentEquivBondOrAtomless_inr
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (line : {line : M.Line // line ∈ M.atomlessLines}) :
    M.lineCollisionComponentEquivBondOrAtomless path top bottom (.inr line) =
      (M.lineCollisionGraph bottom).componentOf line.1 := rfl

/-- Exact component counting includes one additional line-graph component
for every empty end and no fabricated component of an empty atom graph. -/
theorem card_lineCollisionComponent_eq_bondComponent_add_empty
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.lineCollisionGraph bottom).Component =
      Fintype.card (M.atomBondMultigraph path.bondOrientation).Component +
        M.emptyEndEdges.card := by
  classical
  have count := (Fintype.card_congr
    (M.lineCollisionComponentEquivBondOrAtomless path top bottom)).symm
  simpa only [Fintype.card_sum, Fintype.card_coe, M.card_atomlessLines path]
    using count

/-- The actual GLOBAL bond and line/collision multigraphs have equal
circuit rank. The formerly supplied component-count equality is now proved
from actual paths, including the empty-line correction. -/
theorem circuitRank_atomBond_eq_lineCollision_of_linePath
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.atomBondMultigraph path.bondOrientation).circuitRank =
      (M.lineCollisionGraph bottom).circuitRank :=
  M.circuitRank_atomBond_eq_lineCollision path top bottom
    (M.card_lineCollisionComponent_eq_bondComponent_add_empty path top bottom)

end

end Boltzmann.Molecule.RawIncidence
