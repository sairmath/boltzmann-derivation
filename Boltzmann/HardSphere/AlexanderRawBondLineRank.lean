module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Exact raw bond/line circuit-rank correspondence

Atoms on one certified particle line are connected by its actual parent
bonds. Consequently line-graph connectivity reflects raw atom/bond
connectivity wherever atoms exist. The existing component-source map is
therefore a genuine bijection from bond components and isolated atomless
lines onto all line components. Empty ends remain explicit in this
decomposition. Its cardinal identity then gives equality of the two raw
circuit ranks; no equality of cardinalities is used to identify components.

This is a global raw-incidence statement, not yet the per-cluster
C-skeleton or physical trajectory bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics
open Classical

private theorem atomBond_componentOf_eq_of_parentVia
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {edge : M.Edge} {parent child : M.Atom} (via : M.ParentVia edge parent child) :
    (M.atomBondMultigraph hpath.bondOrientation).componentOf parent =
      (M.atomBondMultigraph hpath.bondOrientation).componentOf child := by
  let bond : M.BondEdge := ⟨edge, via.1⟩
  have parentEq := hpath.bondOrientation.eq_parentAtom_of_parentVia via
  have childEq := hpath.bondOrientation.eq_childAtom_of_parentVia via
  apply ((M.atomBondMultigraph hpath.bondOrientation).componentOf_eq_iff _ _).mpr
  apply Relation.EqvGen.rel
  refine ⟨bond, ?_⟩
  change s(hpath.bondOrientation.parentAtom bond, hpath.bondOrientation.childAtom bond) =
    s(parent, child)
  rw [← parentEq, ← childEq]

private theorem traversal_atomBond_componentOf_eq
    {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    ∀ atom ∈ walk.atoms,
      (M.atomBondMultigraph hpath.bondOrientation).componentOf start =
        (M.atomBondMultigraph hpath.bondOrientation).componentOf atom := by
  induction walk with
  | finish serial =>
      intro atom member
      simp only [LineTraversal.atoms, List.mem_cons, List.not_mem_nil, or_false] at member
      subst atom
      rfl
  | @step incoming bond top child parent serial via rest ih =>
      intro atom member
      simp only [LineTraversal.atoms, List.mem_cons] at member
      rcases member with rfl | member
      · rfl
      · exact (atomBond_componentOf_eq_of_parentVia hpath via).symm.trans (ih atom member)

/-- Atoms on one literal line are connected by the genuine parent bonds in
its certified traversal. -/
theorem alexander_atomBond_componentOf_eq_of_atoms_on_line
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {line : M.Line} {a b : M.Atom}
    (first : M.AtomOnLine a line) (second : M.AtomOnLine b line) :
    (M.atomBondMultigraph hpath.bondOrientation).componentOf a =
      (M.atomBondMultigraph hpath.bondOrientation).componentOf b := by
  have firstMember := (M.mem_atomsOnLine line a).mpr first
  have secondMember := (M.mem_atomsOnLine line b).mpr second
  have nonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty] at firstMember
    exact Finset.notMem_empty a firstMember
  obtain ⟨_top, start, walk, _edges, _atoms, exhaustive⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have contained := M.atomsOnLine_subset_traversal_atoms hpath line walk exhaustive
  have firstConnected := traversal_atomBond_componentOf_eq hpath walk a
    (List.mem_toFinset.mp (contained firstMember))
  have secondConnected := traversal_atomBond_componentOf_eq hpath walk b
    (List.mem_toFinset.mp (contained secondMember))
  exact firstConnected.symm.trans secondConnected

private theorem atomOnLine_of_lineGraph_connects
    (M : RawIncidence) (hbottom : M.AtomsHaveTwoBottomPorts)
    {atom : M.Atom} {first second : M.Line}
    (connects : (M.lineCollisionGraph hbottom).Connects atom first second) :
    M.AtomOnLine atom first ∧ M.AtomOnLine atom second := by
  let pair := M.bottomPortPair hbottom atom
  have firstOn : M.AtomOnLine atom (M.lineOfEdge (M.portEdge pair.first)) :=
    ⟨pair.first, ((M.mem_bottomPortsAt atom pair.first).mp pair.first_mem).1, rfl⟩
  have secondOn : M.AtomOnLine atom (M.lineOfEdge (M.portEdge pair.second)) :=
    ⟨pair.second, ((M.mem_bottomPortsAt atom pair.second).mp pair.second_mem).1, rfl⟩
  change s(M.lineOfEdge (M.portEdge pair.first), M.lineOfEdge (M.portEdge pair.second)) =
    s(first, second) at connects
  rcases Sym2.eq_iff.mp connects with ⟨left, right⟩ | ⟨left, right⟩
  · exact ⟨left ▸ firstOn, right ▸ secondOn⟩
  · exact ⟨right ▸ secondOn, left ▸ firstOn⟩

private theorem exists_atomOnLine_of_sameComponent
    (M : RawIncidence) (hbottom : M.AtomsHaveTwoBottomPorts)
    {first second : M.Line}
    (connected : (M.lineCollisionGraph hbottom).SameComponent first second)
    {atom : M.Atom} (member : M.AtomOnLine atom first) :
    ∃ other : M.Atom, M.AtomOnLine other second := by
  by_cases empty : M.atomsOnLine second = ∅
  · have equal := M.eq_of_sameComponent_of_atomsOnLine_eq_empty hbottom connected (Or.inr empty)
    have member' := (M.mem_atomsOnLine first atom).mpr member
    rw [equal, empty] at member'
    exact False.elim (Finset.notMem_empty atom member')
  · obtain ⟨other, belongs⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    exact ⟨other, (M.mem_atomsOnLine second other).mp belongs⟩

/-- Connectivity in the line graph reflects actual bond connectivity for
any atoms carried by the two endpoint lines. -/
theorem alexander_atomBond_componentOf_eq_of_line_sameComponent
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.Line}
    (connected : (M.lineCollisionGraph hbottom).SameComponent first second) :
    ∀ {a b : M.Atom}, M.AtomOnLine a first → M.AtomOnLine b second →
      (M.atomBondMultigraph hpath.bondOrientation).componentOf a =
        (M.atomBondMultigraph hpath.bondOrientation).componentOf b := by
  induction connected with
  | rel first second adjacent =>
      intro a b firstOn secondOn
      obtain ⟨atom, connects⟩ := adjacent
      obtain ⟨atomFirst, atomSecond⟩ := M.atomOnLine_of_lineGraph_connects hbottom connects
      exact (M.alexander_atomBond_componentOf_eq_of_atoms_on_line hpath firstOn atomFirst).trans
        (M.alexander_atomBond_componentOf_eq_of_atoms_on_line hpath atomSecond secondOn)
  | refl line =>
      intro a b firstOn secondOn
      exact M.alexander_atomBond_componentOf_eq_of_atoms_on_line hpath firstOn secondOn
  | symm first second _ ih =>
      intro a b firstOn secondOn
      exact (ih secondOn firstOn).symm
  | trans first middle second firstConnected _ firstIH secondIH =>
      intro a b firstOn secondOn
      obtain ⟨mid, middleOn⟩ := M.exists_atomOnLine_of_sameComponent hbottom firstConnected firstOn
      exact (firstIH firstOn middleOn).trans (secondIH middleOn secondOn)

/-- The existing geometric component-source map, retaining each isolated
atomless line as a separate literal identity. -/
def alexanderLineComponentSource (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.atomBondMultigraph hpath.bondOrientation).Component ⊕
      {line : M.Line // line ∈ M.atomlessLines} → (M.lineCollisionGraph hbottom).Component
  | .inl component => (M.lineCollisionGraph hbottom).componentOf
      (M.lineOfAtom hbottom (Quotient.out component))
  | .inr line => (M.lineCollisionGraph hbottom).componentOf line.1

/-- Actual bond components and isolated atomless lines have distinct images
under the existing line-component source map. -/
theorem alexanderLineComponentSource_injective (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts) :
    Function.Injective (M.alexanderLineComponentSource hpath hbottom) := by
  have noMixed : ∀ (component : (M.atomBondMultigraph hpath.bondOrientation).Component)
      (line : {line : M.Line // line ∈ M.atomlessLines}),
      (M.lineCollisionGraph hbottom).componentOf (M.lineOfAtom hbottom (Quotient.out component)) ≠
        (M.lineCollisionGraph hbottom).componentOf line.1 := by
    intro component line equal
    have empty := (M.mem_atomlessLines line.1).mp line.2
    have sameLine := M.eq_of_componentOf_eq_of_atomsOnLine_eq_empty hbottom empty equal.symm
    have belongs := (M.mem_atomsOnLine _ _).mpr
      ((M.mem_linesAtAtom _ _).mp (M.lineOfAtom_mem_linesAtAtom hbottom (Quotient.out component)))
    rw [← sameLine, empty] at belongs
    exact Finset.notMem_empty _ belongs
  intro first second equal
  cases first with
  | inl first =>
      cases second with
      | inl second =>
          apply congrArg Sum.inl
          have connected := ((M.lineCollisionGraph hbottom).componentOf_eq_iff _ _).mp equal
          have same := M.alexander_atomBond_componentOf_eq_of_line_sameComponent hpath hbottom
            connected
            ((M.mem_linesAtAtom _ _).mp (M.lineOfAtom_mem_linesAtAtom hbottom (Quotient.out first)))
            ((M.mem_linesAtAtom _ _).mp (M.lineOfAtom_mem_linesAtAtom hbottom (Quotient.out second)))
          exact (Quotient.out_eq first).symm.trans (same.trans (Quotient.out_eq second))
      | inr second => exact False.elim (noMixed first second equal)
  | inr first =>
      cases second with
      | inl second => exact False.elim (noMixed second first equal.symm)
      | inr second =>
          apply congrArg Sum.inr
          apply Subtype.ext
          exact M.eq_of_componentOf_eq_of_atomsOnLine_eq_empty hbottom
            ((M.mem_atomlessLines first.1).mp first.2) equal

/-- Genuine component equivalence obtained from incidence connectivity,
before any component cardinality is calculated. -/
def alexanderLineComponentEquiv (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    ((M.atomBondMultigraph hpath.bondOrientation).Component ⊕
      {line : M.Line // line ∈ M.atomlessLines}) ≃ (M.lineCollisionGraph hbottom).Component :=
  Equiv.ofBijective (M.alexanderLineComponentSource hpath hbottom)
    ⟨M.alexanderLineComponentSource_injective hpath hbottom,
      M.surjective_lineComponentSource hpath htop hbottom⟩

/-- Exact component count, with every isolated empty end retained. -/
theorem alexander_card_lineComponent_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.lineCollisionGraph hbottom).Component =
      Fintype.card (M.atomBondMultigraph hpath.bondOrientation).Component + M.emptyEndEdges.card := by
  simpa only [Fintype.card_sum, Fintype.card_coe, M.card_atomlessLines hpath] using
    (Fintype.card_congr (M.alexanderLineComponentEquiv hpath htop hbottom)).symm

/-- The global raw atom/bond and line/atom circuit ranks agree exactly,
derived from genuine component correspondence and certified path counts. -/
theorem alexander_circuitRank_atomBond_eq_lineCollision (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.atomBondMultigraph hpath.bondOrientation).circuitRank =
      (M.lineCollisionGraph hbottom).circuitRank :=
  M.circuitRank_atomBond_eq_lineCollision hpath htop hbottom
    (M.alexander_card_lineComponent_eq hpath htop hbottom)

end Boltzmann.Molecule.RawIncidence
