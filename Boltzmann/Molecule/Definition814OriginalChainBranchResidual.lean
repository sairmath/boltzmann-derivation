module

public import Boltzmann.Molecule.Definition814OriginalVectorMeasure
public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor
public import Boltzmann.Molecule.Cutting.OvSegmentIndexedEndpoints

/-!
# Exact original internal-chain coordinates in the printed O residuals

The source is the locked paper, Definition 7.3 and Proposition 8.14,
printed pages 64--67 and 72--74. The complete contexts were read and
page 73 was inspected visually. A high-to-low bond neighbor is a literal
serial branch of one original O-atom. The branch coordinate is retained:
there is no removal of a whole atom's vector block by testing its kind.

The printed residual is top minus bottom, hence the NEGATIVE of the
child-minus-parent increment in (8.5). Its zero set is the same equality,
without asserting equality of differently oriented residual functions.
The global consumed-coordinate mask is the actual image of all original
affected-class neighbor indices. Its map is proved injective, so no atom
branch occurs twice. Inherited-end branches are excluded because BOTH
edges of a consumed coordinate are original bonds.

These are exact coordinate and support statements only. No remaining
radial or C-atom singular factor is replaced by an ordinary density, and
no complete Proposition 8.14 operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalChainBranchResidual

open Classical AffectedSegmentPorts GeneralCutStarData GeneralCutPhaseReader

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem bond_of_opposite_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {bottom top : M.Atom}
    (bottomIncidence : M.EdgeAtAtomOnSide bottom .bottom edge)
    (topIncidence : M.EdgeAtAtomOnSide top .top edge) : M.edgeForm edge = .bond := by
  rcases (M.edgeAtAtomOnSide_iff bottom .bottom edge).mp bottomIncidence with
    ⟨bottomPort, _, bottomSide, bottomEdge⟩
  rcases (M.edgeAtAtomOnSide_iff top .top edge).mp topIncidence with
    ⟨topPort, _, topSide, topEdge⟩
  have bottomMember := (M.mem_portsOfEdge edge bottomPort).mpr bottomEdge
  have topMember := (M.mem_portsOfEdge edge topPort).mpr topEdge
  cases form : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have same := (Finset.card_eq_one_iff_existsUnique.mp
        (hpath.nonemptyEndArity edge status form)).unique bottomMember topMember
      subst topPort
      simp [bottomSide] at topSide
  | emptyEnd =>
      rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity form] at bottomMember
      simp at bottomMember

private theorem filter_bonds_isChain (hpath : M.LinePathWellFormed)
    (edges : List M.Edge) (chain : edges.IsChain M.OSerialNext) :
    (edges.filter fun edge => M.edgeForm edge = .bond).IsChain M.OSerialNext := by
  induction edges with
  | nil => simp
  | cons first rest ih =>
      by_cases firstBond : M.edgeForm first = .bond
      · cases rest with
        | nil => simp [firstBond]
        | cons second tail =>
            have parts := List.isChain_cons_cons.mp chain
            by_cases secondBond : M.edgeForm second = .bond
            · have remaining := ih parts.2
              simpa [firstBond, secondBond, List.isChain_cons_cons] using
                And.intro parts.1 remaining
            · cases tail with
              | nil => simp [firstBond, secondBond]
              | cons third after =>
                  have next := (List.isChain_cons_cons.mp parts.2).1
                  exact False.elim (secondBond (bond_of_opposite_incidence hpath
                    (M.serialAt_oSerialAtom next).1
                    (M.serialAt_oSerialAtom parts.1).2.1))
      · simpa [firstBond] using ih chain.tail

/-- Removing inherited end edges does not skip an internal O transition:
every edge with a predecessor and successor is necessarily a bond. -/
theorem bondEdgesHighToLow_isChain (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) :
    (bondEdgesHighToLow segment).IsChain (fun upper lower => M.OSerialNext lower upper) := by
  rw [bondEdgesHighToLow, List.filter_reverse]
  exact List.isChain_reverse.mpr (filter_bonds_isChain hpath segment.edges segment.chain)

/-- The literal index set of INTERNAL bond neighbors; zero and one bond
both give the empty index set, with no invented anchor. -/
abbrev Neighbor (segment : M.OvSegment) := Fin ((bondEdgesHighToLow segment).length - 1)

def upperBond (segment : M.OvSegment) (index : Neighbor segment) : OriginalBond segment :=
  bondIndexEquiv segment ⟨index.val, by have := index.isLt; omega⟩

def lowerBond (segment : M.OvSegment) (index : Neighbor segment) : OriginalBond segment :=
  bondIndexEquiv segment ⟨index.val + 1, by have := index.isLt; omega⟩

/-- This is genuine original serial incidence, not inferred from an atom
count or supplied as a separate compatibility assumption. -/
theorem neighbor_oSerialNext (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (index : Neighbor segment) :
    M.OSerialNext (lowerBond segment index).val.val (upperBond segment index).val.val := by
  exact (bondEdgesHighToLow_isChain hpath segment).getElem index.val
    (by have := index.isLt; omega)

/-- `false` is the first displayed serial branch; `true` is the second. -/
def branchBottomEdge (presentations : M.Definition73AtomBranchPresentationFamily)
    (coordinate : M.Atom × Bool) : M.Edge :=
  if coordinate.2 then M.portEdge (presentations coordinate.1).bottomSecond
  else M.portEdge (presentations coordinate.1).bottomFirst

def branchTopEdge (presentations : M.Definition73AtomBranchPresentationFamily)
    (coordinate : M.Atom × Bool) : M.Edge :=
  if coordinate.2 then M.portEdge (presentations coordinate.1).topSecond
  else M.portEdge (presentations coordinate.1).topFirst

private theorem serialAt_presentation_pair {atom : M.Atom} {bottom top : M.Port}
    (serial : M.Definition73SerialPairAt atom bottom top) :
    M.SerialAt atom (M.portEdge bottom) (M.portEdge top) := by
  refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨top, ((M.mem_topPortsAt atom top).mp serial.2.1).1,
    ((M.mem_topPortsAt atom top).mp serial.2.1).2, rfl⟩

private theorem exists_branch_of_serial (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {atom : M.Atom} {bottom top : M.Edge} (serial : M.SerialAt atom bottom top) :
    ∃ branch : Bool, branchBottomEdge presentations (atom, branch) = bottom ∧
      branchTopEdge presentations (atom, branch) = top := by
  obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
    (M.edgeAtAtomOnSide_iff atom .bottom bottom).mp serial.1
  have member := (M.mem_bottomPortsAt atom port).mpr ⟨atomEq, sideEq⟩
  rcases (presentations atom).bottom_exhaustive port member with first | second
  · have lowerEq : bottom = M.portEdge (presentations atom).bottomFirst := by
      rw [← edgeEq, first]
    have edges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge bottom) rfl (by rw [lowerEq]) serial
      (serialAt_presentation_pair (presentations atom).first_serial)
    exact ⟨false, edges.1.symm, edges.2.symm⟩
  · have lowerEq : bottom = M.portEdge (presentations atom).bottomSecond := by
      rw [← edgeEq, second]
    have edges := M.serialAt_edges_eq_of_same_atom_line hpath
      (line := M.lineOfEdge bottom) rfl (by rw [lowerEq]) serial
      (serialAt_presentation_pair (presentations atom).second_serial)
    exact ⟨true, edges.1.symm, edges.2.symm⟩

def neighborAtom (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (index : Neighbor segment) : M.Atom :=
  M.oSerialAtom (neighbor_oSerialNext hpath segment index)

def neighborBranch (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment) : Bool :=
  (exists_branch_of_serial hpath presentations
    (M.serialAt_oSerialAtom (neighbor_oSerialNext hpath segment index))).choose

def neighborCoordinate (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment) : M.Atom × Bool :=
  (neighborAtom hpath segment index, neighborBranch hpath presentations segment index)

/-- Kind, bottom identity and top identity all follow from the source
chain and its actual branch presentation. The branch order is unchanged. -/
theorem neighborCoordinate_spec (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment) :
    M.atomKind (neighborCoordinate hpath presentations segment index).1 = .O ∧
      branchBottomEdge presentations (neighborCoordinate hpath presentations segment index) =
        (lowerBond segment index).val.val ∧
      branchTopEdge presentations (neighborCoordinate hpath presentations segment index) =
        (upperBond segment index).val.val :=
  ⟨M.oSerialAtom_kind (neighbor_oSerialNext hpath segment index),
    (exists_branch_of_serial hpath presentations
      (M.serialAt_oSerialAtom (neighbor_oSerialNext hpath segment index))).choose_spec⟩

/-- Read just the selected literal branch of the existing printed residual;
the other vector branch and scalar radius are not discarded by atom kind. -/
def branchPrintedResidual (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (coordinate : M.Atom × Bool) : PhasePoint d :=
  if coordinate.2 then
    (definition73AllEdgeLiteralPrintedResidual presentations epsilon state coordinate.1).1.2
  else (definition73AllEdgeLiteralPrintedResidual presentations epsilon state coordinate.1).1.1

theorem branchPrintedResidual_of_overlap
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (coordinate : M.Atom × Bool) (kind : M.atomKind coordinate.1 = .O) :
    branchPrintedResidual presentations epsilon state coordinate =
      state.1 (branchTopEdge presentations coordinate) -
        state.1 (branchBottomEdge presentations coordinate) := by
  rcases coordinate with ⟨atom, branch⟩
  cases branch <;> simp only [branchPrintedResidual, branchTopEdge, branchBottomEdge,
    Bool.false_eq_true, ite_false, ite_true, definition73AllEdgeLiteralPrintedResidual,
    kind, definition73PrintedVectorResidual,
    RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair] <;> rfl

/-- Exact orientation: (7.4)'s top-minus-bottom residual is the negative
of (8.5)'s child-minus-parent increment, not that increment itself. -/
theorem neighborPrintedResidual_eq_neg_increment (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    branchPrintedResidual presentations epsilon state
        (neighborCoordinate hpath presentations segment index) =
      -(state.1 (lowerBond segment index).val.val -
        state.1 (upperBond segment index).val.val) := by
  have spec := neighborCoordinate_spec hpath presentations segment index
  rw [branchPrintedResidual_of_overlap presentations epsilon state _ spec.1,
    spec.2.1, spec.2.2, neg_sub]

theorem neighborPrintedResidual_eq_zero_iff (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (segment : M.OvSegment) (index : Neighbor segment)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    branchPrintedResidual presentations epsilon state
        (neighborCoordinate hpath presentations segment index) = 0 ↔
      state.1 (lowerBond segment index).val.val =
        state.1 (upperBond segment index).val.val := by
  rw [neighborPrintedResidual_eq_neg_increment, neg_eq_zero, sub_eq_zero]

/-- All actual internal neighbors in all affected ORIGINAL maximal classes.
The count is the literal original bond count minus one, not an atom count. -/
abbrev AffectedNeighbor (hpath : M.LinePathWellFormed) (selection : Finset M.Atom) :=
  Σ edgeClass : AffectedOriginalClass hpath selection,
    Neighbor (canonicalOriginalSegment hpath edgeClass.val)

def affectedNeighborCoordinate (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (neighbor : AffectedNeighbor hpath selection) : M.Atom × Bool :=
  neighborCoordinate hpath presentations
    (canonicalOriginalSegment hpath neighbor.1.val) neighbor.2

/-- There are no duplicated printed branch factors, even when the two
different serial branches of an O-atom lie in two affected classes. -/
theorem affectedNeighborCoordinate_injective (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    Function.Injective (affectedNeighborCoordinate hpath presentations selection) := by
  rintro ⟨firstClass, firstIndex⟩ ⟨secondClass, secondIndex⟩ same
  have firstSpec := neighborCoordinate_spec hpath presentations
    (canonicalOriginalSegment hpath firstClass.val) firstIndex
  have secondSpec := neighborCoordinate_spec hpath presentations
    (canonicalOriginalSegment hpath secondClass.val) secondIndex
  have upperSame := congrArg (branchTopEdge presentations) same
  change branchTopEdge presentations (neighborCoordinate hpath presentations
      (canonicalOriginalSegment hpath firstClass.val) firstIndex) =
    branchTopEdge presentations (neighborCoordinate hpath presentations
      (canonicalOriginalSegment hpath secondClass.val) secondIndex) at upperSame
  rw [firstSpec.2.2, secondSpec.2.2] at upperSame
  have starSame : originalStarBlockEquiv hpath selection
      (Sum.inr ⟨firstClass, upperBond (canonicalOriginalSegment hpath firstClass.val) firstIndex⟩) =
      originalStarBlockEquiv hpath selection
      (Sum.inr ⟨secondClass, upperBond (canonicalOriginalSegment hpath secondClass.val) secondIndex⟩) :=
    Subtype.ext upperSame
  have tagged := Sum.inr.inj ((originalStarBlockEquiv hpath selection).injective starSame)
  have classes : firstClass = secondClass := congrArg Sigma.fst tagged
  subst secondClass
  have bonds := eq_of_heq (Sigma.mk.inj tagged).2
  have indices := (bondIndexEquiv (canonicalOriginalSegment hpath firstClass.val)).injective bonds
  have indexEq : firstIndex = secondIndex := Fin.ext
    (congrArg (fun index : Fin
      (bondEdgesHighToLow (canonicalOriginalSegment hpath firstClass.val)).length => index.val) indices)
  subst secondIndex
  rfl

/-- The consumed mask selects literal atom-and-branch coordinates. Its
definition is the image of the actual incidence/order map, never all O-atoms. -/
def consumedBranches (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    Set (M.Atom × Bool) :=
  Set.range (affectedNeighborCoordinate hpath presentations selection)

/-- Exact global coordinate equivalence, with no duplicate branch occurrence. -/
def affectedNeighborEquivConsumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    AffectedNeighbor hpath selection ≃
      {coordinate : M.Atom × Bool // coordinate ∈ consumedBranches hpath presentations selection} :=
  Equiv.ofInjective (affectedNeighborCoordinate hpath presentations selection)
    (affectedNeighborCoordinate_injective hpath presentations selection)

/-- Every coordinate consumed by the chain is an O branch with TWO
original bonds. No inherited-end branch belongs to this mask. -/
theorem consumedBranches_spec (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    {coordinate : M.Atom × Bool}
    (member : coordinate ∈ consumedBranches hpath presentations selection) :
    M.atomKind coordinate.1 = .O ∧
      M.edgeForm (branchBottomEdge presentations coordinate) = .bond ∧
      M.edgeForm (branchTopEdge presentations coordinate) = .bond := by
  obtain ⟨⟨edgeClass, index⟩, rfl⟩ := member
  have spec := neighborCoordinate_spec hpath presentations
    (canonicalOriginalSegment hpath edgeClass.val) index
  refine ⟨spec.1, ?_, ?_⟩
  · rw [affectedNeighborCoordinate, spec.2.1]
    exact (lowerBond (canonicalOriginalSegment hpath edgeClass.val) index).val.property
  · rw [affectedNeighborCoordinate, spec.2.2]
    exact (upperBond (canonicalOriginalSegment hpath edgeClass.val) index).val.property

/-- The chain's exact zero equations are exactly the consumed literal
printed coordinates; scalar contact and every unconsumed branch stay outside. -/
theorem consumedBranches_zero_iff_neighbors (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∀ coordinate ∈ consumedBranches hpath presentations selection,
      branchPrintedResidual presentations epsilon state coordinate = 0) ↔
    (∀ neighbor : AffectedNeighbor hpath selection,
      state.1 (lowerBond (canonicalOriginalSegment hpath neighbor.1.val) neighbor.2).val.val =
      state.1 (upperBond (canonicalOriginalSegment hpath neighbor.1.val) neighbor.2).val.val) := by
  constructor
  · intro zero neighbor
    exact (neighborPrintedResidual_eq_zero_iff hpath presentations _ _ epsilon state).mp
      (zero _ ⟨neighbor, rfl⟩)
  · rintro equal coordinate ⟨neighbor, rfl⟩
    exact (neighborPrintedResidual_eq_zero_iff hpath presentations _ _ epsilon state).mpr
      (equal neighbor)

private theorem phase_eq_of_chain {edges : List M.Edge}
    (phases : M.Edge → PhasePoint d)
    (chain : edges.IsChain (fun first second => phases first = phases second)) :
    ∀ first ∈ edges, ∀ second ∈ edges, phases first = phases second := by
  induction edges with
  | nil => simp
  | cons head tail ih =>
      cases tail with
      | nil => simp
      | cons following rest =>
          have parts := List.isChain_cons_cons.mp chain
          have remaining := ih parts.2
          have headEq : ∀ edge ∈ following :: rest, phases head = phases edge := by
            intro edge member
            exact parts.1.trans (remaining following (by simp) edge member)
          intro first firstMember second secondMember
          rcases List.mem_cons.mp firstMember with firstEq | firstMember
          · rcases List.mem_cons.mp secondMember with secondEq | secondMember
            · exact (congrArg phases firstEq).trans (congrArg phases secondEq).symm
            · exact (congrArg phases firstEq).trans (headEq second secondMember)
          · rcases List.mem_cons.mp secondMember with secondEq | secondMember
            · exact (headEq first firstMember).symm.trans (congrArg phases secondEq).symm
            · exact remaining first firstMember second secondMember

/-- The actual bond diagonal is equivalent to just its original internal
neighbor equations, including the vacuous zero- and one-bond cases. -/
theorem originalBondDiagonal_iff_neighbors (segment : M.OvSegment)
    (phases : M.Edge → PhasePoint d) :
    (∀ first second : OriginalBond segment, phases first.val.val = phases second.val.val) ↔
      (∀ index : Neighbor segment,
        phases (lowerBond segment index).val.val = phases (upperBond segment index).val.val) := by
  constructor
  · intro diagonal index
    exact diagonal _ _
  · intro neighbors first second
    have chain : (bondEdgesHighToLow segment).IsChain
        (fun upper lower => phases upper = phases lower) := by
      apply List.isChain_iff_getElem.mpr
      intro index bound
      exact (neighbors ⟨index, by omega⟩).symm
    exact phase_eq_of_chain phases chain first.val.val
      ((bond_mem_bondEdgesHighToLow segment first.val).mpr first.property) second.val.val
      ((bond_mem_bondEdgesHighToLow segment second.val).mpr second.property)

/-- Exact bridge to the EXISTING support predicate of the vector-only
chain measure, with all original classes and printed branch labels retained. -/
theorem consumedBranches_zero_iff_originalAffectedBondDiagonal
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (∀ coordinate ∈ consumedBranches hpath presentations selection,
      branchPrintedResidual presentations epsilon state coordinate = 0) ↔
      OriginalAffectedBondDiagonal hpath selection d state.1 := by
  rw [consumedBranches_zero_iff_neighbors]
  constructor
  · intro neighbors edgeClass
    apply (originalBondDiagonal_iff_neighbors
      (canonicalOriginalSegment hpath edgeClass.val) state.1).mpr
    intro index
    exact neighbors ⟨edgeClass, index⟩
  · intro diagonal neighbor
    exact diagonal neighbor.1 _ _

/-- With no internal neighbors anywhere, the consumed coordinate set is
empty. This includes an empty affected-class carrier and one-bond classes. -/
theorem consumedBranches_eq_empty_of_no_neighbors (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (small : ∀ edgeClass : AffectedOriginalClass hpath selection,
      (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length ≤ 1) :
    consumedBranches hpath presentations selection = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro coordinate ⟨⟨edgeClass, index⟩, _⟩
  have bound := index.isLt
  have size := small edgeClass
  omega

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalChainBranchResidual
