module

public import Boltzmann.HardSphere.Equation588TaggedLinePushout

/-!
# Matched-end replacement boundary for equation (5.88)

The merge preceding equation (5.88), printed pages 57--58, matches the top
end of each left root line with the bottom end of its same-labeled line in
the next selected one-layer piece.  This file retains each adjacent interface
occurrence and its separate left-top and right-bottom roles.  Hence an empty
end may support two role occurrences without collapsing their interface data.

An interface occurrence is not an actual bond.  The exact eligibility
boundary proves that the two source roles provide the two oriented atomic
ports required by a bond if and only if both matched ends are nonempty.
Only eligible occurrences receive the `EligibleInterfaceBond` name.

The candidate replacement-slot tail retains owners and literal line labels,
but supplies no edge form and constructs no `RawIncidence`.  In particular,
when an empty middle line participates in two adjacent interfaces, this file
proves that both naive per-interface bond realizations are obstructed.
Empty-run compression is not constructed or claimed.  Atom carriers, global
port redirection, `portAtom`, line paths, lifespans, and the equation-(5.88)
merged molecule remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- A lower piece index which has a literal next positive piece. -/
abbrev Equation588AdjacentInterfaceIndex
    {parameters : Proposition325Parameters}
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  {current : PositiveCumulantLayerIndex ell.1 // current.1 < ell.1}

/-- The unique positive piece immediately above an adjacent-interface index. -/
def equation588AdjacentInterfaceNext
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L}
    (interface : Equation588AdjacentInterfaceIndex ell) :
  PositiveCumulantLayerIndex ell.1 :=
  ⟨interface.1.1 + 1, Finset.mem_Icc.mpr
    ⟨Nat.succ_le_succ (Nat.zero_le interface.1.1),
      Nat.succ_le_iff.mpr interface.2⟩⟩

@[simp] theorem equation588AdjacentInterfaceNext_value
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L}
    (interface : Equation588AdjacentInterfaceIndex ell) :
    (equation588AdjacentInterfaceNext interface).1 =
      interface.1.1 + 1 :=
  rfl

theorem equation588AdjacentInterface_succ_next
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L}
    (interface : Equation588AdjacentInterfaceIndex ell) :
    interface.1.1 + 1 =
      (equation588AdjacentInterfaceNext interface).1 :=
  rfl

/-- One interface occurrence for every root line of every nonterminal piece.
The adjacent pair is canonical, so proof witnesses cannot duplicate an
occurrence.  This carrier is not asserted to be a valid bond carrier. -/
abbrev Equation588InterfaceOccurrence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Σ interface : Equation588AdjacentInterfaceIndex ell,
    RootLine (sequence.pieces interface.1).1.data.layers

noncomputable instance equation588InterfaceOccurrenceFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588InterfaceOccurrence sequence) :=
  Fintype.ofFinite _

/-- Explicit finite-identity bridge for interface occurrences.  This does
not give them an `EdgeForm`. -/
def equation588InterfaceOccurrenceEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588InterfaceOccurrence sequence ≃
      Identity .edge (Fintype.card (Equation588InterfaceOccurrence sequence)) :=
  (Fintype.equivFin (Equation588InterfaceOccurrence sequence)).trans
    Identity.equivFin.symm

/-- The two distinct source-end roles retained by one interface occurrence.
No bond is present before the eligibility boundary. -/
inductive Equation588MatchedEndRoleTag where
  | leftTop
  | rightBottom
  deriving DecidableEq, Fintype, Repr

/-- A role occurrence retains both its interface identity and whether it is
the lower piece's top end or the upper piece's bottom end. -/
abbrev Equation588MatchedEndRole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Equation588InterfaceOccurrence sequence ×
    Equation588MatchedEndRoleTag

/-- All source edges, tagged by their selected piece. -/
abbrev Equation588TaggedEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Edge

/-- All source ports, tagged by their selected piece. -/
abbrev Equation588TaggedPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Port

/-- Tagged source edge incident to a tagged source port. -/
def equation588TaggedPortEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (port : Equation588TaggedPort sequence) :
    Equation588TaggedEdge sequence :=
  ⟨port.1, (sequence.pieces port.1).1.data.incidence.portEdge port.2⟩

/-- Local side retained by a tagged source port. -/
def equation588TaggedPortSide
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (port : Equation588TaggedPort sequence) : Side :=
  (sequence.pieces port.1).1.data.incidence.portSide port.2

/-- The exact left root top end belonging to a fresh interface. -/
def equation588InterfaceLeftTopEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    RootTopEnd (sequence.pieces interface.1.1).1 :=
  rootLineEquivRootTopEnd (sequence.pieces interface.1.1).1 interface.2

/-- The exact matched right bottom end obtained through the registered
adjacent-interface end equivalence. -/
def equation588InterfaceRightBottomEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    LinesLabeledByBottomEnd
      (sequence.pieces
        (equation588AdjacentInterfaceNext interface.1)).1
      (sequence.roots
        (equation587CurrentRootIndex interface.1.1)) :=
  sequence.interfaceEndEquiv interface.1.1
    (equation588AdjacentInterfaceNext interface.1)
    (equation588AdjacentInterface_succ_next interface.1)
    (equation588InterfaceLeftTopEnd sequence interface)

/-- Forget a role occurrence to its tagged source edge.  This function is
deliberately not asserted injective: an empty edge may support two roles. -/
def equation588MatchedEndRoleSource
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588MatchedEndRole sequence →
      Equation588TaggedEdge sequence
  | ⟨interface, .leftTop⟩ =>
      ⟨interface.1.1,
        (equation588InterfaceLeftTopEnd sequence interface).1.1⟩
  | ⟨interface, .rightBottom⟩ =>
      ⟨equation588AdjacentInterfaceNext interface.1,
        (equation588InterfaceRightBottomEnd sequence interface).1.1⟩

/-- The source edge of the left role is literally a top end in the lower
piece. -/
theorem equation588MatchedEndRoleSource_leftTop_isTopEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    (sequence.pieces interface.1.1).1.data.incidence.IsTopEnd
      (equation588MatchedEndRoleSource sequence
        ⟨interface, .leftTop⟩).2 :=
  (equation588InterfaceLeftTopEnd sequence interface).1.2

/-- The source edge of the right role is literally a bottom end in the upper
piece. -/
theorem equation588MatchedEndRoleSource_rightBottom_isBottomEnd
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    (sequence.pieces
        (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.IsBottomEnd
      (equation588MatchedEndRoleSource sequence
        ⟨interface, .rightBottom⟩).2 :=
  (equation588InterfaceRightBottomEnd sequence interface).1.2

/-- The tagged particle-line owner of a tagged source edge. -/
def equation588TaggedEdgeOwner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588TaggedEdge sequence) :
    Equation588TaggedLine sequence :=
  ⟨edge.1, (sequence.pieces edge.1).1.data.incidence.lineOfEdge edge.2⟩

/-- Edge form of a tagged source edge, with the piece dependency retained. -/
def equation588TaggedEdgeForm
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588TaggedEdge sequence) : EdgeForm :=
  (sequence.pieces edge.1).1.data.incidence.edgeForm edge.2

/-- Both source roles of an interface have this one pushout-line owner. -/
def equation588InterfaceOccurrenceOwner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    Equation588PushoutLine sequence :=
  equation588PushoutLineMk sequence
    ⟨interface.1.1, interface.2.1⟩

/-- The lower top-end role maps to the fresh bond's exact pushout-line
owner. -/
theorem equation588MatchedEndRoleSource_leftTop_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence
          (equation588MatchedEndRoleSource sequence
            ⟨interface, .leftTop⟩)) =
      equation588InterfaceOccurrenceOwner sequence interface := by
  apply congrArg (equation588PushoutLineMk sequence)
  apply Sigma.ext
  · rfl
  · exact heq_of_eq
      ((sequence.pieces interface.1.1).1.wellFormed.lineEndWellFormed
        |>.lineOfEdge_topEndOf interface.2.1)

/-- The upper bottom-end role maps through the adjacent line interface to the
same exact pushout-line owner. -/
theorem equation588MatchedEndRoleSource_rightBottom_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence
          (equation588MatchedEndRoleSource sequence
            ⟨interface, .rightBottom⟩)) =
      equation588InterfaceOccurrenceOwner sequence interface := by
  rw [show equation588TaggedEdgeOwner sequence
      (equation588MatchedEndRoleSource sequence
        ⟨interface, .rightBottom⟩) =
      ⟨equation588AdjacentInterfaceNext interface.1,
        (sequence.interfaceLineEquiv interface.1.1
          (equation588AdjacentInterfaceNext interface.1)
          (equation588AdjacentInterface_succ_next interface.1)
          interface.2).1⟩ by
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (by
        change (sequence.pieces
            (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.lineOfEdge
              ((sequence.interfaceEndEquiv interface.1.1
                (equation588AdjacentInterfaceNext interface.1)
                (equation588AdjacentInterface_succ_next interface.1)
                (equation588InterfaceLeftTopEnd sequence interface)).1) =
          (sequence.interfaceLineEquiv interface.1.1
            (equation588AdjacentInterfaceNext interface.1)
            (equation588AdjacentInterface_succ_next interface.1)
            interface.2).1
        unfold Section15StructuralSequence.interfaceEndEquiv
        rw [adjacentInterfaceEndEquiv_owner]
        unfold Section15StructuralSequence.interfaceLineEquiv
        congr 2
        exact (rootLineEquivRootTopEnd
          (sequence.pieces interface.1.1).1).symm_apply_apply interface.2)]
  exact (equation588PushoutLineMk_interface_eq sequence interface.1.1
    (equation588AdjacentInterfaceNext interface.1)
    (equation588AdjacentInterface_succ_next interface.1)
    interface.2).symm

/-- Each role's source owner has exactly the label inherited by its interface-occurrence
owner. -/
theorem equation588MatchedEndRoleSource_owner_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (role : Equation588MatchedEndRole sequence) :
    equation588PushoutLineLabel sequence
        (equation588InterfaceOccurrenceOwner sequence role.1) =
      equation588TaggedLineLabel sequence
        (equation588TaggedEdgeOwner sequence
          (equation588MatchedEndRoleSource sequence role)) := by
  cases role with
  | mk interface roleTag =>
      cases roleTag with
      | leftTop =>
          rw [← equation588MatchedEndRoleSource_leftTop_owner
            sequence interface]
          exact equation588PushoutLineLabel_mk _ _
      | rightBottom =>
          rw [← equation588MatchedEndRoleSource_rightBottom_owner
            sequence interface]
          exact equation588PushoutLineLabel_mk _ _

/-! ## Exact bond-eligibility boundary -/

/-- For any certified end edge, its source port fiber has cardinality one
exactly when the end is nonempty.  This combines the two separate Definition
3.1 arity clauses; it does not infer a termwise fact from a total count. -/
theorem equation588_end_ports_card_eq_one_iff_not_empty
    (incidence : RawIncidence)
    (hnonempty : incidence.NonemptyEndsHaveOnePort)
    (hempty : incidence.EmptyEndsHaveNoPorts)
    (edge : incidence.Edge) (hend : edge ∈ incidence.endEdges) :
    (incidence.portsOfEdge edge).card = 1 ↔
      incidence.edgeForm edge ≠ .emptyEnd := by
  cases hform : incidence.edgeForm edge with
  | bond =>
      have hfalse : False := by
        simpa [hform] using (incidence.mem_endEdges edge).mp hend
      exact hfalse.elim
  | nonemptyEnd status =>
      rw [hnonempty edge status hform]
      simp
  | emptyEnd =>
      rw [hempty edge hform]
      simp

/-- For any certified end edge, its source port fiber is empty exactly when
the end itself is empty. -/
theorem equation588_end_ports_card_eq_zero_iff_empty
    (incidence : RawIncidence)
    (hnonempty : incidence.NonemptyEndsHaveOnePort)
    (hempty : incidence.EmptyEndsHaveNoPorts)
    (edge : incidence.Edge) (hend : edge ∈ incidence.endEdges) :
    (incidence.portsOfEdge edge).card = 0 ↔
      incidence.edgeForm edge = .emptyEnd := by
  cases hform : incidence.edgeForm edge with
  | bond =>
      have hfalse : False := by
        simpa [hform] using (incidence.mem_endEdges edge).mp hend
      exact hfalse.elim
  | nonemptyEnd status =>
      rw [hnonempty edge status hform]
      simp
  | emptyEnd =>
      rw [hempty edge hform]
      simp

/-- A certified end which is not empty has one of the two literal nonempty
end statuses. -/
theorem equation588_nonemptyEndForm_of_end_of_not_empty
    (incidence : RawIncidence) (edge : incidence.Edge)
    (hend : edge ∈ incidence.endEdges)
    (hnotEmpty : incidence.edgeForm edge ≠ .emptyEnd) :
    ∃ status : EndStatus,
      incidence.edgeForm edge = .nonemptyEnd status := by
  cases hform : incidence.edgeForm edge with
  | bond =>
      have hfalse : False := by
        simpa [hform] using (incidence.mem_endEdges edge).mp hend
      exact hfalse.elim
  | nonemptyEnd status => exact ⟨status, rfl⟩
  | emptyEnd => exact False.elim (hnotEmpty hform)

/-- Necessary and sufficient source-port eligibility for a per-interface
bond candidate: both matched source ends are nonempty.  This predicate alone
does not construct an edge or `RawIncidence`. -/
def Equation588InterfaceEndpointsNonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) : Prop :=
  (sequence.pieces interface.1.1).1.data.incidence.edgeForm
        (equation588InterfaceLeftTopEnd sequence interface).1.1 ≠
      .emptyEnd ∧
    (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.edgeForm
        (equation588InterfaceRightBottomEnd sequence interface).1.1 ≠
      .emptyEnd

/-- Literal number of existing source ports supplied by the two matched end
roles.  The sum is over the two pointwise fibers, not an aggregate molecule
identity. -/
def equation588InterfaceSourcePortCount
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) : ℕ :=
  ((sequence.pieces interface.1.1).1.data.incidence.portsOfEdge
      (equation588InterfaceLeftTopEnd sequence interface).1.1).card +
    ((sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portsOfEdge
      (equation588InterfaceRightBottomEnd sequence interface).1.1).card

/-- The lower top role contributes one source port exactly when its end is
nonempty. -/
theorem equation588Interface_left_ports_card_eq_one_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    ((sequence.pieces interface.1.1).1.data.incidence.portsOfEdge
        (equation588InterfaceLeftTopEnd sequence interface).1.1).card = 1 ↔
      (sequence.pieces interface.1.1).1.data.incidence.edgeForm
          (equation588InterfaceLeftTopEnd sequence interface).1.1 ≠
        .emptyEnd := by
  let M := (sequence.pieces interface.1.1).1
  apply equation588_end_ports_card_eq_one_iff_not_empty
    M.data.incidence M.wellFormed.nonemptyEndsHaveOnePort
      M.wellFormed.emptyEndsHaveNoPorts
  exact (M.data.incidence.mem_topEndEdges
    (equation588InterfaceLeftTopEnd sequence interface).1.1).mp
      (equation588InterfaceLeftTopEnd sequence interface).1.2 |>.1

/-- The upper bottom role contributes one source port exactly when its end is
nonempty. -/
theorem equation588Interface_right_ports_card_eq_one_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    ((sequence.pieces
        (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portsOfEdge
        (equation588InterfaceRightBottomEnd sequence interface).1.1).card = 1 ↔
      (sequence.pieces
        (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.edgeForm
          (equation588InterfaceRightBottomEnd sequence interface).1.1 ≠
        .emptyEnd := by
  let M := (sequence.pieces
    (equation588AdjacentInterfaceNext interface.1)).1
  apply equation588_end_ports_card_eq_one_iff_not_empty
    M.data.incidence M.wellFormed.nonemptyEndsHaveOnePort
      M.wellFormed.emptyEndsHaveNoPorts
  exact (M.data.incidence.mem_bottomEndEdges
    (equation588InterfaceRightBottomEnd sequence interface).1.1).mp
      (equation588InterfaceRightBottomEnd sequence interface).1.2 |>.1

/-- The two matched roles supply the two ports required by a Definition-3.1
bond if and only if both source ends are nonempty. -/
theorem equation588InterfaceSourcePortCount_eq_two_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588InterfaceSourcePortCount sequence interface = 2 ↔
      Equation588InterfaceEndpointsNonempty sequence interface := by
  let leftIncidence := (sequence.pieces interface.1.1).1.data.incidence
  let leftEdge :=
    (equation588InterfaceLeftTopEnd sequence interface).1.1
  let rightIncidence := (sequence.pieces
    (equation588AdjacentInterfaceNext interface.1)).1.data.incidence
  let rightEdge :=
    (equation588InterfaceRightBottomEnd sequence interface).1.1
  have hleftEnd : leftEdge ∈ leftIncidence.endEdges :=
    (leftIncidence.mem_topEndEdges leftEdge).mp
      (equation588InterfaceLeftTopEnd sequence interface).1.2 |>.1
  have hrightEnd : rightEdge ∈ rightIncidence.endEdges :=
    (rightIncidence.mem_bottomEndEdges rightEdge).mp
      (equation588InterfaceRightBottomEnd sequence interface).1.2 |>.1
  cases hleftForm : leftIncidence.edgeForm leftEdge with
  | bond =>
      have : False := by
        simpa [hleftForm] using (leftIncidence.mem_endEdges leftEdge).mp hleftEnd
      exact this.elim
  | nonemptyEnd leftStatus =>
      have hleftCard := (sequence.pieces interface.1.1).1.wellFormed
        |>.nonemptyEndsHaveOnePort leftEdge leftStatus hleftForm
      cases hrightForm : rightIncidence.edgeForm rightEdge with
      | bond =>
          have : False := by
            simpa [hrightForm] using
              (rightIncidence.mem_endEdges rightEdge).mp hrightEnd
          exact this.elim
      | nonemptyEnd rightStatus =>
          have hrightCard := (sequence.pieces
            (equation588AdjacentInterfaceNext interface.1)).1.wellFormed
              |>.nonemptyEndsHaveOnePort rightEdge rightStatus hrightForm
          simp [equation588InterfaceSourcePortCount,
            Equation588InterfaceEndpointsNonempty,
            leftIncidence, leftEdge, rightIncidence, rightEdge,
            hleftCard, hrightCard, hleftForm, hrightForm]

      | emptyEnd =>
          have hrightCard := (sequence.pieces
            (equation588AdjacentInterfaceNext interface.1)).1.wellFormed
              |>.emptyEndsHaveNoPorts rightEdge hrightForm
          simp [equation588InterfaceSourcePortCount,
            Equation588InterfaceEndpointsNonempty,
            leftIncidence, leftEdge, rightIncidence, rightEdge,
            hleftCard, hrightCard, hleftForm, hrightForm]
  | emptyEnd =>
      have hleftCard := (sequence.pieces interface.1.1).1.wellFormed
        |>.emptyEndsHaveNoPorts leftEdge hleftForm
      cases hrightForm : rightIncidence.edgeForm rightEdge with
      | bond =>
          have : False := by
            simpa [hrightForm] using
              (rightIncidence.mem_endEdges rightEdge).mp hrightEnd
          exact this.elim
      | nonemptyEnd rightStatus =>
          have hrightCard := (sequence.pieces
            (equation588AdjacentInterfaceNext interface.1)).1.wellFormed
              |>.nonemptyEndsHaveOnePort rightEdge rightStatus hrightForm
          simp [equation588InterfaceSourcePortCount,
            Equation588InterfaceEndpointsNonempty,
            leftIncidence, leftEdge, rightIncidence, rightEdge,
            hleftCard, hrightCard, hleftForm, hrightForm]
      | emptyEnd =>
          have hrightCard := (sequence.pieces
            (equation588AdjacentInterfaceNext interface.1)).1.wellFormed
              |>.emptyEndsHaveNoPorts rightEdge hrightForm
          simp [equation588InterfaceSourcePortCount,
            Equation588InterfaceEndpointsNonempty,
            leftIncidence, leftEdge, rightIncidence, rightEdge,
            hleftCard, hrightCard, hleftForm, hrightForm]

/-- Under eligibility, the two source roles expose a unique top-side port and
a unique bottom-side port. -/
theorem equation588Interface_existsUnique_oriented_source_ports
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence)
    (heligible :
      Equation588InterfaceEndpointsNonempty sequence interface) :
    (∃! port : (sequence.pieces interface.1.1).1.data.incidence.Port,
      port ∈ (sequence.pieces interface.1.1).1.data.incidence.portsOfEdge
          (equation588InterfaceLeftTopEnd sequence interface).1.1 ∧
        (sequence.pieces interface.1.1).1.data.incidence.portSide port = .top) ∧
    (∃! port : (sequence.pieces
        (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.Port,
      port ∈ (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portsOfEdge
          (equation588InterfaceRightBottomEnd sequence interface).1.1 ∧
        (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portSide
            port = .bottom) := by
  let left := (sequence.pieces interface.1.1).1
  let leftEnd :=
    (equation588InterfaceLeftTopEnd sequence interface).1.1
  have hleftEnd : leftEnd ∈ left.data.incidence.endEdges :=
    (left.data.incidence.mem_topEndEdges leftEnd).mp
      (equation588InterfaceLeftTopEnd sequence interface).1.2 |>.1
  rcases equation588_nonemptyEndForm_of_end_of_not_empty
      left.data.incidence leftEnd hleftEnd heligible.1 with
    ⟨leftStatus, hleftForm⟩
  let right := (sequence.pieces
    (equation588AdjacentInterfaceNext interface.1)).1
  let rightEnd :=
    (equation588InterfaceRightBottomEnd sequence interface).1.1
  have hrightEnd : rightEnd ∈ right.data.incidence.endEdges :=
    (right.data.incidence.mem_bottomEndEdges rightEnd).mp
      (equation588InterfaceRightBottomEnd sequence interface).1.2 |>.1
  rcases equation588_nonemptyEndForm_of_end_of_not_empty
      right.data.incidence rightEnd hrightEnd heligible.2 with
    ⟨rightStatus, hrightForm⟩
  constructor
  · exact (left.data.incidence.isEndOnSide_nonemptyEnd_iff_existsUnique_port
      left.wellFormed.nonemptyEndsHaveOnePort .top hleftForm).mp
        (equation588InterfaceLeftTopEnd sequence interface).1.2
  · exact (right.data.incidence.isEndOnSide_nonemptyEnd_iff_existsUnique_port
      right.wellFormed.nonemptyEndsHaveOnePort .bottom hrightForm).mp
        (equation588InterfaceRightBottomEnd sequence interface).1.2

/-- An interface with an empty lower top end cannot be realized as one bond
by retaining only the two matched source-port fibers. -/
theorem equation588Interface_not_endpointsNonempty_of_left_empty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence)
    (hempty : (sequence.pieces interface.1.1).1.data.incidence.edgeForm
      (equation588InterfaceLeftTopEnd sequence interface).1.1 =
        .emptyEnd) :
    ¬ Equation588InterfaceEndpointsNonempty sequence interface := by
  intro heligible
  exact heligible.1 hempty

/-- An interface with an empty upper bottom end cannot be realized as one
bond by retaining only the two matched source-port fibers. -/
theorem equation588Interface_not_endpointsNonempty_of_right_empty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence)
    (hempty : (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.edgeForm
      (equation588InterfaceRightBottomEnd sequence interface).1.1 =
        .emptyEnd) :
    ¬ Equation588InterfaceEndpointsNonempty sequence interface := by
  intro heligible
  exact heligible.2 hempty

/-- If an incoming right-bottom role and an outgoing left-top role share one
empty tagged source edge, neither adjacent occurrence is eligible for the
naive one-bond-per-interface construction.  A faithful merge must handle the
whole empty run at once (for example by a separately proved compression),
not silently create two zero-port bonds. -/
theorem equation588_sharedEmptyMiddle_obstructs_candidateSlots
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (incoming outgoing : Equation588InterfaceOccurrence sequence)
    (hshared : equation588MatchedEndRoleSource sequence
        ⟨incoming, .rightBottom⟩ =
      equation588MatchedEndRoleSource sequence
        ⟨outgoing, .leftTop⟩)
    (hempty : (sequence.pieces
      (equation588AdjacentInterfaceNext incoming.1)).1.data.incidence.edgeForm
        (equation588InterfaceRightBottomEnd sequence incoming).1.1 =
      .emptyEnd) :
    ¬ Equation588InterfaceEndpointsNonempty sequence incoming ∧
      ¬ Equation588InterfaceEndpointsNonempty sequence outgoing := by
  constructor
  · exact equation588Interface_not_endpointsNonempty_of_right_empty
      sequence incoming hempty
  · apply equation588Interface_not_endpointsNonempty_of_left_empty
      sequence outgoing
    have hform := congrArg (equation588TaggedEdgeForm sequence) hshared
    exact hform.symm.trans hempty

/-- Exactly those interface occurrences whose two matched source ends can
supply the two atomic ports of one bond. -/
abbrev Equation588EligibleInterfaceBond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  {interface : Equation588InterfaceOccurrence sequence //
    Equation588InterfaceEndpointsNonempty sequence interface}

/-- Chosen unique top-side source port of an eligible interface. -/
noncomputable def equation588EligibleInterfaceLeftPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence) :
    (sequence.pieces interface.1.1.1).1.data.incidence.Port :=
  Classical.choose
    (equation588Interface_existsUnique_oriented_source_ports
      sequence interface.1 interface.2).1

/-- Chosen unique bottom-side source port of an eligible interface. -/
noncomputable def equation588EligibleInterfaceRightPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence) :
    (sequence.pieces
      (equation588AdjacentInterfaceNext interface.1.1)).1.data.incidence.Port :=
  Classical.choose
    (equation588Interface_existsUnique_oriented_source_ports
      sequence interface.1 interface.2).2

theorem equation588EligibleInterfaceLeftPort_spec
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence) :
    equation588EligibleInterfaceLeftPort sequence interface ∈
        (sequence.pieces interface.1.1.1).1.data.incidence.portsOfEdge
          (equation588InterfaceLeftTopEnd
            sequence interface.1).1.1 ∧
      (sequence.pieces interface.1.1.1).1.data.incidence.portSide
          (equation588EligibleInterfaceLeftPort sequence interface) =
        .top :=
  (Classical.choose_spec
    (equation588Interface_existsUnique_oriented_source_ports
      sequence interface.1 interface.2).1).1

theorem equation588EligibleInterfaceRightPort_spec
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence) :
    equation588EligibleInterfaceRightPort sequence interface ∈
        (sequence.pieces
          (equation588AdjacentInterfaceNext interface.1.1)).1.data.incidence.portsOfEdge
          (equation588InterfaceRightBottomEnd
            sequence interface.1).1.1 ∧
      (sequence.pieces
        (equation588AdjacentInterfaceNext interface.1.1)).1.data.incidence.portSide
          (equation588EligibleInterfaceRightPort sequence interface) =
        .bottom :=
  (Classical.choose_spec
    (equation588Interface_existsUnique_oriented_source_ports
      sequence interface.1 interface.2).2).1

/-- The eligible-interface source port selected for either retained role. -/
def equation588EligibleInterfacePortByRole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence) :
    Equation588MatchedEndRoleTag →
      Equation588TaggedPort sequence
  | .leftTop => ⟨interface.1.1.1,
      equation588EligibleInterfaceLeftPort sequence interface⟩
  | .rightBottom =>
      ⟨equation588AdjacentInterfaceNext interface.1.1,
        equation588EligibleInterfaceRightPort sequence interface⟩

@[simp] theorem equation588EligibleInterfacePortByRole_edge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence)
    (role : Equation588MatchedEndRoleTag) :
    equation588TaggedPortEdge sequence
        (equation588EligibleInterfacePortByRole
          sequence interface role) =
      equation588MatchedEndRoleSource sequence
        ⟨interface.1, role⟩ := by
  cases role with
  | leftTop =>
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (((sequence.pieces interface.1.1.1).1.data.incidence
          |>.mem_portsOfEdge
            (equation588InterfaceLeftTopEnd sequence interface.1).1.1
            (equation588EligibleInterfaceLeftPort sequence interface)).mp
              (equation588EligibleInterfaceLeftPort_spec
                sequence interface).1)
  | rightBottom =>
      apply Sigma.ext
      · rfl
      · exact heq_of_eq (((sequence.pieces
          (equation588AdjacentInterfaceNext interface.1.1)).1.data.incidence
          |>.mem_portsOfEdge
            (equation588InterfaceRightBottomEnd sequence interface.1).1.1
            (equation588EligibleInterfaceRightPort sequence interface)).mp
              (equation588EligibleInterfaceRightPort_spec
                sequence interface).1)

@[simp] theorem equation588EligibleInterfacePortByRole_side
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence)
    (role : Equation588MatchedEndRoleTag) :
    equation588TaggedPortSide sequence
        (equation588EligibleInterfacePortByRole
          sequence interface role) =
      match role with
      | .leftTop => .top
      | .rightBottom => .bottom := by
  cases role with
  | leftTop =>
      exact (equation588EligibleInterfaceLeftPort_spec
        sequence interface).2
  | rightBottom =>
      exact (equation588EligibleInterfaceRightPort_spec
        sequence interface).2

/-- The two role tags select two distinct tagged source ports. -/
theorem equation588EligibleInterfacePortByRole_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588EligibleInterfaceBond sequence) :
    Function.Injective
      (equation588EligibleInterfacePortByRole sequence interface) := by
  intro first second heq
  cases first <;> cases second
  · rfl
  · have hindex := congrArg Sigma.fst heq
    exfalso
    change interface.1.1.1 =
      equation588AdjacentInterfaceNext interface.1.1 at hindex
    have hvalue := congrArg Subtype.val hindex
    change interface.1.1.1.1 = interface.1.1.1.1 + 1 at hvalue
    omega
  · have hindex := congrArg Sigma.fst heq
    exfalso
    change equation588AdjacentInterfaceNext interface.1.1 =
      interface.1.1.1 at hindex
    have hvalue := congrArg Subtype.val hindex
    change interface.1.1.1.1 + 1 = interface.1.1.1.1 at hvalue
    omega
  · rfl

noncomputable instance equation588EligibleInterfaceBondFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588EligibleInterfaceBond sequence) :=
  Fintype.ofFinite _

/-- Canonical edge-identity implementation bridge for the eligible
one-bond-per-interface subcarrier only. -/
def equation588EligibleInterfaceBondEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588EligibleInterfaceBond sequence ≃
      Identity .edge
        (Fintype.card (Equation588EligibleInterfaceBond sequence)) :=
  (Fintype.equivFin
    (Equation588EligibleInterfaceBond sequence)).trans
      Identity.equivFin.symm

/-! ## Candidate replacement slots

Every declaration below is candidate-slot bookkeeping, not an actual bond or
`RawIncidence` construction.  In particular, empty-run compression is not
constructed in this tail.
-/

/-- Exact finite set of tagged source edges used by at least one role in the
candidate-slot bookkeeping.  This is not bond insertion, and empty-run
compression is not constructed. -/
def equation588MatchedTaggedEndEdges
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Finset (Equation588TaggedEdge sequence) :=
  Finset.univ.image (equation588MatchedEndRoleSource sequence)

@[simp] theorem equation588_mem_matchedTaggedEndEdges
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588TaggedEdge sequence) :
    edge ∈ equation588MatchedTaggedEndEdges sequence ↔
      ∃ role : Equation588MatchedEndRole sequence,
        equation588MatchedEndRoleSource sequence role = edge := by
  simp [equation588MatchedTaggedEndEdges]

/-- Tagged source edges outside the candidate matched-role range.  This is
not yet an actual retained-edge carrier, and empty-run compression is not
constructed. -/
abbrev Equation588RetainedTaggedEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  {edge : Equation588TaggedEdge sequence //
    edge ∉ equation588MatchedTaggedEndEdges sequence}

/-- Candidate role-replacement slots after removing every tagged source edge
used by a matched role.  The right summand records interface occurrences,
not certified bonds.  This carrier is only valid as a bond-replacement edge
carrier under a separate all-interfaces eligibility proof.  Empty-run
compression is not constructed. -/
abbrev Equation588CandidateReplacementSlot
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Equation588RetainedTaggedEdge sequence ⊕
    Equation588InterfaceOccurrence sequence

noncomputable instance equation588CandidateReplacementSlotFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588CandidateReplacementSlot sequence) :=
  Fintype.ofFinite _

/-- Explicit finite-identity bridge for the candidate replacement slots.
This is not an equivalence to a constructed `RawIncidence.Edge` carrier, and
it supplies no empty-run compression. -/
def equation588CandidateReplacementSlotEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588CandidateReplacementSlot sequence ≃
      Identity .edge (Fintype.card (Equation588CandidateReplacementSlot sequence)) :=
  (Fintype.equivFin (Equation588CandidateReplacementSlot sequence)).trans
    Identity.equivFin.symm

/-- Injection of unresolved interface occurrences into candidate replacement
slots.  These are not actual bonds, and empty-run compression is not
constructed. -/
def equation588InterfaceReplacementSlot
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H} :
    Equation588InterfaceOccurrence sequence →
      Equation588CandidateReplacementSlot sequence :=
  Sum.inr

theorem equation588InterfaceReplacementSlot_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H} :
    Function.Injective
      (equation588InterfaceReplacementSlot (sequence := sequence)) :=
  Sum.inr_injective

/-- Both endpoint roles of one interface point to that interface's single
candidate replacement slot.  The slot is not an actual bond, and empty-run
compression is not constructed. -/
def equation588CandidateSlotOfMatchedEndRole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (role : Equation588MatchedEndRole sequence) :
    Equation588CandidateReplacementSlot sequence :=
  equation588InterfaceReplacementSlot role.1

@[simp] theorem equation588CandidateSlotOfMatchedEndRole_eq_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588MatchedEndRole sequence) :
    equation588CandidateSlotOfMatchedEndRole first =
        equation588CandidateSlotOfMatchedEndRole second ↔
      first.1 = second.1 := by
  change (Sum.inr first.1 : Equation588CandidateReplacementSlot sequence) =
      Sum.inr second.1 ↔ first.1 = second.1
  simp

@[simp] theorem equation588CandidateSlotOfMatchedEndRole_sameInterface
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588CandidateSlotOfMatchedEndRole
        ⟨interface, .leftTop⟩ =
      equation588CandidateSlotOfMatchedEndRole
        ⟨interface, .rightBottom⟩ :=
  rfl

/-- Even if two role occurrences forget to the same tagged source edge (the
empty-end overlap case), their distinct interface occurrences remain distinct
candidate slots.  This does not assert that either slot becomes an actual
bond, and empty-run compression is not constructed. -/
theorem equation588CandidateSlotOfMatchedEndRole_ne_of_sharedSource
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588MatchedEndRole sequence)
    (hinterface : first.1 ≠ second.1)
    (_hsource : equation588MatchedEndRoleSource sequence first =
      equation588MatchedEndRoleSource sequence second) :
    equation588CandidateSlotOfMatchedEndRole first ≠
      equation588CandidateSlotOfMatchedEndRole second := by
  intro heq
  exact hinterface
    ((equation588CandidateSlotOfMatchedEndRole_eq_iff
      first second).mp heq)

/-- Particle-line owner on the candidate replacement-slot carrier.  This is
not an actual edge-owner field of `RawIncidence`, and empty-run compression is
not constructed. -/
def equation588CandidateReplacementSlotOwner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588CandidateReplacementSlot sequence →
      Equation588PushoutLine sequence
  | .inl edge => equation588PushoutLineMk sequence
      (equation588TaggedEdgeOwner sequence edge.1)
  | .inr interface =>
      equation588InterfaceOccurrenceOwner sequence interface

@[simp] theorem equation588CandidateReplacementSlotOwner_fresh
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (interface : Equation588InterfaceOccurrence sequence) :
    equation588CandidateReplacementSlotOwner sequence
        (equation588InterfaceReplacementSlot interface) =
      equation588InterfaceOccurrenceOwner sequence interface :=
  rfl

/-- The owner label of every interface slot is the literal label of either
role's source line.  The slot remains a candidate rather than an actual bond;
empty-run compression is not constructed. -/
theorem equation588CandidateReplacementSlotOwner_fresh_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (role : Equation588MatchedEndRole sequence) :
    equation588PushoutLineLabel sequence
        (equation588CandidateReplacementSlotOwner sequence
          (equation588CandidateSlotOfMatchedEndRole role)) =
      equation588TaggedLineLabel sequence
        (equation588TaggedEdgeOwner sequence
          (equation588MatchedEndRoleSource sequence role)) :=
  equation588MatchedEndRoleSource_owner_label sequence role

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588_end_ports_card_eq_one_iff_not_empty :
  ∀ (incidence : RawIncidence),
    RawIncidence.NonemptyEndsHaveOnePort incidence →
      RawIncidence.EmptyEndsHaveNoPorts incidence →
        ∀ (edge : RawIncidence.Edge incidence),
          Membership.mem.{0, 0} (RawIncidence.endEdges incidence) edge →
            (Eq.{1} (Finset.card.{0} (RawIncidence.portsOfEdge incidence edge)) (OfNat.ofNat.{0} 1) ↔
              Ne.{1} (RawIncidence.edgeForm incidence edge) EdgeForm.emptyEnd) :=
  Section15StructuralEngine.equation588_end_ports_card_eq_one_iff_not_empty

theorem equation588_end_ports_card_eq_zero_iff_empty :
  ∀ (incidence : RawIncidence),
    RawIncidence.NonemptyEndsHaveOnePort incidence →
      RawIncidence.EmptyEndsHaveNoPorts incidence →
        ∀ (edge : RawIncidence.Edge incidence),
          Membership.mem.{0, 0} (RawIncidence.endEdges incidence) edge →
            (Eq.{1} (Finset.card.{0} (RawIncidence.portsOfEdge incidence edge)) (OfNat.ofNat.{0} 0) ↔
              Eq.{1} (RawIncidence.edgeForm incidence edge) EdgeForm.emptyEnd) :=
  Section15StructuralEngine.equation588_end_ports_card_eq_zero_iff_empty

theorem equation588_nonemptyEndForm_of_end_of_not_empty :
  ∀ (incidence : RawIncidence) (edge : RawIncidence.Edge incidence),
    Membership.mem.{0, 0} (RawIncidence.endEdges incidence) edge →
      Ne.{1} (RawIncidence.edgeForm incidence edge) EdgeForm.emptyEnd →
        Exists.{1} fun (status : EndStatus) =>
          Eq.{1} (RawIncidence.edgeForm incidence edge)
            (EdgeForm.nonemptyEnd status) :=
  Section15StructuralEngine.equation588_nonemptyEndForm_of_end_of_not_empty

noncomputable abbrev Equation588AdjacentInterfaceIndex :=
  @Section15StructuralEngine.Equation588AdjacentInterfaceIndex

noncomputable abbrev equation588AdjacentInterfaceNext :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      @Equation588AdjacentInterfaceIndex parameters ell →
        PositiveCumulantLayerIndex (Subtype.val.{1} ell) :=
  @Section15StructuralEngine.equation588AdjacentInterfaceNext

theorem equation588AdjacentInterface_succ_next :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    (interface : @Equation588AdjacentInterfaceIndex parameters ell),
    Eq.{1} (HAdd.hAdd.{0, 0, 0} (Subtype.val.{1} (Subtype.val.{1} interface)) (OfNat.ofNat.{0} 1))
      (Subtype.val.{1}
        (@equation588AdjacentInterfaceNext parameters ell interface)) :=
  @Section15StructuralEngine.equation588AdjacentInterface_succ_next

@[simp] theorem equation588AdjacentInterfaceNext_value :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    (interface : @Equation588AdjacentInterfaceIndex parameters ell),
    Eq.{1}
      (Subtype.val.{1}
        (@equation588AdjacentInterfaceNext parameters ell interface))
      (HAdd.hAdd.{0, 0, 0} (Subtype.val.{1} (Subtype.val.{1} interface)) (OfNat.ofNat.{0} 1)) :=
  @Section15StructuralEngine.equation588AdjacentInterfaceNext_value

noncomputable abbrev Equation588CandidateReplacementSlot :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588CandidateReplacementSlot parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588CandidateReplacementSlotFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588CandidateReplacementSlot parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateReplacementSlotFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateReplacementSlotEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588CandidateReplacementSlot parameters ell H
              sequence)
            (Identity CarrierKind.edge
              (Fintype.card.{0}
                (@Equation588CandidateReplacementSlot parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateReplacementSlotEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateReplacementSlotOwner :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588CandidateReplacementSlot parameters ell H
              sequence →
            @Equation588PushoutLine parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateReplacementSlotOwner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588EligibleInterfaceBond :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588EligibleInterfaceBond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588EligibleInterfaceBondFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588EligibleInterfaceBond parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfaceBondFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588EligibleInterfaceBondEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588EligibleInterfaceBond parameters ell H
              sequence)
            (Identity CarrierKind.edge
              (Fintype.card.{0}
                (@Equation588EligibleInterfaceBond parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfaceBondEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588EligibleInterfaceLeftPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (interface :
              @Equation588EligibleInterfaceBond parameters ell H
                sequence) →
            RawIncidence.Port
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (Subtype.val.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} interface))))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfaceLeftPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588EligibleInterfaceRightPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (interface :
              @Equation588EligibleInterfaceBond parameters ell H
                sequence) →
            RawIncidence.Port
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (@equation588AdjacentInterfaceNext parameters ell
                        (Sigma.fst.{0, 0} (Subtype.val.{1} interface))))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfaceRightPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588InterfaceOccurrence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588InterfaceOccurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588InterfaceOccurrenceFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588InterfaceOccurrence parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceOccurrenceFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588InterfaceEndpointsNonempty :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588InterfaceOccurrence parameters ell H
              sequence →
            Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588InterfaceEndpointsNonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588InterfaceLeftTopEnd :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (interface :
              @Equation588InterfaceOccurrence parameters ell H
                sequence) →
            RootTopEnd
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Subtype.val.{1} (Sigma.fst.{0, 0} interface)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceLeftTopEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588EligibleInterfaceLeftPort_spec :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588EligibleInterfaceBond parameters ell H
        sequence),
    Membership.mem.{0, 0}
        (RawIncidence.portsOfEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Subtype.val.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} interface)))))))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@equation588InterfaceLeftTopEnd parameters ell H
                sequence
                (Subtype.val.{1} interface)))))
        (@equation588EligibleInterfaceLeftPort parameters ell H
          sequence interface) ∧
      Eq.{1}
        (RawIncidence.portSide
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Subtype.val.{1} (Sigma.fst.{0, 0} (Subtype.val.{1} interface)))))))
          (@equation588EligibleInterfaceLeftPort parameters ell H
            sequence interface))
        Side.top :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfaceLeftPort_spec parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Interface_left_ports_card_eq_one_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
        (Finset.card.{0}
          (RawIncidence.portsOfEdge
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))
            (Subtype.val.{1}
              (Subtype.val.{1}
                (@equation588InterfaceLeftTopEnd parameters ell H
                  sequence interface)))))
        (OfNat.ofNat.{0} 1) ↔
      Ne.{1}
        (RawIncidence.edgeForm
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@equation588InterfaceLeftTopEnd parameters ell H
                sequence interface))))
        EdgeForm.emptyEnd :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Interface_left_ports_card_eq_one_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Interface_not_endpointsNonempty_of_left_empty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
        (RawIncidence.edgeForm
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@equation588InterfaceLeftTopEnd parameters ell H
                sequence interface))))
        EdgeForm.emptyEnd →
      ¬@Equation588InterfaceEndpointsNonempty parameters ell H
          sequence interface :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Interface_not_endpointsNonempty_of_left_empty parameters
      ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588InterfaceOccurrenceEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588InterfaceOccurrence parameters ell H
              sequence)
            (Identity CarrierKind.edge
              (Fintype.card.{0}
                (@Equation588InterfaceOccurrence parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceOccurrenceEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588InterfaceOccurrenceOwner :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588InterfaceOccurrence parameters ell H
              sequence →
            @Equation588PushoutLine parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceOccurrenceOwner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588InterfaceReplacementSlot :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588InterfaceOccurrence parameters ell H
              sequence →
            @Equation588CandidateReplacementSlot parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588InterfaceReplacementSlot parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateReplacementSlotOwner_fresh :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
      (@equation588CandidateReplacementSlotOwner parameters ell H
        sequence
        (@equation588InterfaceReplacementSlot parameters ell H
          sequence interface))
      (@equation588InterfaceOccurrenceOwner parameters ell H
        sequence interface) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateReplacementSlotOwner_fresh parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588InterfaceReplacementSlot_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H},
    Function.Injective.{1, 1}
      (@equation588InterfaceReplacementSlot parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588InterfaceReplacementSlot_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588InterfaceRightBottomEnd :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (interface :
              @Equation588InterfaceOccurrence parameters ell H
                sequence) →
            LinesLabeledByBottomEnd
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588AdjacentInterfaceNext parameters ell
                    (Sigma.fst.{0, 0} interface))))
              (@Equation587ExactRegularRepresentativeSequence.roots parameters ell H
                sequence
                (@equation587CurrentRootIndex (Subtype.val.{1} ell)
                  (Subtype.val.{1} (Sigma.fst.{0, 0} interface)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceRightBottomEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588EligibleInterfaceRightPort_spec :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588EligibleInterfaceBond parameters ell H
        sequence),
    Membership.mem.{0, 0}
        (RawIncidence.portsOfEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588AdjacentInterfaceNext parameters ell
                    (Sigma.fst.{0, 0} (Subtype.val.{1} interface)))))))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@equation588InterfaceRightBottomEnd parameters ell H
                sequence
                (Subtype.val.{1} interface)))))
        (@equation588EligibleInterfaceRightPort parameters ell H
          sequence interface) ∧
      Eq.{1}
        (RawIncidence.portSide
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588AdjacentInterfaceNext parameters ell
                    (Sigma.fst.{0, 0} (Subtype.val.{1} interface)))))))
          (@equation588EligibleInterfaceRightPort parameters ell H
            sequence interface))
        Side.bottom :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfaceRightPort_spec parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Interface_existsUnique_oriented_source_ports :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    @Equation588InterfaceEndpointsNonempty parameters ell H
        sequence interface →
      (ExistsUnique.{1}
          fun
            (port :
              RawIncidence.Port
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))) =>
          Membership.mem.{0, 0}
              (RawIncidence.portsOfEdge
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))
                (Subtype.val.{1}
                  (Subtype.val.{1}
                    (@equation588InterfaceLeftTopEnd parameters ell H
                      sequence
                      interface))))
              port ∧
            Eq.{1}
              (RawIncidence.portSide
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))
                port)
              Side.top) ∧
        ExistsUnique.{1}
          fun
            (port :
              RawIncidence.Port
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (@equation588AdjacentInterfaceNext parameters ell
                          (Sigma.fst.{0, 0} interface))))))) =>
          Membership.mem.{0, 0}
              (RawIncidence.portsOfEdge
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (@equation588AdjacentInterfaceNext parameters ell
                          (Sigma.fst.{0, 0} interface))))))
                (Subtype.val.{1}
                  (Subtype.val.{1}
                    (@equation588InterfaceRightBottomEnd parameters ell H
                      sequence
                      interface))))
              port ∧
            Eq.{1}
              (RawIncidence.portSide
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (@equation588AdjacentInterfaceNext parameters ell
                          (Sigma.fst.{0, 0} interface))))))
                port)
              Side.bottom :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Interface_existsUnique_oriented_source_ports parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Interface_not_endpointsNonempty_of_right_empty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
        (RawIncidence.edgeForm
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588AdjacentInterfaceNext parameters ell
                    (Sigma.fst.{0, 0} interface))))))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@equation588InterfaceRightBottomEnd parameters ell H
                sequence interface))))
        EdgeForm.emptyEnd →
      ¬@Equation588InterfaceEndpointsNonempty parameters ell H
          sequence interface :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Interface_not_endpointsNonempty_of_right_empty parameters
      ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588Interface_right_ports_card_eq_one_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
        (Finset.card.{0}
          (RawIncidence.portsOfEdge
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (@equation588AdjacentInterfaceNext parameters ell
                      (Sigma.fst.{0, 0} interface))))))
            (Subtype.val.{1}
              (Subtype.val.{1}
                (@equation588InterfaceRightBottomEnd parameters ell H
                  sequence interface)))))
        (OfNat.ofNat.{0} 1) ↔
      Ne.{1}
        (RawIncidence.edgeForm
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (@equation588AdjacentInterfaceNext parameters ell
                    (Sigma.fst.{0, 0} interface))))))
          (Subtype.val.{1}
            (Subtype.val.{1}
              (@equation588InterfaceRightBottomEnd parameters ell H
                sequence interface))))
        EdgeForm.emptyEnd :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588Interface_right_ports_card_eq_one_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588InterfaceSourcePortCount :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588InterfaceOccurrence parameters ell H
              sequence →
            ℕ :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceSourcePortCount parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588InterfaceSourcePortCount_eq_two_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
        (@equation588InterfaceSourcePortCount parameters ell H
          sequence interface)
        (OfNat.ofNat.{0} 2) ↔
      @Equation588InterfaceEndpointsNonempty parameters ell H
        sequence interface :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588InterfaceSourcePortCount_eq_two_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588MatchedEndRole :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588MatchedEndRole parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateSlotOfMatchedEndRole :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588MatchedEndRole parameters ell H
              sequence →
            @Equation588CandidateReplacementSlot parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateSlotOfMatchedEndRole parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateSlotOfMatchedEndRole_eq_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588MatchedEndRole parameters ell H
        sequence),
    Eq.{1}
        (@equation588CandidateSlotOfMatchedEndRole parameters ell H
          sequence first)
        (@equation588CandidateSlotOfMatchedEndRole parameters ell H
          sequence second) ↔
      Eq.{1} (Prod.fst.{0, 0} first) (Prod.fst.{0, 0} second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateSlotOfMatchedEndRole_eq_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588MatchedEndRoleTag :=
  Section15StructuralEngine.Equation588MatchedEndRoleTag

noncomputable instance instDecidableEqEquation588MatchedEndRoleTag :
  DecidableEq.{1} Equation588MatchedEndRoleTag :=
  Section15StructuralEngine.instDecidableEqEquation588MatchedEndRoleTag

noncomputable instance instFintypeEquation588MatchedEndRoleTag :
  Fintype.{0} Equation588MatchedEndRoleTag :=
  Section15StructuralEngine.instFintypeEquation588MatchedEndRoleTag

noncomputable instance instReprEquation588MatchedEndRoleTag :
  Repr.{0} Equation588MatchedEndRoleTag :=
  Section15StructuralEngine.instReprEquation588MatchedEndRoleTag

@[match_pattern] noncomputable abbrev Equation588MatchedEndRoleTag.leftTop :
  Equation588MatchedEndRoleTag :=
  Section15StructuralEngine.Equation588MatchedEndRoleTag.leftTop

@[match_pattern] noncomputable abbrev Equation588MatchedEndRoleTag.rightBottom :
  Equation588MatchedEndRoleTag :=
  Section15StructuralEngine.Equation588MatchedEndRoleTag.rightBottom

@[simp] theorem equation588CandidateSlotOfMatchedEndRole_sameInterface :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
      (@equation588CandidateSlotOfMatchedEndRole parameters ell H
        sequence
        (Prod.mk.{0, 0} interface Equation588MatchedEndRoleTag.leftTop))
      (@equation588CandidateSlotOfMatchedEndRole parameters ell H
        sequence
        (Prod.mk.{0, 0} interface
          Equation588MatchedEndRoleTag.rightBottom)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateSlotOfMatchedEndRole_sameInterface parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588RetainedTaggedEdge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588RetainedTaggedEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Edge

noncomputable abbrev equation588MatchedEndRoleSource :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588MatchedEndRole parameters ell H
              sequence →
            @Equation588TaggedEdge parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588_sharedEmptyMiddle_obstructs_candidateSlots :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (incoming outgoing :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
        (@equation588MatchedEndRoleSource parameters ell H
          sequence
          (Prod.mk.{0, 0} incoming
            Equation588MatchedEndRoleTag.rightBottom))
        (@equation588MatchedEndRoleSource parameters ell H
          sequence
          (Prod.mk.{0, 0} outgoing Equation588MatchedEndRoleTag.leftTop)) →
      Eq.{1}
          (RawIncidence.edgeForm
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (@equation588AdjacentInterfaceNext parameters ell
                      (Sigma.fst.{0, 0} incoming))))))
            (Subtype.val.{1}
              (Subtype.val.{1}
                (@equation588InterfaceRightBottomEnd parameters ell H
                  sequence incoming))))
          EdgeForm.emptyEnd →
        ¬@Equation588InterfaceEndpointsNonempty parameters ell H
              sequence incoming ∧
          ¬@Equation588InterfaceEndpointsNonempty parameters ell H
              sequence outgoing :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_sharedEmptyMiddle_obstructs_candidateSlots parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateSlotOfMatchedEndRole_ne_of_sharedSource :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588MatchedEndRole parameters ell H
        sequence),
    Ne.{1} (Prod.fst.{0, 0} first) (Prod.fst.{0, 0} second) →
      Eq.{1}
          (@equation588MatchedEndRoleSource parameters ell H
            sequence first)
          (@equation588MatchedEndRoleSource parameters ell H
            sequence second) →
        Ne.{1}
          (@equation588CandidateSlotOfMatchedEndRole parameters ell H
            sequence first)
          (@equation588CandidateSlotOfMatchedEndRole parameters ell H
            sequence second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateSlotOfMatchedEndRole_ne_of_sharedSource parameters
      ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_leftTop_isTopEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    RawIncidence.IsTopEnd
      (MoleculeData.incidence
        (LabeledMolecule.data
          (Subtype.val.{1}
            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
              sequence
              (Subtype.val.{1} (Sigma.fst.{0, 0} interface))))))
      (Sigma.snd.{0, 0}
        (@equation588MatchedEndRoleSource parameters ell H
          sequence
          (Prod.mk.{0, 0} interface Equation588MatchedEndRoleTag.leftTop))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_leftTop_isTopEnd parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_rightBottom_isBottomEnd :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    RawIncidence.IsBottomEnd
      (MoleculeData.incidence
        (LabeledMolecule.data
          (Subtype.val.{1}
            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
              sequence
              (@equation588AdjacentInterfaceNext parameters ell
                (Sigma.fst.{0, 0} interface))))))
      (Sigma.snd.{0, 0}
        (@equation588MatchedEndRoleSource parameters ell H
          sequence
          (Prod.mk.{0, 0} interface
            Equation588MatchedEndRoleTag.rightBottom))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_rightBottom_isBottomEnd parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588MatchedTaggedEndEdges :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Finset.{0}
            (@Equation588TaggedEdge parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedTaggedEndEdges parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588_mem_matchedTaggedEndEdges :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      @Equation588TaggedEdge parameters ell H
        sequence),
    Membership.mem.{0, 0}
        (@equation588MatchedTaggedEndEdges parameters ell H
          sequence)
        edge ↔
      Exists.{1}
        fun
          (role :
            @Equation588MatchedEndRole parameters ell H
              sequence) =>
        Eq.{1}
          (@equation588MatchedEndRoleSource parameters ell H
            sequence role)
          edge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588_mem_matchedTaggedEndEdges parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedEdgeForm :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedEdge parameters ell H
              sequence →
            EdgeForm :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedEdgeForm parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedEdgeOwner :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedEdge parameters ell H
              sequence →
            @Equation588TaggedLine parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedEdgeOwner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateReplacementSlotOwner_fresh_label :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (role :
      @Equation588MatchedEndRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588PushoutLineLabel parameters ell H
        sequence
        (@equation588CandidateReplacementSlotOwner parameters ell H
          sequence
          (@equation588CandidateSlotOfMatchedEndRole parameters ell H
            sequence role)))
      (@equation588TaggedLineLabel parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588MatchedEndRoleSource parameters ell H
            sequence role))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateReplacementSlotOwner_fresh_label parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_leftTop_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
      (@equation588PushoutLineMk parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588MatchedEndRoleSource parameters ell H
            sequence
            (Prod.mk.{0, 0} interface
              Equation588MatchedEndRoleTag.leftTop))))
      (@equation588InterfaceOccurrenceOwner parameters ell H
        sequence interface) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_leftTop_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_owner_label :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (role :
      @Equation588MatchedEndRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588PushoutLineLabel parameters ell H
        sequence
        (@equation588InterfaceOccurrenceOwner parameters ell H
          sequence (Prod.fst.{0, 0} role)))
      (@equation588TaggedLineLabel parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588MatchedEndRoleSource parameters ell H
            sequence role))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_owner_label parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_rightBottom_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588InterfaceOccurrence parameters ell H
        sequence),
    Eq.{1}
      (@equation588PushoutLineMk parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588MatchedEndRoleSource parameters ell H
            sequence
            (Prod.mk.{0, 0} interface
              Equation588MatchedEndRoleTag.rightBottom))))
      (@equation588InterfaceOccurrenceOwner parameters ell H
        sequence interface) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_rightBottom_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Port

noncomputable abbrev equation588EligibleInterfacePortByRole :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588EligibleInterfaceBond parameters ell H
              sequence →
            Equation588MatchedEndRoleTag →
              @Equation588TaggedPort parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfacePortByRole parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588EligibleInterfacePortByRole_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588EligibleInterfaceBond parameters ell H
        sequence),
    Function.Injective.{1, 1}
      (@equation588EligibleInterfacePortByRole parameters ell H
        sequence interface) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfacePortByRole_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedPortEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedPort parameters ell H
              sequence →
            @Equation588TaggedEdge parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588EligibleInterfacePortByRole_edge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      @Equation588EligibleInterfaceBond parameters ell H
        sequence)
    (role : Equation588MatchedEndRoleTag),
    Eq.{1}
      (@equation588TaggedPortEdge parameters ell H
        sequence
        (@equation588EligibleInterfacePortByRole parameters ell H
          sequence interface role))
      (@equation588MatchedEndRoleSource parameters ell H
        sequence
        (Prod.mk.{0, 0} (Subtype.val.{1} interface) role)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfacePortByRole_edge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedPortSide :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedPort parameters ell H
              sequence →
            Side :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortSide parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588EligibleInterfacePortByRole_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (interface :
      Equation588EligibleInterfaceBond
        sequence)
    (role : Equation588MatchedEndRoleTag),
    Eq.{1}
      (equation588TaggedPortSide
        sequence
        (equation588EligibleInterfacePortByRole
          sequence interface role))
      (match role with
      | Equation588MatchedEndRoleTag.leftTop => Side.top
      | Equation588MatchedEndRoleTag.rightBottom => Side.bottom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588EligibleInterfacePortByRole_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
