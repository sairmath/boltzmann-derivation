module

public import Boltzmann.HardSphere.Equation588MatchedEndReplacementBoundary

/-!
# Conditional global port redirection for equation (5.88)

The candidate replacement slots preceding equation (5.88) become coherent
port targets when every matched source endpoint is nonempty.  This file
keeps that pointwise condition as an explicit global premise.  Under it, the
matched-role source map is injective, every matched source edge has exactly
one role port, and every tagged source port redirects either to its precise
interface slot or to its retained tagged edge.

The tagged atom, port, and link carriers are transported to the canonical
finite identity carriers through explicit equivalences.  The file still
does not construct a `RawIncidence`: candidate slots receive no edge form,
and no line path, lifespan, layer, initial-link endpoint, or molecule
well-formedness data is claimed.  The hypothesis is not derivable from the
current equation-(5.87) sequence, because root particle lines may be
atom-free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- Explicit global eligibility hypothesis. -/
def Equation588AllInterfaceEndpointsNonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) : Prop :=
  ∀ interface : Equation588InterfaceOccurrence sequence,
    Equation588InterfaceEndpointsNonempty sequence interface

/-- Turn a globally eligible occurrence into the existing local subtype. -/
def equation588EligibleInterface
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (interface : Equation588InterfaceOccurrence sequence) :
    Equation588EligibleInterfaceBond sequence :=
  ⟨interface, hall interface⟩

/-- The unique source port selected by a globally eligible role. -/
def equation588MatchedEndRolePort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (role : Equation588MatchedEndRole sequence) :
    Equation588TaggedPort sequence :=
  equation588EligibleInterfacePortByRole sequence
    (equation588EligibleInterface hall role.1) role.2

@[simp] theorem equation588MatchedEndRolePort_edge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (role : Equation588MatchedEndRole sequence) :
    equation588TaggedPortEdge sequence
        (equation588MatchedEndRolePort sequence hall role) =
      equation588MatchedEndRoleSource sequence role := by
  exact equation588EligibleInterfacePortByRole_edge sequence
    (equation588EligibleInterface hall role.1) role.2

@[simp] theorem equation588MatchedEndRolePort_side
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (role : Equation588MatchedEndRole sequence) :
    equation588TaggedPortSide sequence
        (equation588MatchedEndRolePort sequence hall role) =
      match role.2 with
      | .leftTop => .top
      | .rightBottom => .bottom := by
  exact equation588EligibleInterfacePortByRole_side sequence
    (equation588EligibleInterface hall role.1) role.2

/-- Two lower-top roles cannot forget to the same source edge. -/
theorem equation588MatchedEndRoleSource_leftTop_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Function.Injective (fun interface : Equation588InterfaceOccurrence sequence =>
      equation588MatchedEndRoleSource sequence ⟨interface, .leftTop⟩) := by
  rintro ⟨firstIndex, firstLine⟩ ⟨secondIndex, secondLine⟩ heq
  have hindex : firstIndex.1 = secondIndex.1 := congrArg Sigma.fst heq
  have hinterfaceIndex : firstIndex = secondIndex := Subtype.ext hindex
  subst secondIndex
  have hedge :
      (equation588InterfaceLeftTopEnd sequence
        ⟨firstIndex, firstLine⟩).1.1 =
      (equation588InterfaceLeftTopEnd sequence
        ⟨firstIndex, secondLine⟩).1.1 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  have hend :
      equation588InterfaceLeftTopEnd sequence
          ⟨firstIndex, firstLine⟩ =
        equation588InterfaceLeftTopEnd sequence
          ⟨firstIndex, secondLine⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact hedge
  have hline : firstLine = secondLine :=
    (rootLineEquivRootTopEnd
      (sequence.pieces firstIndex.1).1).injective hend
  subst secondLine
  rfl

/-- Two upper-bottom roles cannot forget to the same source edge. -/
theorem equation588MatchedEndRoleSource_rightBottom_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Function.Injective (fun interface : Equation588InterfaceOccurrence sequence =>
      equation588MatchedEndRoleSource sequence ⟨interface, .rightBottom⟩) := by
  rintro ⟨firstIndex, firstLine⟩ ⟨secondIndex, secondLine⟩ heq
  have hnext : equation588AdjacentInterfaceNext firstIndex =
      equation588AdjacentInterfaceNext secondIndex :=
    congrArg Sigma.fst heq
  have hvalue : firstIndex.1.1 = secondIndex.1.1 := by
    have := congrArg Subtype.val hnext
    change firstIndex.1.1 + 1 = secondIndex.1.1 + 1 at this
    omega
  have hpositive : firstIndex.1 = secondIndex.1 := Subtype.ext hvalue
  have hinterfaceIndex : firstIndex = secondIndex := Subtype.ext hpositive
  subst secondIndex
  have hedge :
      (equation588InterfaceRightBottomEnd sequence
        ⟨firstIndex, firstLine⟩).1.1 =
      (equation588InterfaceRightBottomEnd sequence
        ⟨firstIndex, secondLine⟩).1.1 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  have hend :
      equation588InterfaceRightBottomEnd sequence
          ⟨firstIndex, firstLine⟩ =
        equation588InterfaceRightBottomEnd sequence
          ⟨firstIndex, secondLine⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact hedge
  have htopEnd :
      equation588InterfaceLeftTopEnd sequence
          ⟨firstIndex, firstLine⟩ =
        equation588InterfaceLeftTopEnd sequence
          ⟨firstIndex, secondLine⟩ :=
    (sequence.interfaceEndEquiv firstIndex.1
      (equation588AdjacentInterfaceNext firstIndex)
      (equation588AdjacentInterface_succ_next firstIndex)).injective hend
  have hline : firstLine = secondLine :=
    (rootLineEquivRootTopEnd
      (sequence.pieces firstIndex.1).1).injective htopEnd
  subst secondLine
  rfl

/-- Tagged ports over one source edge are equal when that source fiber has
cardinality one. -/
theorem equation588TaggedPort_eq_of_edge_eq_of_card_one
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (first second : Equation588TaggedPort sequence)
    (hedge : equation588TaggedPortEdge sequence first =
      equation588TaggedPortEdge sequence second)
    (hcard : ((sequence.pieces first.1).1.data.incidence.portsOfEdge
      ((sequence.pieces first.1).1.data.incidence.portEdge first.2)).card = 1) :
    first = second := by
  rcases first with ⟨firstIndex, firstPort⟩
  rcases second with ⟨secondIndex, secondPort⟩
  have hindex : firstIndex = secondIndex := congrArg Sigma.fst hedge
  subst secondIndex
  have hlocalEdge :
      (sequence.pieces firstIndex).1.data.incidence.portEdge firstPort =
        (sequence.pieces firstIndex).1.data.incidence.portEdge secondPort :=
    eq_of_heq (Sigma.mk.inj_iff.mp hedge).2
  apply Sigma.ext
  · rfl
  · exact heq_of_eq
      ((Finset.card_eq_one_iff_existsUnique.mp hcard).unique
        ((sequence.pieces firstIndex).1.data.incidence.mem_portsOfEdge
          _ firstPort |>.mpr rfl)
        ((sequence.pieces firstIndex).1.data.incidence.mem_portsOfEdge
          _ secondPort |>.mpr hlocalEdge.symm))

/-- Under global eligibility, a lower-top role and an upper-bottom role
cannot share a tagged source edge. -/
theorem equation588MatchedEndRoleSource_leftTop_ne_rightBottom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (left right : Equation588InterfaceOccurrence sequence) :
    equation588MatchedEndRoleSource sequence ⟨left, .leftTop⟩ ≠
      equation588MatchedEndRoleSource sequence ⟨right, .rightBottom⟩ := by
  intro hsource
  let leftRole : Equation588MatchedEndRole sequence := ⟨left, .leftTop⟩
  let rightRole : Equation588MatchedEndRole sequence := ⟨right, .rightBottom⟩
  let leftPort := equation588MatchedEndRolePort sequence hall leftRole
  let rightPort := equation588MatchedEndRolePort sequence hall rightRole
  have hedge : equation588TaggedPortEdge sequence leftPort =
      equation588TaggedPortEdge sequence rightPort := by
    simpa [leftPort, rightPort, leftRole, rightRole] using hsource
  have hleftLocalEdge :
      (sequence.pieces left.1.1).1.data.incidence.portEdge
          (equation588EligibleInterfaceLeftPort sequence
            (equation588EligibleInterface hall left)) =
        (equation588InterfaceLeftTopEnd sequence left).1.1 :=
    ((sequence.pieces left.1.1).1.data.incidence.mem_portsOfEdge _ _).mp
      (equation588EligibleInterfaceLeftPort_spec sequence
        (equation588EligibleInterface hall left)).1
  have hcard : ((sequence.pieces leftPort.1).1.data.incidence.portsOfEdge
      ((sequence.pieces leftPort.1).1.data.incidence.portEdge leftPort.2)).card = 1 := by
    dsimp [leftPort, leftRole, equation588MatchedEndRolePort,
      equation588EligibleInterfacePortByRole]
    change ((sequence.pieces left.1.1).1.data.incidence.portsOfEdge
      ((sequence.pieces left.1.1).1.data.incidence.portEdge
        (equation588EligibleInterfaceLeftPort sequence
          (equation588EligibleInterface hall left)))).card = 1
    rw [hleftLocalEdge]
    exact (equation588Interface_left_ports_card_eq_one_iff
      sequence left).mpr (hall left).1
  have hport : leftPort = rightPort :=
    equation588TaggedPort_eq_of_edge_eq_of_card_one
      sequence leftPort rightPort hedge hcard
  have hside := congrArg (equation588TaggedPortSide sequence) hport
  have hleftSide : equation588TaggedPortSide sequence leftPort = .top := by
    simp [leftPort, leftRole]
  have hrightSide : equation588TaggedPortSide sequence rightPort = .bottom := by
    simp [rightPort, rightRole]
  rw [hleftSide, hrightSide] at hside
  exact Side.noConfusion hside

/-- The reverse cross-role collision is equally impossible. -/
theorem equation588MatchedEndRoleSource_rightBottom_ne_leftTop
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (right left : Equation588InterfaceOccurrence sequence) :
    equation588MatchedEndRoleSource sequence ⟨right, .rightBottom⟩ ≠
      equation588MatchedEndRoleSource sequence ⟨left, .leftTop⟩ := by
  exact Ne.symm (equation588MatchedEndRoleSource_leftTop_ne_rightBottom
    sequence hall left right)

/-- Global eligibility makes the role-to-source-edge map injective. -/
theorem equation588MatchedEndRoleSource_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence) :
    Function.Injective (equation588MatchedEndRoleSource sequence) := by
  rintro ⟨first, firstTag⟩ ⟨second, secondTag⟩ heq
  cases firstTag with
  | leftTop =>
      cases secondTag with
      | leftTop =>
          have hinterface :=
            equation588MatchedEndRoleSource_leftTop_injective
              sequence heq
          subst second
          rfl
      | rightBottom =>
          exact False.elim
            (equation588MatchedEndRoleSource_leftTop_ne_rightBottom
              sequence hall first second heq)
  | rightBottom =>
      cases secondTag with
      | leftTop =>
          exact False.elim
            (equation588MatchedEndRoleSource_rightBottom_ne_leftTop
              sequence hall first second heq)
      | rightBottom =>
          have hinterface :=
            equation588MatchedEndRoleSource_rightBottom_injective
              sequence heq
          subst second
          rfl

/-- Globally selected role ports are injective. -/
theorem equation588MatchedEndRolePort_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence) :
    Function.Injective
      (equation588MatchedEndRolePort sequence hall) := by
  intro first second heq
  apply equation588MatchedEndRoleSource_injective sequence hall
  simpa using congrArg (equation588TaggedPortEdge sequence) heq

/-- Every port over a matched source edge is exactly its role's globally
selected port. -/
theorem equation588TaggedPort_eq_rolePort_of_edge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (role : Equation588MatchedEndRole sequence)
    (port : Equation588TaggedPort sequence)
    (hedge : equation588TaggedPortEdge sequence port =
      equation588MatchedEndRoleSource sequence role) :
    port = equation588MatchedEndRolePort sequence hall role := by
  rcases role with ⟨interface, roleTag⟩
  cases roleTag with
  | leftTop =>
      let eligible := equation588EligibleInterface hall interface
      let chosen := equation588MatchedEndRolePort sequence hall
        (interface, Equation588MatchedEndRoleTag.leftTop)
      have hedgeChosen : equation588TaggedPortEdge sequence chosen =
          equation588TaggedPortEdge sequence port := by
        rw [equation588MatchedEndRolePort_edge]
        exact hedge.symm
      have hlocalEdge :
          (sequence.pieces interface.1.1).1.data.incidence.portEdge
              (equation588EligibleInterfaceLeftPort sequence eligible) =
            (equation588InterfaceLeftTopEnd sequence interface).1.1 :=
        ((sequence.pieces interface.1.1).1.data.incidence.mem_portsOfEdge
          _ _).mp
            (equation588EligibleInterfaceLeftPort_spec sequence eligible).1
      have hcard : ((sequence.pieces chosen.1).1.data.incidence.portsOfEdge
          ((sequence.pieces chosen.1).1.data.incidence.portEdge chosen.2)).card = 1 := by
        dsimp [chosen, equation588MatchedEndRolePort,
          equation588EligibleInterfacePortByRole]
        change ((sequence.pieces interface.1.1).1.data.incidence.portsOfEdge
          ((sequence.pieces interface.1.1).1.data.incidence.portEdge
            (equation588EligibleInterfaceLeftPort sequence eligible))).card = 1
        rw [hlocalEdge]
        exact (equation588Interface_left_ports_card_eq_one_iff
          sequence interface).mpr (hall interface).1
      exact (equation588TaggedPort_eq_of_edge_eq_of_card_one
        sequence chosen port hedgeChosen hcard).symm
  | rightBottom =>
      let eligible := equation588EligibleInterface hall interface
      let chosen := equation588MatchedEndRolePort sequence hall
        (interface, Equation588MatchedEndRoleTag.rightBottom)
      have hedgeChosen : equation588TaggedPortEdge sequence chosen =
          equation588TaggedPortEdge sequence port := by
        rw [equation588MatchedEndRolePort_edge]
        exact hedge.symm
      have hlocalEdge :
          (sequence.pieces
            (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portEdge
              (equation588EligibleInterfaceRightPort sequence eligible) =
            (equation588InterfaceRightBottomEnd sequence interface).1.1 :=
        ((sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence
            |>.mem_portsOfEdge _ _).mp
              (equation588EligibleInterfaceRightPort_spec sequence eligible).1
      have hcard : ((sequence.pieces chosen.1).1.data.incidence.portsOfEdge
          ((sequence.pieces chosen.1).1.data.incidence.portEdge chosen.2)).card = 1 := by
        dsimp [chosen, equation588MatchedEndRolePort,
          equation588EligibleInterfacePortByRole]
        change ((sequence.pieces
          (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portsOfEdge
            ((sequence.pieces
              (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.portEdge
                (equation588EligibleInterfaceRightPort sequence eligible))).card = 1
        rw [hlocalEdge]
        exact (equation588Interface_right_ports_card_eq_one_iff
          sequence interface).mpr (hall interface).2
      exact (equation588TaggedPort_eq_of_edge_eq_of_card_one
        sequence chosen port hedgeChosen hcard).symm

/-- A tagged port lies over the matched source-edge range exactly when it is
the globally selected port of a unique matched-end role. -/
theorem equation588TaggedPortEdge_mem_iff_existsUnique_rolePort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (port : Equation588TaggedPort sequence) :
    equation588TaggedPortEdge sequence port ∈
        equation588MatchedTaggedEndEdges sequence ↔
      ∃! role : Equation588MatchedEndRole sequence,
        port = equation588MatchedEndRolePort sequence hall role := by
  constructor
  · intro hmatched
    rcases (equation588_mem_matchedTaggedEndEdges sequence _).mp hmatched with
      ⟨role, hsource⟩
    have hport := equation588TaggedPort_eq_rolePort_of_edge_eq
      sequence hall role port hsource.symm
    refine ⟨role, hport, ?_⟩
    intro other hother
    apply equation588MatchedEndRolePort_injective sequence hall
    exact hother.symm.trans hport
  · rintro ⟨role, hport, _⟩
    apply (equation588_mem_matchedTaggedEndEdges sequence _).mpr
    refine ⟨role, ?_⟩
    rw [hport, equation588MatchedEndRolePort_edge]

/-- The unique role whose source is a tagged edge in the matched range. -/
noncomputable def equation588MatchedEndRoleOfEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588TaggedEdge sequence)
    (hmatched : edge ∈ equation588MatchedTaggedEndEdges sequence) :
    Equation588MatchedEndRole sequence :=
  Classical.choose
    ((equation588_mem_matchedTaggedEndEdges sequence edge).mp hmatched)

@[simp] theorem equation588MatchedEndRoleOfEdge_source
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588TaggedEdge sequence)
    (hmatched : edge ∈ equation588MatchedTaggedEndEdges sequence) :
    equation588MatchedEndRoleSource sequence
        (equation588MatchedEndRoleOfEdge sequence edge hmatched) = edge :=
  Classical.choose_spec
    ((equation588_mem_matchedTaggedEndEdges sequence edge).mp hmatched)

/-- The chosen matched-edge role is independent of its existential witness
and equals any role with that source. -/
theorem equation588MatchedEndRoleOfEdge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (edge : Equation588TaggedEdge sequence)
    (hmatched : edge ∈ equation588MatchedTaggedEndEdges sequence)
    (role : Equation588MatchedEndRole sequence)
    (hrole : equation588MatchedEndRoleSource sequence role = edge) :
    equation588MatchedEndRoleOfEdge sequence edge hmatched = role := by
  apply equation588MatchedEndRoleSource_injective sequence hall
  exact (equation588MatchedEndRoleOfEdge_source
    sequence edge hmatched).trans hrole.symm

/-- Candidate replacement slot targeted by every tagged source port.  This
is only exact slot redirection, not a `RawIncidence.portEdge` field. -/
noncomputable def equation588CandidatePortEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (_hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (port : Equation588TaggedPort sequence) :
    Equation588CandidateReplacementSlot sequence :=
  if hmatched : equation588TaggedPortEdge sequence port ∈
      equation588MatchedTaggedEndEdges sequence then
    equation588CandidateSlotOfMatchedEndRole
      (equation588MatchedEndRoleOfEdge sequence
        (equation588TaggedPortEdge sequence port) hmatched)
  else
    Sum.inl ⟨equation588TaggedPortEdge sequence port, hmatched⟩

/-- A port whose source edge is unmatched points to that exact retained
tagged edge. -/
@[simp] theorem equation588CandidatePortEdge_retained
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (port : Equation588TaggedPort sequence)
    (hunmatched : equation588TaggedPortEdge sequence port ∉
      equation588MatchedTaggedEndEdges sequence) :
    equation588CandidatePortEdge sequence hall port =
      Sum.inl ⟨equation588TaggedPortEdge sequence port, hunmatched⟩ := by
  simp [equation588CandidatePortEdge, hunmatched]

/-- Every port over a role source points to that role's interface slot. -/
theorem equation588CandidatePortEdge_of_role_source
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (role : Equation588MatchedEndRole sequence)
    (port : Equation588TaggedPort sequence)
    (hedge : equation588TaggedPortEdge sequence port =
      equation588MatchedEndRoleSource sequence role) :
    equation588CandidatePortEdge sequence hall port =
      equation588CandidateSlotOfMatchedEndRole role := by
  have hmatched : equation588TaggedPortEdge sequence port ∈
      equation588MatchedTaggedEndEdges sequence :=
    (equation588_mem_matchedTaggedEndEdges sequence _).mpr
      ⟨role, hedge.symm⟩
  rw [equation588CandidatePortEdge]
  split
  · rename_i hproof
    congr 1
    exact equation588MatchedEndRoleOfEdge_eq
      sequence hall _ hproof role hedge.symm
  · rename_i hfalse
    exact False.elim (hfalse hmatched)

/-- In particular, the globally selected port of each role points to the
role's interface slot. -/
@[simp] theorem equation588CandidatePortEdge_rolePort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (hall : Equation588AllInterfaceEndpointsNonempty sequence)
    (role : Equation588MatchedEndRole sequence) :
    equation588CandidatePortEdge sequence hall
        (equation588MatchedEndRolePort sequence hall role) =
      equation588CandidateSlotOfMatchedEndRole role :=
  equation588CandidatePortEdge_of_role_source
    sequence hall role _
      (equation588MatchedEndRolePort_edge sequence hall role)

/-! ## Identity bridges for unchanged tagged carriers -/

/-- All source atoms, tagged by their selected piece. -/
abbrev Equation588TaggedAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Atom

/-- All source links, tagged by their selected piece. -/
abbrev Equation588TaggedLink
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Link

/-- Tagged source atom incident to a tagged source port. -/
def equation588TaggedPortAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (port : Equation588TaggedPort sequence) :
    Equation588TaggedAtom sequence :=
  ⟨port.1, (sequence.pieces port.1).1.data.incidence.portAtom port.2⟩

noncomputable instance equation588TaggedAtomFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588TaggedAtom sequence) :=
  Fintype.ofFinite _

noncomputable instance equation588TaggedPortFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588TaggedPort sequence) :=
  Fintype.ofFinite _

noncomputable instance equation588TaggedLinkFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Fintype (Equation588TaggedLink sequence) :=
  Fintype.ofFinite _

/-- Explicit implementation bridge for the unchanged tagged atom carrier. -/
def equation588TaggedAtomEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588TaggedAtom sequence ≃
      Identity .atom (Fintype.card (Equation588TaggedAtom sequence)) :=
  (Fintype.equivFin (Equation588TaggedAtom sequence)).trans
    Identity.equivFin.symm

/-- Explicit implementation bridge for the unchanged tagged port carrier. -/
def equation588TaggedPortEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588TaggedPort sequence ≃
      Identity .port (Fintype.card (Equation588TaggedPort sequence)) :=
  (Fintype.equivFin (Equation588TaggedPort sequence)).trans
    Identity.equivFin.symm

/-- Explicit implementation bridge for the unchanged tagged link carrier. -/
def equation588TaggedLinkEquivIdentity
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588TaggedLink sequence ≃
      Identity .link (Fintype.card (Equation588TaggedLink sequence)) :=
  (Fintype.equivFin (Equation588TaggedLink sequence)).trans
    Identity.equivFin.symm

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable instance equation588TaggedPortFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588TaggedPort parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588AllInterfaceEndpointsNonempty :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588AllInterfaceEndpointsNonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidatePortEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588AllInterfaceEndpointsNonempty parameters ell H
              sequence →
            @Equation588TaggedPort parameters ell H
                sequence →
              @Equation588CandidateReplacementSlot parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidatePortEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidatePortEdge_of_role_source :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence)
    (role :
      @Equation588MatchedEndRole parameters ell H
        sequence)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence port)
        (@equation588MatchedEndRoleSource parameters ell H
          sequence role) →
      Eq.{1}
        (@equation588CandidatePortEdge parameters ell H
          sequence hall port)
        (@equation588CandidateSlotOfMatchedEndRole parameters ell H
          sequence role) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidatePortEdge_of_role_source parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidatePortEdge_retained :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (hunmatched :
      ¬Membership.mem.{0, 0}
          (@equation588MatchedTaggedEndEdges parameters ell H
            sequence)
          (@equation588TaggedPortEdge parameters ell H
            sequence port)),
    Eq.{1}
      (@equation588CandidatePortEdge parameters ell H
        sequence hall port)
      (Sum.inl.{0, 0}
        (Subtype.mk.{1}
          (@equation588TaggedPortEdge parameters ell H
            sequence port)
          hunmatched)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidatePortEdge_retained parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588EligibleInterface :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588AllInterfaceEndpointsNonempty parameters ell H
              sequence →
            @Equation588InterfaceOccurrence parameters ell H
                sequence →
              @Equation588EligibleInterfaceBond parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588EligibleInterface parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588MatchedEndRoleOfEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          (edge :
              @Equation588TaggedEdge parameters ell H
                sequence) →
            Membership.mem.{0, 0}
                (@equation588MatchedTaggedEndEdges parameters ell H
                  sequence)
                edge →
              @Equation588MatchedEndRole parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleOfEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleOfEdge_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence →
      ∀
        (edge :
          @Equation588TaggedEdge parameters ell H
            sequence)
        (hmatched :
          Membership.mem.{0, 0}
            (@equation588MatchedTaggedEndEdges parameters ell H
              sequence)
            edge)
        (role :
          @Equation588MatchedEndRole parameters ell H
            sequence),
        Eq.{1}
            (@equation588MatchedEndRoleSource parameters ell H
              sequence role)
            edge →
          Eq.{1}
            (@equation588MatchedEndRoleOfEdge parameters ell H
              sequence edge hmatched)
            role :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleOfEdge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MatchedEndRoleOfEdge_source :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      @Equation588TaggedEdge parameters ell H
        sequence)
    (hmatched :
      Membership.mem.{0, 0}
        (@equation588MatchedTaggedEndEdges parameters ell H
          sequence)
        edge),
    Eq.{1}
      (@equation588MatchedEndRoleSource parameters ell H
        sequence
        (@equation588MatchedEndRoleOfEdge parameters ell H
          sequence edge hmatched))
      edge :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleOfEdge_source parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588MatchedEndRolePort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588AllInterfaceEndpointsNonempty parameters ell H
              sequence →
            @Equation588MatchedEndRole parameters ell H
                sequence →
              @Equation588TaggedPort parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRolePort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidatePortEdge_rolePort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence)
    (role :
      @Equation588MatchedEndRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588CandidatePortEdge parameters ell H
        sequence hall
        (@equation588MatchedEndRolePort parameters ell H
          sequence hall role))
      (@equation588CandidateSlotOfMatchedEndRole parameters ell H
        sequence role) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidatePortEdge_rolePort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MatchedEndRolePort_edge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence)
    (role :
      @Equation588MatchedEndRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588TaggedPortEdge parameters ell H
        sequence
        (@equation588MatchedEndRolePort parameters ell H
          sequence hall role))
      (@equation588MatchedEndRoleSource parameters ell H
        sequence role) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRolePort_edge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRolePort_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence),
    Function.Injective.{1, 1}
      (@equation588MatchedEndRolePort parameters ell H
        sequence hall) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRolePort_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588MatchedEndRolePort_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      Equation588AllInterfaceEndpointsNonempty
        sequence)
    (role :
      Equation588MatchedEndRole
        sequence),
    Eq.{1}
      (equation588TaggedPortSide
        sequence
        (equation588MatchedEndRolePort
          sequence hall role))
      (match Prod.snd.{0, 0} role with
      | Equation588MatchedEndRoleTag.leftTop => Side.top
      | Equation588MatchedEndRoleTag.rightBottom => Side.bottom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRolePort_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence →
      Function.Injective.{1, 1}
        (@equation588MatchedEndRoleSource parameters ell H
          sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_leftTop_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Function.Injective.{1, 1}
      fun
        (interface :
          @Equation588InterfaceOccurrence parameters ell H
            sequence) =>
      @equation588MatchedEndRoleSource parameters ell H
        sequence
        (Prod.mk.{0, 0} interface Equation588MatchedEndRoleTag.leftTop) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_leftTop_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_leftTop_ne_rightBottom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence →
      ∀
        (left right :
          @Equation588InterfaceOccurrence parameters ell H
            sequence),
        Ne.{1}
          (@equation588MatchedEndRoleSource parameters ell H
            sequence
            (Prod.mk.{0, 0} left Equation588MatchedEndRoleTag.leftTop))
          (@equation588MatchedEndRoleSource parameters ell H
            sequence
            (Prod.mk.{0, 0} right
              Equation588MatchedEndRoleTag.rightBottom)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_leftTop_ne_rightBottom parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_rightBottom_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Function.Injective.{1, 1}
      fun
        (interface :
          @Equation588InterfaceOccurrence parameters ell H
            sequence) =>
      @equation588MatchedEndRoleSource parameters ell H
        sequence
        (Prod.mk.{0, 0} interface Equation588MatchedEndRoleTag.rightBottom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_rightBottom_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588MatchedEndRoleSource_rightBottom_ne_leftTop :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence →
      ∀
        (right left :
          @Equation588InterfaceOccurrence parameters ell H
            sequence),
        Ne.{1}
          (@equation588MatchedEndRoleSource parameters ell H
            sequence
            (Prod.mk.{0, 0} right
              Equation588MatchedEndRoleTag.rightBottom))
          (@equation588MatchedEndRoleSource parameters ell H
            sequence
            (Prod.mk.{0, 0} left Equation588MatchedEndRoleTag.leftTop)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588MatchedEndRoleSource_rightBottom_ne_leftTop parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :=
  Σ k : PositiveCumulantLayerIndex ell.1,
    (sequence.pieces k).1.data.incidence.Atom

noncomputable instance equation588TaggedAtomFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588TaggedAtom parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedAtomFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedAtomEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588TaggedAtom parameters ell H
              sequence)
            (Identity CarrierKind.atom
              (Fintype.card.{0}
                (@Equation588TaggedAtom parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedAtomEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedLink :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588TaggedLink parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588TaggedLinkFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Fintype.{0}
            (@Equation588TaggedLink parameters ell H
              sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedLinkFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedLinkEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588TaggedLink parameters ell H
              sequence)
            (Identity CarrierKind.link
              (Fintype.card.{0}
                (@Equation588TaggedLink parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedLinkEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPort_eq_of_edge_eq_of_card_one :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (first second :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence first)
        (@equation588TaggedPortEdge parameters ell H
          sequence second) →
      Eq.{1}
          (Finset.card.{0}
            (RawIncidence.portsOfEdge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (Sigma.fst.{0, 0} first)))))
              (RawIncidence.portEdge
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (Sigma.fst.{0, 0} first)))))
                (Sigma.snd.{0, 0} first))))
          (OfNat.ofNat.{0} 1) →
        Eq.{1} first second :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPort_eq_of_edge_eq_of_card_one parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPort_eq_rolePort_of_edge_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence)
    (role :
      @Equation588MatchedEndRole parameters ell H
        sequence)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence port)
        (@equation588MatchedEndRoleSource parameters ell H
          sequence role) →
      Eq.{1} port
        (@equation588MatchedEndRolePort parameters ell H
          sequence hall role) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPort_eq_rolePort_of_edge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedPortAtom :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedPort parameters ell H
              sequence →
            @Equation588TaggedAtom parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortAtom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPortEdge_mem_iff_existsUnique_rolePort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hall :
      @Equation588AllInterfaceEndpointsNonempty parameters ell H
        sequence)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Membership.mem.{0, 0}
        (@equation588MatchedTaggedEndEdges parameters ell H
          sequence)
        (@equation588TaggedPortEdge parameters ell H
          sequence port) ↔
      ExistsUnique.{1}
        fun
          (role :
            @Equation588MatchedEndRole parameters ell H
              sequence) =>
        Eq.{1} port
          (@equation588MatchedEndRolePort parameters ell H
            sequence hall role) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortEdge_mem_iff_existsUnique_rolePort parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedPortEquivIdentity :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588TaggedPort parameters ell H
              sequence)
            (Identity CarrierKind.port
              (Fintype.card.{0}
                (@Equation588TaggedPort parameters ell H
                  sequence))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortEquivIdentity parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
