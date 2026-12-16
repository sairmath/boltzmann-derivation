module

public import Boltzmann.HardSphere.Equation588AllEligiblePortRedirection
public import Boltzmann.HardSphere.Equation588GlobalEdgeSlotCarrier

/-!
# Global port redirection for equation (5.88)

This file completes the pointwise port partition for the unconditional global
edge-slot carrier.  A tagged source port can never belong to an empty source
occurrence.  If its source edge is consumed by a maximal-gap compression, the
port is the uniquely selected role port of that compression boundary;
otherwise its source edge is a surviving literal edge.  This yields an exact
equivalence between all tagged source ports and the disjoint union of ports on
surviving source edges with globally role-tagged compression boundaries.

The resulting total map targets the exact global edge-slot carrier.  Its image
contains only surviving source slots and compression-bond slots; retained
all-empty ends have no ports.  Every statement below is pointwise.  No fact is
deduced from an aggregate cardinality identity, and no `RawIncidence`, line
path, lifespan, layer, link, or molecule-well-formedness data are constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Empty occurrences cannot carry tagged ports -/

/-- The exact source occurrence containing a tagged source port is nonempty.
The proof uses the singleton edge fiber of an empty line and the pointwise
empty-end port prohibition. -/
theorem equation588TaggedPortOccurrence_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence) :
    ¬ Equation588PushoutLineOccurrenceIsEmpty
      (equation588TaggedEdgeOccurrence sequence
        (equation588TaggedPortEdge sequence port)) := by
  intro empty
  rcases port with ⟨piece, port⟩
  let M := (sequence.pieces piece).1
  let line := M.data.incidence.lineOfEdge (M.data.incidence.portEdge port)
  have singleton : M.data.incidence.edgesOfLine line =
      {(M.wellFormed.lineEndWellFormed.bottomEndOf line).1} :=
    M.wellFormed.linePathWellFormed
      |>.edgesOfLine_eq_singleton_of_bottom_emptyEnd line empty
  have edgeMem : M.data.incidence.portEdge port ∈
      M.data.incidence.edgesOfLine line := by
    exact M.data.incidence.mem_edgesOfLine_owner _
  have edgeEq : M.data.incidence.portEdge port =
      (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
    rw [singleton] at edgeMem
    simpa using edgeMem
  have noPorts : M.data.incidence.portsOfEdge
      (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 = ∅ :=
    M.data.incidence.portsOfEdge_eq_empty_of_emptyEnd
      M.wellFormed.emptyEndsHaveNoPorts empty
  have portMem : port ∈
      M.data.incidence.portsOfEdge (M.data.incidence.portEdge port) :=
    (M.data.incidence.mem_portsOfEdge _ port).mpr rfl
  rw [edgeEq, noPorts] at portMem
  simp at portMem

/-! ## Unique compression boundary of a consumed port -/

/-- Every tagged source port on a selected global compression endpoint is
exactly the selected role port of that endpoint.  Endpoint arity is obtained
from the corresponding nonempty occurrence, separately for the two roles. -/
theorem equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence)
    (port : Equation588TaggedPort sequence)
    (edgeEq : equation588TaggedPortEdge sequence port =
      equation588GlobalCompressionBoundaryEdgeByRole
        boundary.1 boundary.2) :
    port = equation588GlobalCompressionBoundaryPort boundary := by
  rcases boundary with ⟨bond, role⟩
  let run := equation588GlobalCompressionBondRun bond
  let chosen := equation588GlobalCompressionBoundaryPort (bond, role)
  have chosenEdgeEq : equation588TaggedPortEdge sequence chosen =
      equation588TaggedPortEdge sequence port := by
    rw [equation588GlobalCompressionBoundaryPort_edge]
    exact edgeEq.symm
  cases role with
  | leftTop =>
      have localEdge :
          (sequence.pieces run.lower.1.1).1.data.incidence.portEdge
              (equation588MaximalEmptyRunCompressionLowerPort run) =
            (equation588PushoutLineOccurrenceTopEdge run.lower).2 :=
        ((sequence.pieces run.lower.1.1).1.data.incidence
          |>.mem_portsOfEdge _ _).mp
            (equation588MaximalEmptyRunCompressionLowerPort_spec run).1
      have topNonempty :
          (sequence.pieces run.lower.1.1).1.data.incidence.edgeForm
              (equation588PushoutLineOccurrenceTopEdge run.lower).2 ≠
            .emptyEnd :=
        ((sequence.pieces run.lower.1.1).1.wellFormed.linePathWellFormed
          |>.exists_traversal_of_bottom_not_emptyEnd
            run.lower.1.2 run.lower_nonempty).1
      have topEnd :
          (equation588PushoutLineOccurrenceTopEdge run.lower).2 ∈
            (sequence.pieces run.lower.1.1).1.data.incidence.endEdges :=
        ((sequence.pieces run.lower.1.1).1.data.incidence.mem_topEndEdges _).mp
          ((sequence.pieces run.lower.1.1).1.wellFormed.lineEndWellFormed
            |>.topEndOf run.lower.1.2).2 |>.1
      have cardOne :
          ((sequence.pieces chosen.1).1.data.incidence.portsOfEdge
            ((sequence.pieces chosen.1).1.data.incidence.portEdge
              chosen.2)).card = 1 := by
        dsimp [chosen, equation588GlobalCompressionBoundaryPort,
          equation588MaximalEmptyRunCompressionPortByRole, run]
        rw [localEdge]
        exact (equation588_end_ports_card_eq_one_iff_not_empty
          (sequence.pieces run.lower.1.1).1.data.incidence
          (sequence.pieces run.lower.1.1).1.wellFormed.nonemptyEndsHaveOnePort
          (sequence.pieces run.lower.1.1).1.wellFormed.emptyEndsHaveNoPorts
          _ topEnd).mpr topNonempty
      exact (equation588TaggedPort_eq_of_edge_eq_of_card_one
        sequence chosen port chosenEdgeEq cardOne).symm
  | rightBottom =>
      have localEdge :
          (sequence.pieces run.upper.1.1).1.data.incidence.portEdge
              (equation588MaximalEmptyRunCompressionUpperPort run) =
            (equation588PushoutLineOccurrenceBottomEdge run.upper).2 :=
        ((sequence.pieces run.upper.1.1).1.data.incidence
          |>.mem_portsOfEdge _ _).mp
            (equation588MaximalEmptyRunCompressionUpperPort_spec run).1
      have bottomEnd :
          (equation588PushoutLineOccurrenceBottomEdge run.upper).2 ∈
            (sequence.pieces run.upper.1.1).1.data.incidence.endEdges :=
        ((sequence.pieces run.upper.1.1).1.data.incidence.mem_bottomEndEdges _).mp
          ((sequence.pieces run.upper.1.1).1.wellFormed.lineEndWellFormed
            |>.bottomEndOf run.upper.1.2).2 |>.1
      have cardOne :
          ((sequence.pieces chosen.1).1.data.incidence.portsOfEdge
            ((sequence.pieces chosen.1).1.data.incidence.portEdge
              chosen.2)).card = 1 := by
        dsimp [chosen, equation588GlobalCompressionBoundaryPort,
          equation588MaximalEmptyRunCompressionPortByRole, run]
        rw [localEdge]
        exact (equation588_end_ports_card_eq_one_iff_not_empty
          (sequence.pieces run.upper.1.1).1.data.incidence
          (sequence.pieces run.upper.1.1).1.wellFormed.nonemptyEndsHaveOnePort
          (sequence.pieces run.upper.1.1).1.wellFormed.emptyEndsHaveNoPorts
          _ bottomEnd).mpr run.upper_nonempty
      exact (equation588TaggedPort_eq_of_edge_eq_of_card_one
        sequence chosen port chosenEdgeEq cardOne).symm

/-- A tagged port has a consumed source edge exactly when it is the selected
source port of a unique globally role-tagged compression boundary. -/
theorem equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence) :
    Equation588TaggedEdgeConsumed
        (equation588TaggedPortEdge sequence port) ↔
      ∃! boundary : Equation588GlobalCompressionBoundaryRole sequence,
        port = equation588GlobalCompressionBoundaryPort boundary := by
  constructor
  · rintro ⟨bond, role, edgeEq⟩
    let boundary : Equation588GlobalCompressionBoundaryRole sequence :=
      (bond, role)
    have portEq : port = equation588GlobalCompressionBoundaryPort boundary :=
      equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
        boundary port edgeEq.symm
    refine ⟨boundary, portEq, ?_⟩
    intro other otherEq
    apply equation588GlobalCompressionBoundaryPort_injective
    exact otherEq.symm.trans portEq
  · rintro ⟨boundary, portEq, _⟩
    refine ⟨boundary.1, boundary.2, ?_⟩
    rw [portEq, equation588GlobalCompressionBoundaryPort_edge]

/-- The unique global compression boundary selected by a port whose source
edge is consumed. -/
noncomputable def equation588GlobalCompressionBoundaryOfConsumedPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (consumed : Equation588TaggedEdgeConsumed
      (equation588TaggedPortEdge sequence port)) :
    Equation588GlobalCompressionBoundaryRole sequence :=
  Classical.choose
    ((equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort port).mp
      consumed)

@[simp] theorem equation588GlobalCompressionBoundaryOfConsumedPort_port
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (consumed : Equation588TaggedEdgeConsumed
      (equation588TaggedPortEdge sequence port)) :
    equation588GlobalCompressionBoundaryPort
        (equation588GlobalCompressionBoundaryOfConsumedPort port consumed) =
      port := by
  exact (Classical.choose_spec
    ((equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort port).mp
      consumed)).1.symm

/-- The consumed-port boundary selector recovers any explicit boundary whose
selected source port is the given port. -/
theorem equation588GlobalCompressionBoundaryOfConsumedPort_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (consumed : Equation588TaggedEdgeConsumed
      (equation588TaggedPortEdge sequence port))
    (boundary : Equation588GlobalCompressionBoundaryRole sequence)
    (portEq : port = equation588GlobalCompressionBoundaryPort boundary) :
    equation588GlobalCompressionBoundaryOfConsumedPort port consumed =
      boundary := by
  exact (Classical.choose_spec
    ((equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort port).mp
      consumed)).2 boundary portEq |>.symm

/-! ## Exact tagged-port partition -/

/-- Tagged source ports whose literal source edge survives as a literal final
edge slot. -/
abbrev Equation588SurvivingTaggedPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :=
  {port : Equation588TaggedPort sequence //
    Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence port)}

/-- Pointwise partition of every tagged source port into a surviving literal
port or the unique role of a global compression boundary. -/
noncomputable def equation588TaggedPortPartition
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence) :
    Equation588SurvivingTaggedPort sequence ⊕
      Equation588GlobalCompressionBoundaryRole sequence := by
  classical
  exact if consumed : Equation588TaggedEdgeConsumed
        (equation588TaggedPortEdge sequence port) then
      Sum.inr
        (equation588GlobalCompressionBoundaryOfConsumedPort port consumed)
    else
      Sum.inl ⟨port,
        equation588TaggedPortOccurrence_nonempty port, consumed⟩

@[simp] theorem equation588TaggedPortPartition_of_survives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (survives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence port)) :
    equation588TaggedPortPartition port = Sum.inl ⟨port, survives⟩ := by
  classical
  simp only [equation588TaggedPortPartition, dite_eq_right survives.2]

@[simp] theorem equation588TaggedPortPartition_boundaryPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588TaggedPortPartition
        (equation588GlobalCompressionBoundaryPort boundary) =
      Sum.inr boundary := by
  have consumed : Equation588TaggedEdgeConsumed
      (equation588TaggedPortEdge sequence
        (equation588GlobalCompressionBoundaryPort boundary)) := by
    refine ⟨boundary.1, boundary.2, ?_⟩
    exact (equation588GlobalCompressionBoundaryPort_edge boundary).symm
  classical
  simp only [equation588TaggedPortPartition, dite_eq_left consumed]
  rw [equation588GlobalCompressionBoundaryOfConsumedPort_eq
    _ consumed boundary rfl]

/-- Explicit representation equivalence for the complete global source-port
partition.  It preserves the dependent tagged source carrier on the left and
the exact maximal-gap role carrier on the compression branch. -/
noncomputable def equation588TaggedPortEquivSurvivingOrBoundary
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    Equation588TaggedPort sequence ≃
      Equation588SurvivingTaggedPort sequence ⊕
        Equation588GlobalCompressionBoundaryRole sequence where
  toFun := equation588TaggedPortPartition
  invFun partition :=
    match partition with
    | Sum.inl port => port.1
    | Sum.inr boundary => equation588GlobalCompressionBoundaryPort boundary
  left_inv port := by
    rw [equation588TaggedPortPartition]
    split
    · rename_i consumed
      exact equation588GlobalCompressionBoundaryOfConsumedPort_port
        port consumed
    · rfl
  right_inv partition := by
    rcases partition with port | boundary
    · exact equation588TaggedPortPartition_of_survives port.1 port.2
    · exact equation588TaggedPortPartition_boundaryPort boundary

/-- Exact left-branch fiber of the tagged-port partition equivalence. -/
theorem equation588TaggedPortPartition_eq_source_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (surviving : Equation588SurvivingTaggedPort sequence) :
    equation588TaggedPortPartition port = Sum.inl surviving ↔
      port = surviving.1 := by
  constructor
  · intro partitionEq
    calc
      port = (equation588TaggedPortEquivSurvivingOrBoundary sequence).symm
          (equation588TaggedPortEquivSurvivingOrBoundary sequence port) :=
        ((equation588TaggedPortEquivSurvivingOrBoundary sequence)
          |>.symm_apply_apply port).symm
      _ = (equation588TaggedPortEquivSurvivingOrBoundary sequence).symm
          (Sum.inl surviving) := congrArg
            (equation588TaggedPortEquivSurvivingOrBoundary sequence).symm
            partitionEq
      _ = surviving.1 := rfl
  · intro portEq
    subst port
    exact equation588TaggedPortPartition_of_survives surviving.1 surviving.2

/-- Exact right-branch fiber of the tagged-port partition equivalence. -/
theorem equation588TaggedPortPartition_eq_boundary_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588TaggedPortPartition port = Sum.inr boundary ↔
      port = equation588GlobalCompressionBoundaryPort boundary := by
  constructor
  · intro partitionEq
    calc
      port = (equation588TaggedPortEquivSurvivingOrBoundary sequence).symm
          (equation588TaggedPortEquivSurvivingOrBoundary sequence port) :=
        ((equation588TaggedPortEquivSurvivingOrBoundary sequence)
          |>.symm_apply_apply port).symm
      _ = (equation588TaggedPortEquivSurvivingOrBoundary sequence).symm
          (Sum.inr boundary) := congrArg
            (equation588TaggedPortEquivSurvivingOrBoundary sequence).symm
            partitionEq
      _ = equation588GlobalCompressionBoundaryPort boundary := rfl
  · intro portEq
    subst port
    exact equation588TaggedPortPartition_boundaryPort boundary

/-! ## Total edge-slot map and exact fibers -/

/-- Total global edge slot targeted by a tagged source port.  Surviving ports
retain their literal tagged edge, while a consumed endpoint port targets the
single bond slot of its uniquely determined maximal gap. -/
noncomputable def equation588GlobalPortEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence) :
    Equation588GlobalEdgeSlot sequence :=
  match equation588TaggedPortPartition port with
  | Sum.inl surviving => Sum.inl
      ⟨equation588TaggedPortEdge sequence surviving.1, surviving.2⟩
  | Sum.inr boundary => Sum.inr (Sum.inl boundary.1)

@[simp] theorem equation588GlobalPortEdge_of_survives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (survives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence port)) :
    equation588GlobalPortEdge port =
      Sum.inl ⟨equation588TaggedPortEdge sequence port, survives⟩ := by
  rw [equation588GlobalPortEdge,
    equation588TaggedPortPartition_of_survives port survives]

@[simp] theorem equation588GlobalPortEdge_boundaryPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588GlobalPortEdge
        (equation588GlobalCompressionBoundaryPort boundary) =
      Sum.inr (Sum.inl boundary.1) := by
  rw [equation588GlobalPortEdge,
    equation588TaggedPortPartition_boundaryPort boundary]

/-- A total port target is a surviving source slot exactly when its literal
source edge is that surviving edge. -/
theorem equation588GlobalPortEdge_eq_source_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (edge : Equation588SurvivingTaggedEdge sequence) :
    equation588GlobalPortEdge port = Sum.inl edge ↔
      equation588TaggedPortEdge sequence port = edge.1 := by
  constructor
  · intro targetEq
    rw [equation588GlobalPortEdge] at targetEq
    cases partitionEq : equation588TaggedPortPartition port with
    | inl surviving =>
        rw [partitionEq] at targetEq
        have portEq : port = surviving.1 :=
          (equation588TaggedPortPartition_eq_source_iff
            port surviving).mp partitionEq
        rw [portEq]
        exact congrArg Subtype.val (Sum.inl.inj targetEq)
    | inr boundary =>
        rw [partitionEq] at targetEq
        simp at targetEq
  · intro edgeEq
    have survives : Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge sequence port) := by
      rw [edgeEq]
      exact edge.2
    rw [equation588GlobalPortEdge_of_survives port survives]
    congr

/-- A total port target is a compression-bond slot exactly when the source
port is one of that bond's two role-selected boundary ports. -/
theorem equation588GlobalPortEdge_eq_bond_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (bond : Equation588GlobalCompressionBond sequence) :
    equation588GlobalPortEdge port = Sum.inr (Sum.inl bond) ↔
      ∃ role : Equation588MatchedEndRoleTag,
        port = equation588GlobalCompressionBoundaryPort (bond, role) := by
  constructor
  · intro targetEq
    rw [equation588GlobalPortEdge] at targetEq
    cases partitionEq : equation588TaggedPortPartition port with
    | inl surviving =>
        rw [partitionEq] at targetEq
        simp at targetEq
    | inr boundary =>
        rw [partitionEq] at targetEq
        have bondEq : boundary.1 = bond := Sum.inl.inj (Sum.inr.inj targetEq)
        refine ⟨boundary.2, ?_⟩
        have portEq : port =
            equation588GlobalCompressionBoundaryPort boundary :=
          (equation588TaggedPortPartition_eq_boundary_iff
            port boundary).mp partitionEq
        subst bond
        exact portEq
  · rintro ⟨role, portEq⟩
    rw [portEq, equation588GlobalPortEdge_boundaryPort]

/-- Retained all-empty edge slots have no source-port fiber. -/
theorem equation588GlobalPortEdge_ne_allEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence)
    (line : Equation588AllEmptyPushoutLine sequence) :
    equation588GlobalPortEdge port ≠ Sum.inr (Sum.inr line) := by
  intro targetEq
  rw [equation588GlobalPortEdge] at targetEq
  cases partitionEq : equation588TaggedPortPartition port with
  | inl surviving =>
      rw [partitionEq] at targetEq
      simp at targetEq
  | inr boundary =>
      rw [partitionEq] at targetEq
      simp at targetEq

/-- Every total port target has the same exact pushout-line owner as its
literal source edge. -/
theorem equation588GlobalPortEdge_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (port : Equation588TaggedPort sequence) :
    equation588GlobalEdgeSlotOwner sequence
        (equation588GlobalPortEdge port) =
      equation588PushoutLineMk sequence
        (equation588TaggedEdgeOwner sequence
          (equation588TaggedPortEdge sequence port)) := by
  rw [equation588GlobalPortEdge]
  cases partitionEq : equation588TaggedPortPartition port with
  | inl surviving =>
      simp only [equation588GlobalEdgeSlotOwner]
      have portEq : port = surviving.1 :=
        (equation588TaggedPortPartition_eq_source_iff
          port surviving).mp partitionEq
      rw [portEq]
  | inr boundary =>
      simp only [equation588GlobalEdgeSlotOwner]
      have portEq : port =
          equation588GlobalCompressionBoundaryPort boundary :=
        (equation588TaggedPortPartition_eq_boundary_iff
          port boundary).mp partitionEq
      rw [portEq, equation588GlobalCompressionBoundaryPort_edge]
      rcases boundary with ⟨bond, role⟩
      cases role with
      | leftTop =>
          exact
            (equation588GlobalCompressionBoundaryEdgeByRole_leftTop_owner
              bond).symm
      | rightBottom =>
          exact
            (equation588GlobalCompressionBoundaryEdgeByRole_rightBottom_owner
              bond).symm

/-! ## Explicit final-slot port fibers -/

/-- Exact dependent source-port fiber of one final global edge slot. -/
abbrev Equation588GlobalEdgeSlotPortFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) :=
  {port : Equation588TaggedPort sequence //
    equation588GlobalPortEdge port = slot}

/-- Exact dependent tagged source-port fiber of one literal tagged edge. -/
abbrev Equation588TaggedEdgePortFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) :=
  {port : Equation588TaggedPort sequence //
    equation588TaggedPortEdge sequence port = edge}

noncomputable instance equation588GlobalEdgeSlotPortFiberFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) :
    Fintype (Equation588GlobalEdgeSlotPortFiber slot) :=
  Fintype.ofFinite _

noncomputable instance equation588TaggedEdgePortFiberFintype
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) :
    Fintype (Equation588TaggedEdgePortFiber edge) :=
  Fintype.ofFinite _

/-- A surviving final source slot has exactly the literal tagged source-port
fiber of its retained edge. -/
def equation588GlobalSourceSlotPortFiberEquiv
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    Equation588GlobalEdgeSlotPortFiber (Sum.inl edge) ≃
      Equation588TaggedEdgePortFiber edge.1 where
  toFun port := ⟨port.1,
    (equation588GlobalPortEdge_eq_source_iff port.1 edge).mp port.2⟩
  invFun port := ⟨port.1,
    (equation588GlobalPortEdge_eq_source_iff port.1 edge).mpr port.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Every source port in a fixed compression-bond fiber is the port of a
unique endpoint role of that same bond. -/
theorem equation588GlobalBondPortFiber_existsUnique_role
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence)
    (port : Equation588GlobalEdgeSlotPortFiber
      (Sum.inr (Sum.inl bond))) :
    ∃! role : Equation588MatchedEndRoleTag,
      port.1 = equation588GlobalCompressionBoundaryPort (bond, role) := by
  rcases (equation588GlobalPortEdge_eq_bond_iff
    port.1 bond).mp port.2 with ⟨role, portEq⟩
  refine ⟨role, portEq, ?_⟩
  intro other otherEq
  have boundaryEq :
      ((bond, other) : Equation588GlobalCompressionBoundaryRole sequence) =
        (bond, role) := by
    apply equation588GlobalCompressionBoundaryPort_injective
    exact otherEq.symm.trans portEq
  exact congrArg Prod.snd boundaryEq

/-- Explicit two-role representation of the complete source-port fiber of a
global compression-bond slot. -/
noncomputable def equation588GlobalCompressionBondRoleEquivPortFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) :
    Equation588MatchedEndRoleTag ≃
      Equation588GlobalEdgeSlotPortFiber (Sum.inr (Sum.inl bond)) where
  toFun role :=
    ⟨equation588GlobalCompressionBoundaryPort (bond, role),
      equation588GlobalPortEdge_boundaryPort (bond, role)⟩
  invFun port :=
    Classical.choose
      (equation588GlobalBondPortFiber_existsUnique_role bond port)
  left_inv role := by
    exact (Classical.choose_spec
      (equation588GlobalBondPortFiber_existsUnique_role bond
        ⟨equation588GlobalCompressionBoundaryPort (bond, role),
          equation588GlobalPortEdge_boundaryPort (bond, role)⟩)).2 role rfl
      |>.symm
  right_inv port := by
    apply Subtype.ext
    exact (Classical.choose_spec
      (equation588GlobalBondPortFiber_existsUnique_role bond port)).1.symm

/-- The source-port fiber of a retained all-empty edge slot is explicitly
empty. -/
def equation588GlobalAllEmptySlotPortFiberEquivEmpty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    Equation588GlobalEdgeSlotPortFiber (Sum.inr (Sum.inr line)) ≃ Empty where
  toFun port := False.elim
    (equation588GlobalPortEdge_ne_allEmpty port.1 line port.2)
  invFun empty := Empty.elim empty
  left_inv port := False.elim
    (equation588GlobalPortEdge_ne_allEmpty port.1 line port.2)
  right_inv empty := Empty.elim empty

/-- The compression-boundary port targets a bond owned by the exact pushout
line of that boundary. -/
@[simp] theorem equation588GlobalPortEdge_boundaryPort_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588GlobalEdgeSlotOwner sequence
        (equation588GlobalPortEdge
          (equation588GlobalCompressionBoundaryPort boundary)) =
      boundary.1.1 := by
  rw [equation588GlobalPortEdge_boundaryPort,
    equation588GlobalEdgeSlotOwner_bond]

/-- The local side of a compression-boundary port is exactly the side
prescribed by its role. -/
@[simp] theorem equation588GlobalPortEdge_boundaryPort_side
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (boundary : Equation588GlobalCompressionBoundaryRole sequence) :
    equation588TaggedPortSide sequence
        (equation588GlobalCompressionBoundaryPort boundary) =
      match boundary.2 with
      | .leftTop => .top
      | .rightBottom => .bottom :=
  equation588GlobalCompressionBoundaryPort_side boundary

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588GlobalCompressionBoundaryOfConsumedPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (port :
              @Equation588TaggedPort parameters ell H
                sequence) →
            @Equation588TaggedEdgeConsumed parameters ell H
                sequence
                (@equation588TaggedPortEdge parameters ell H
                  sequence port) →
              @Equation588GlobalCompressionBoundaryRole parameters ell H
                sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryOfConsumedPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalCompressionBoundaryOfConsumedPort_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (consumed :
      @Equation588TaggedEdgeConsumed parameters ell H
        sequence
        (@equation588TaggedPortEdge parameters ell H
          sequence port))
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence),
    Eq.{1} port
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence boundary) →
      Eq.{1}
        (@equation588GlobalCompressionBoundaryOfConsumedPort parameters ell H
          sequence port consumed)
        boundary :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryOfConsumedPort_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalCompressionBoundaryOfConsumedPort_port :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (consumed :
      @Equation588TaggedEdgeConsumed parameters ell H
        sequence
        (@equation588TaggedPortEdge parameters ell H
          sequence port)),
    Eq.{1}
      (@equation588GlobalCompressionBoundaryPort parameters ell H
        sequence
        (@equation588GlobalCompressionBoundaryOfConsumedPort parameters ell H
          sequence port consumed))
      port :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryOfConsumedPort_port parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588GlobalEdgeSlotPortFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalEdgeSlot parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588GlobalEdgeSlotPortFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588GlobalEdgeSlotPortFiberFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (slot :
              @Equation588GlobalEdgeSlot parameters ell H
                sequence) →
            Fintype.{0}
              (@Equation588GlobalEdgeSlotPortFiber parameters ell H
                sequence slot) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotPortFiberFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalAllEmptySlotPortFiberEquivEmpty :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (line :
              @Equation588AllEmptyPushoutLine parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588GlobalEdgeSlotPortFiber parameters ell H
                sequence
                (Sum.inr.{0, 0} (Sum.inr.{0, 0} line)))
              Empty :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalAllEmptySlotPortFiberEquivEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalBondPortFiber_existsUnique_role :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence)
    (port :
      @Equation588GlobalEdgeSlotPortFiber parameters ell H
        sequence
        (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond))),
    ExistsUnique.{1} fun (role : Equation588MatchedEndRoleTag) =>
      Eq.{1} (Subtype.val.{1} port)
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence
          (Prod.mk.{0, 0} bond role)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalBondPortFiber_existsUnique_role parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalCompressionBondRoleEquivPortFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (bond :
              @Equation588GlobalCompressionBond parameters ell H
                sequence) →
            Equiv.{1, 1} Equation588MatchedEndRoleTag
              (@Equation588GlobalEdgeSlotPortFiber parameters ell H
                sequence
                (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBondRoleEquivPortFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalPortEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedPort parameters ell H
              sequence →
            @Equation588GlobalEdgeSlot parameters ell H
              sequence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalPortEdge_boundaryPort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalPortEdge parameters ell H
        sequence
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence boundary))
      (Sum.inr.{0, 0} (Sum.inl.{0, 0} (Prod.fst.{0, 0} boundary))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_boundaryPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalPortEdge_boundaryPort_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotOwner parameters ell H
        sequence
        (@equation588GlobalPortEdge parameters ell H
          sequence
          (@equation588GlobalCompressionBoundaryPort parameters ell H
            sequence boundary)))
      (Sigma.fst.{0, 0} (Prod.fst.{0, 0} boundary)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_boundaryPort_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalPortEdge_boundaryPort_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      Equation588GlobalCompressionBoundaryRole
        sequence),
    Eq.{1}
      (equation588TaggedPortSide
        sequence
        (equation588GlobalCompressionBoundaryPort boundary))
      (match Prod.snd.{0, 0} boundary with
      | Equation588MatchedEndRoleTag.leftTop => Side.top
      | Equation588MatchedEndRoleTag.rightBottom => Side.bottom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_boundaryPort_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalPortEdge_eq_bond_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence),
    Eq.{1}
        (@equation588GlobalPortEdge parameters ell H
          sequence port)
        (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond)) ↔
      Exists.{1} fun (role : Equation588MatchedEndRoleTag) =>
        Eq.{1} port
          (@equation588GlobalCompressionBoundaryPort parameters ell H
            sequence
            (Prod.mk.{0, 0} bond role)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_eq_bond_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalPortEdge_eq_source_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    Eq.{1}
        (@equation588GlobalPortEdge parameters ell H
          sequence port)
        (Sum.inl.{0, 0} edge) ↔
      Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence port)
        (Subtype.val.{1} edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_eq_source_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalPortEdge_ne_allEmpty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Ne.{1}
      (@equation588GlobalPortEdge parameters ell H
        sequence port)
      (Sum.inr.{0, 0} (Sum.inr.{0, 0} line)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_ne_allEmpty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588GlobalPortEdge_of_survives :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (survives :
      @Equation588TaggedEdgeSurvives parameters ell H
        sequence
        (@equation588TaggedPortEdge parameters ell H
          sequence port)),
    Eq.{1}
      (@equation588GlobalPortEdge parameters ell H
        sequence port)
      (Sum.inl.{0, 0}
        (Subtype.mk.{1}
          (@equation588TaggedPortEdge parameters ell H
            sequence port)
          survives)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_of_survives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalPortEdge_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
      (@equation588GlobalEdgeSlotOwner parameters ell H
        sequence
        (@equation588GlobalPortEdge parameters ell H
          sequence port))
      (@equation588PushoutLineMk parameters ell H
        sequence
        (@equation588TaggedEdgeOwner parameters ell H
          sequence
          (@equation588TaggedPortEdge parameters ell H
            sequence port))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588SurvivingTaggedPort :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.Equation588SurvivingTaggedPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedEdgePortFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedEdge parameters ell H
              sequence →
            Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588TaggedEdgePortFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable instance equation588TaggedEdgePortFiberFintype :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588TaggedEdge parameters ell H
                sequence) →
            Fintype.{0}
              (@Equation588TaggedEdgePortFiber parameters ell H
                sequence edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedEdgePortFiberFintype parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalSourceSlotPortFiberEquiv :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588GlobalEdgeSlotPortFiber parameters ell H
                sequence
                (Sum.inl.{0, 0} edge))
              (@Equation588TaggedEdgePortFiber parameters ell H
                sequence
                (Subtype.val.{1} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalSourceSlotPortFiberEquiv parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence port)
        (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
          sequence
          (Prod.fst.{0, 0} boundary) (Prod.snd.{0, 0} boundary)) →
      Eq.{1} port
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence boundary) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    @Equation588TaggedEdgeConsumed parameters ell H
        sequence
        (@equation588TaggedPortEdge parameters ell H
          sequence port) ↔
      ExistsUnique.{1}
        fun
          (boundary :
            @Equation588GlobalCompressionBoundaryRole parameters ell H
              sequence) =>
        Eq.{1} port
          (@equation588GlobalCompressionBoundaryPort parameters ell H
            sequence boundary) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortEdge_consumed_iff_existsUnique_boundaryPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedPortEquivSurvivingOrBoundary :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          Equiv.{1, 1}
            (@Equation588TaggedPort parameters ell H
              sequence)
            (Sum.{0, 0}
              (@Equation588SurvivingTaggedPort parameters ell H
                sequence)
              (@Equation588GlobalCompressionBoundaryRole parameters ell H
                sequence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedPortEquivSurvivingOrBoundary parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPortOccurrence_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
        sequence
        (@equation588PushoutLineMk parameters ell H
          sequence
          (@equation588TaggedEdgeOwner parameters ell H
            sequence
            (@equation588TaggedPortEdge parameters ell H
              sequence port)))
        (@equation588TaggedEdgeOccurrence parameters ell H
          sequence
          (@equation588TaggedPortEdge parameters ell H
            sequence port)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortOccurrence_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedPortPartition :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedPort parameters ell H
              sequence →
            Sum.{0, 0}
              (@Equation588SurvivingTaggedPort parameters ell H
                sequence)
              (@Equation588GlobalCompressionBoundaryRole parameters ell H
                sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortPartition parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588TaggedPortPartition_boundaryPort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence),
    Eq.{1}
      (@equation588TaggedPortPartition parameters ell H
        sequence
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence boundary))
      (Sum.inr.{0, 0} boundary) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortPartition_boundaryPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPortPartition_eq_boundary_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (boundary :
      @Equation588GlobalCompressionBoundaryRole parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortPartition parameters ell H
          sequence port)
        (Sum.inr.{0, 0} boundary) ↔
      Eq.{1} port
        (@equation588GlobalCompressionBoundaryPort parameters ell H
          sequence boundary) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortPartition_eq_boundary_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedPortPartition_eq_source_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (surviving :
      @Equation588SurvivingTaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortPartition parameters ell H
          sequence port)
        (Sum.inl.{0, 0} surviving) ↔
      Eq.{1} port (Subtype.val.{1} surviving) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortPartition_eq_source_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588TaggedPortPartition_of_survives :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (port :
      @Equation588TaggedPort parameters ell H
        sequence)
    (survives :
      @Equation588TaggedEdgeSurvives parameters ell H
        sequence
        (@equation588TaggedPortEdge parameters ell H
          sequence port)),
    Eq.{1}
      (@equation588TaggedPortPartition parameters ell H
        sequence port)
      (Sum.inl.{0, 0} (Subtype.mk.{1} port survives)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedPortPartition_of_survives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
