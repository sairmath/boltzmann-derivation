module

public import Boltzmann.HardSphere.Equation588CompressionBondTraversal
public import Boltzmann.HardSphere.Equation588SourceEndConsumption

/-!
# Equation (5.88): exact candidate source traversal lift

This module lifts one literal source-piece `LineTraversal` to an exact
port-indexed traversal segment of `equation588CandidateRawIncidence`.
Source atoms and ports are transported through the established carrier
equivalences, while each source edge is represented by an explicit port and
its final global target. Thus source endpoints may either remain surviving
source slots or redirect to their exact compression-bond slots without any
carrier cast or cardinal inference.

The construction preserves the ordered source-to-raw edge relation, the
literal atom-list encoding, the terminal atom, dependent pushout-line owners,
and the source traversal's own nodup and edge-fiber certificate. For a chosen
nonempty pushout occurrence it also identifies first/last surviving endpoints
and earlier/later compression targets with explicit bond and role witnesses.

This is an exact single-source traversal segment only. It does not prove
nodup or full edge-fiber coverage for redirected raw lists, perform an
iterated splice across source occurrences, establish `LinePathWellFormed`,
construct layer data or a molecule, or prove equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- The candidate raw atom explicitly encoding one atom of a selected source
piece. -/
def equation588CandidateRawAtom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateRawIncidence sequence).Atom :=
  equation588TaggedAtomEquivIdentity sequence ⟨piece, atom⟩

/-- The candidate raw port explicitly encoding one port of a selected source
piece. -/
def equation588CandidateRawPort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).Port :=
  equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩

/-- The exact final candidate edge targeted by one source-piece port.  This
definition includes both a surviving source slot and a redirected
compression-bond slot through the established global port map. -/
def equation588CandidateRawPortTargetEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).Edge :=
  equation588GlobalEdgeSlotEquivIdentity sequence
    (equation588GlobalPortEdge (⟨piece, port⟩ :
      Equation588TaggedPort sequence))

/-- The explicit raw port has the exact encoded local atom. -/
@[simp] theorem equation588CandidateRawPort_atom
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).portAtom
        (equation588CandidateRawPort piece port) =
      equation588CandidateRawAtom piece
        ((sequence.pieces piece).1.data.incidence.portAtom port) := by
  rw [equation588CandidateRawPort, equation588CandidateRawAtom,
    equation588CandidateRawIncidence_portAtom_naming]
  rfl

/-- The explicit raw port preserves the exact local side. -/
@[simp] theorem equation588CandidateRawPort_side
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).portSide
        (equation588CandidateRawPort piece port) =
      (sequence.pieces piece).1.data.incidence.portSide port := by
  rw [equation588CandidateRawPort,
    equation588CandidateRawIncidence_portSide_naming]
  rfl

/-- The explicit raw port targets exactly its port-indexed final edge. -/
@[simp] theorem equation588CandidateRawPort_edge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).portEdge
        (equation588CandidateRawPort piece port) =
      equation588CandidateRawPortTargetEdge piece port := by
  rw [equation588CandidateRawPort, equation588CandidateRawPortTargetEdge,
    equation588CandidateRawIncidence_portEdge_naming]

/-- The raw target of a local port has exactly the pushout-line owner of its
literal tagged source edge. -/
@[simp] theorem equation588CandidateRawPortTargetEdge_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawPortTargetEdge piece port) =
      equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence
          ⟨piece,
            (sequence.pieces piece).1.data.incidence.lineOfEdge
              ((sequence.pieces piece).1.data.incidence.portEdge port)⟩) := by
  rw [equation588CandidateRawPortTargetEdge,
    equation588CandidateRawIncidence_lineOfEdge_naming,
    equation588GlobalPortEdge_owner]
  rfl

/-- Global port redirection depends only on the exact tagged source edge,
not on a choice of port in that edge's fiber. -/
theorem equation588GlobalPortEdge_eq_of_taggedPortEdge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (first second : Equation588TaggedPort sequence)
    (edgeEqual : equation588TaggedPortEdge sequence first =
      equation588TaggedPortEdge sequence second) :
    equation588GlobalPortEdge first = equation588GlobalPortEdge second := by
  by_cases consumed : Equation588TaggedEdgeConsumed
      (equation588TaggedPortEdge sequence first)
  · rcases consumed with ⟨bond, role, boundaryEqual⟩
    let boundary : Equation588GlobalCompressionBoundaryRole sequence :=
      (bond, role)
    have firstEqual : first =
        equation588GlobalCompressionBoundaryPort boundary :=
      equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
        boundary first boundaryEqual.symm
    have secondEdgeEqual : equation588TaggedPortEdge sequence second =
        equation588GlobalCompressionBoundaryEdgeByRole
          boundary.1 boundary.2 :=
      edgeEqual.symm.trans boundaryEqual.symm
    have secondEqual : second =
        equation588GlobalCompressionBoundaryPort boundary :=
      equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
        boundary second secondEdgeEqual
    rw [firstEqual, secondEqual]
  · have firstSurvives : Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge sequence first) :=
      ⟨equation588TaggedPortOccurrence_nonempty first, consumed⟩
    have secondNotConsumed : ¬ Equation588TaggedEdgeConsumed
        (equation588TaggedPortEdge sequence second) := by
      intro secondConsumed
      apply consumed
      simpa [edgeEqual] using secondConsumed
    have secondSurvives : Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge sequence second) :=
      ⟨equation588TaggedPortOccurrence_nonempty second,
        secondNotConsumed⟩
    rw [equation588GlobalPortEdge_of_survives first firstSurvives,
      equation588GlobalPortEdge_of_survives second secondSurvives]
    apply congrArg Sum.inl
    apply Subtype.ext
    exact edgeEqual

/-- Consequently, two ports of one literal source-piece edge determine the
same implemented candidate raw edge. -/
theorem equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (first second : (sequence.pieces piece).1.data.incidence.Port)
    (edgeEqual :
      (sequence.pieces piece).1.data.incidence.portEdge first =
        (sequence.pieces piece).1.data.incidence.portEdge second) :
    equation588CandidateRawPortTargetEdge piece first =
      equation588CandidateRawPortTargetEdge piece second := by
  rw [equation588CandidateRawPortTargetEdge,
    equation588CandidateRawPortTargetEdge]
  apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
  apply equation588GlobalPortEdge_eq_of_taggedPortEdge_eq
  apply Sigma.ext
  · rfl
  · exact heq_of_eq edgeEqual

/-- One selected local port gives the corresponding candidate raw incidence
at the explicitly encoded local atom and side. -/
theorem equation588CandidateRaw_edgeAtAtomOnSide_of_port
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateRawIncidence sequence).EdgeAtAtomOnSide
      (equation588CandidateRawAtom piece
        ((sequence.pieces piece).1.data.incidence.portAtom port))
      ((sequence.pieces piece).1.data.incidence.portSide port)
      (equation588CandidateRawPortTargetEdge piece port) := by
  rw [(equation588CandidateRawIncidence sequence).edgeAtAtomOnSide_iff]
  exact ⟨equation588CandidateRawPort piece port,
    equation588CandidateRawPort_atom piece port,
    equation588CandidateRawPort_side piece port,
    equation588CandidateRawPort_edge piece port⟩

/-- Two explicit source ports witnessing one local serial step lift to an
exact candidate raw serial step.  Either edge may be a surviving endpoint or
a redirected compression bond; no case split is hidden in the statement. -/
theorem equation588CandidateRaw_serialAt_of_ports
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (localAtom : (sequence.pieces piece).1.data.incidence.Atom)
    (bottomEdge topEdge : (sequence.pieces piece).1.data.incidence.Edge)
    (bottomPort topPort : (sequence.pieces piece).1.data.incidence.Port)
    (bottomAtom :
      (sequence.pieces piece).1.data.incidence.portAtom bottomPort =
        localAtom)
    (bottomSide :
      (sequence.pieces piece).1.data.incidence.portSide bottomPort = .bottom)
    (bottomEdgeEq :
      (sequence.pieces piece).1.data.incidence.portEdge bottomPort =
        bottomEdge)
    (topAtom :
      (sequence.pieces piece).1.data.incidence.portAtom topPort = localAtom)
    (topSide :
      (sequence.pieces piece).1.data.incidence.portSide topPort = .top)
    (topEdgeEq :
      (sequence.pieces piece).1.data.incidence.portEdge topPort = topEdge)
    (ownerEqual :
      (sequence.pieces piece).1.data.incidence.lineOfEdge bottomEdge =
        (sequence.pieces piece).1.data.incidence.lineOfEdge topEdge) :
    (equation588CandidateRawIncidence sequence).SerialAt
      (equation588CandidateRawAtom piece localAtom)
      (equation588CandidateRawPortTargetEdge piece bottomPort)
      (equation588CandidateRawPortTargetEdge piece topPort) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [bottomAtom, bottomSide] using
      equation588CandidateRaw_edgeAtAtomOnSide_of_port piece bottomPort
  · simpa [topAtom, topSide] using
      equation588CandidateRaw_edgeAtAtomOnSide_of_port piece topPort
  · rw [equation588CandidateRawPortTargetEdge_owner,
      equation588CandidateRawPortTargetEdge_owner]
    apply congrArg (equation588PushoutLineEquivIdentity sequence)
    apply congrArg (equation588PushoutLineMk sequence)
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (by
        rw [bottomEdgeEq, topEdgeEq]
        exact ownerEqual)

/-- Every literal source serial certificate admits explicit bottom- and
top-port witnesses whose redirected targets form one candidate raw serial
step at the encoded source atom. -/
theorem equation588CandidateRaw_exists_serialAt_of_local
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {bottom top : (sequence.pieces piece).1.data.incidence.Edge}
    (serial :
      (sequence.pieces piece).1.data.incidence.SerialAt atom bottom top) :
    ∃ bottomPort topPort :
        (sequence.pieces piece).1.data.incidence.Port,
      (sequence.pieces piece).1.data.incidence.portAtom bottomPort = atom ∧
      (sequence.pieces piece).1.data.incidence.portSide bottomPort = .bottom ∧
      (sequence.pieces piece).1.data.incidence.portEdge bottomPort = bottom ∧
      (sequence.pieces piece).1.data.incidence.portAtom topPort = atom ∧
      (sequence.pieces piece).1.data.incidence.portSide topPort = .top ∧
      (sequence.pieces piece).1.data.incidence.portEdge topPort = top ∧
      (equation588CandidateRawIncidence sequence).SerialAt
        (equation588CandidateRawAtom piece atom)
        (equation588CandidateRawPortTargetEdge piece bottomPort)
        (equation588CandidateRawPortTargetEdge piece topPort) := by
  rcases ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff
    atom .bottom bottom).mp serial.1 with
    ⟨bottomPort, bottomAtom, bottomSide, bottomEdge⟩
  rcases ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff
    atom .top top).mp serial.2.1 with
    ⟨topPort, topAtom, topSide, topEdge⟩
  refine ⟨bottomPort, topPort, bottomAtom, bottomSide, bottomEdge,
    topAtom, topSide, topEdge, ?_⟩
  exact equation588CandidateRaw_serialAt_of_ports piece atom bottom top
    bottomPort topPort bottomAtom bottomSide bottomEdge topAtom topSide topEdge
    serial.2.2

/-- A compression-boundary source edge is an end edge and therefore cannot
have local bond form. -/
theorem equation588GlobalCompressionBoundaryEdge_form_ne_bond
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence)
    (role : Equation588MatchedEndRoleTag) :
    equation588TaggedEdgeForm sequence
        (equation588GlobalCompressionBoundaryEdgeByRole bond role) ≠
      .bond := by
  let run := equation588GlobalCompressionBondRun bond
  cases role with
  | leftTop =>
      change (sequence.pieces run.lower.1.1).1.data.incidence.edgeForm
          (equation588PushoutLineOccurrenceTopEdge run.lower).2 ≠ .bond
      intro form
      have endMem :
          (equation588PushoutLineOccurrenceTopEdge run.lower).2 ∈
            (sequence.pieces run.lower.1.1).1.data.incidence.endEdges :=
        ((sequence.pieces run.lower.1.1).1.data.incidence.mem_topEndEdges _).mp
          ((sequence.pieces run.lower.1.1).1.wellFormed.lineEndWellFormed
            |>.topEndOf run.lower.1.2).2 |>.1
      have endForms :=
        ((sequence.pieces run.lower.1.1).1.data.incidence.mem_endEdges
          (equation588PushoutLineOccurrenceTopEdge run.lower).2).mp endMem
      rw [form] at endForms
      simp at endForms
  | rightBottom =>
      change (sequence.pieces run.upper.1.1).1.data.incidence.edgeForm
          (equation588PushoutLineOccurrenceBottomEdge run.upper).2 ≠ .bond
      intro form
      have endMem :
          (equation588PushoutLineOccurrenceBottomEdge run.upper).2 ∈
            (sequence.pieces run.upper.1.1).1.data.incidence.endEdges :=
        ((sequence.pieces run.upper.1.1).1.data.incidence.mem_bottomEndEdges _).mp
          ((sequence.pieces run.upper.1.1).1.wellFormed.lineEndWellFormed
            |>.bottomEndOf run.upper.1.2).2 |>.1
      have endForms :=
        ((sequence.pieces run.upper.1.1).1.data.incidence.mem_endEdges
          (equation588PushoutLineOccurrenceBottomEdge run.upper).2).mp endMem
      rw [form] at endForms
      simp at endForms

/-- A literal source bond with an explicit source port survives as a source
slot: compression consumption is restricted pointwise to source end edges. -/
theorem equation588TaggedBondEdge_survives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : (sequence.pieces piece).1.data.incidence.Edge)
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (portEdge :
      (sequence.pieces piece).1.data.incidence.portEdge port = edge)
    (bondForm :
      (sequence.pieces piece).1.data.incidence.edgeForm edge = .bond) :
    Equation588TaggedEdgeSurvives
      (⟨piece, edge⟩ : Equation588TaggedEdge sequence) := by
  have taggedEdgeEqual : equation588TaggedPortEdge sequence
      (⟨piece, port⟩ : Equation588TaggedPort sequence) =
        (⟨piece, edge⟩ : Equation588TaggedEdge sequence) := by
    apply Sigma.ext
    · rfl
    · exact heq_of_eq portEdge
  refine ⟨?_, ?_⟩
  · rw [← taggedEdgeEqual]
    exact equation588TaggedPortOccurrence_nonempty
      (⟨piece, port⟩ : Equation588TaggedPort sequence)
  · rintro ⟨compression, role, boundaryEqual⟩
    apply equation588GlobalCompressionBoundaryEdge_form_ne_bond compression role
    calc
      equation588TaggedEdgeForm sequence
          (equation588GlobalCompressionBoundaryEdgeByRole compression role) =
          equation588TaggedEdgeForm sequence
            (⟨piece, edge⟩ : Equation588TaggedEdge sequence) :=
        congrArg (equation588TaggedEdgeForm sequence) boundaryEqual
      _ = (sequence.pieces piece).1.data.incidence.edgeForm edge := rfl
      _ = .bond := bondForm

/-- Two explicit source ports witnessing a local parent bond lift to one
candidate raw `ParentVia` certificate.  Their independently computed raw
targets are identified pointwise through their common literal bond edge. -/
theorem equation588CandidateRaw_parentVia_of_ports
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (bond : (sequence.pieces piece).1.data.incidence.Edge)
    (parent child : (sequence.pieces piece).1.data.incidence.Atom)
    (bottomPort topPort : (sequence.pieces piece).1.data.incidence.Port)
    (bottomAtom :
      (sequence.pieces piece).1.data.incidence.portAtom bottomPort = parent)
    (bottomSide :
      (sequence.pieces piece).1.data.incidence.portSide bottomPort = .bottom)
    (bottomEdge :
      (sequence.pieces piece).1.data.incidence.portEdge bottomPort = bond)
    (topAtom :
      (sequence.pieces piece).1.data.incidence.portAtom topPort = child)
    (topSide :
      (sequence.pieces piece).1.data.incidence.portSide topPort = .top)
    (topEdge :
      (sequence.pieces piece).1.data.incidence.portEdge topPort = bond)
    (bondForm :
      (sequence.pieces piece).1.data.incidence.edgeForm bond = .bond) :
    (equation588CandidateRawIncidence sequence).ParentVia
      (equation588CandidateRawPortTargetEdge piece bottomPort)
      (equation588CandidateRawAtom piece parent)
      (equation588CandidateRawAtom piece child) := by
  have survives := equation588TaggedBondEdge_survives
    piece bond bottomPort bottomEdge bondForm
  have taggedPortEdgeEqual : equation588TaggedPortEdge sequence
      (⟨piece, bottomPort⟩ : Equation588TaggedPort sequence) =
        (⟨piece, bond⟩ : Equation588TaggedEdge sequence) := by
    apply Sigma.ext
    · rfl
    · exact heq_of_eq bottomEdge
  have portSurvives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence
        (⟨piece, bottomPort⟩ : Equation588TaggedPort sequence)) := by
    rw [taggedPortEdgeEqual]
    exact survives
  refine ⟨?_, ?_, ?_⟩
  · rw [equation588CandidateRawPortTargetEdge,
      equation588CandidateRawIncidence_edgeForm_naming,
      equation588GlobalPortEdge_of_survives _ portSurvives,
      equation588GlobalEdgeSlotForm_source]
    change equation588TaggedEdgeForm sequence
        (equation588TaggedPortEdge sequence
          (⟨piece, bottomPort⟩ : Equation588TaggedPort sequence)) = .bond
    calc
      equation588TaggedEdgeForm sequence
          (equation588TaggedPortEdge sequence
            (⟨piece, bottomPort⟩ : Equation588TaggedPort sequence)) =
          equation588TaggedEdgeForm sequence
            (⟨piece, bond⟩ : Equation588TaggedEdge sequence) :=
        congrArg (equation588TaggedEdgeForm sequence) taggedPortEdgeEqual
      _ = (sequence.pieces piece).1.data.incidence.edgeForm bond := rfl
      _ = .bond := bondForm
  · simpa [bottomAtom, bottomSide] using
      equation588CandidateRaw_edgeAtAtomOnSide_of_port piece bottomPort
  · have targetEqual :
        equation588CandidateRawPortTargetEdge piece topPort =
          equation588CandidateRawPortTargetEdge piece bottomPort :=
      equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq
        piece topPort bottomPort (topEdge.trans bottomEdge.symm)
    rw [← targetEqual]
    simpa [topAtom, topSide] using
      equation588CandidateRaw_edgeAtAtomOnSide_of_port piece topPort

/-- Every literal source `ParentVia` certificate admits explicit source-port
witnesses whose common redirected target is a candidate raw parent bond
between the encoded source atoms. -/
theorem equation588CandidateRaw_exists_parentVia_of_local
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    {bond : (sequence.pieces piece).1.data.incidence.Edge}
    {parent child : (sequence.pieces piece).1.data.incidence.Atom}
    (parentVia :
      (sequence.pieces piece).1.data.incidence.ParentVia bond parent child) :
    ∃ bottomPort topPort :
        (sequence.pieces piece).1.data.incidence.Port,
      (sequence.pieces piece).1.data.incidence.portAtom bottomPort = parent ∧
      (sequence.pieces piece).1.data.incidence.portSide bottomPort = .bottom ∧
      (sequence.pieces piece).1.data.incidence.portEdge bottomPort = bond ∧
      (sequence.pieces piece).1.data.incidence.portAtom topPort = child ∧
      (sequence.pieces piece).1.data.incidence.portSide topPort = .top ∧
      (sequence.pieces piece).1.data.incidence.portEdge topPort = bond ∧
      (equation588CandidateRawIncidence sequence).ParentVia
        (equation588CandidateRawPortTargetEdge piece bottomPort)
        (equation588CandidateRawAtom piece parent)
        (equation588CandidateRawAtom piece child) := by
  rcases ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff
    parent .bottom bond).mp parentVia.2.1 with
    ⟨bottomPort, bottomAtom, bottomSide, bottomEdge⟩
  rcases ((sequence.pieces piece).1.data.incidence.edgeAtAtomOnSide_iff
    child .top bond).mp parentVia.2.2 with
    ⟨topPort, topAtom, topSide, topEdge⟩
  refine ⟨bottomPort, topPort, bottomAtom, bottomSide, bottomEdge,
    topAtom, topSide, topEdge, ?_⟩
  exact equation588CandidateRaw_parentVia_of_ports piece bond parent child
    bottomPort topPort bottomAtom bottomSide bottomEdge topAtom topSide topEdge
    parentVia.1

/-! ## Exact port-indexed traversal segments -/

/-- A raw target edge represents one local source edge exactly when an
explicit port of that local edge targets the raw edge through the established
candidate carrier equivalences. -/
def Equation588CandidateRawEdgeRepresentsLocal
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (localEdge : (sequence.pieces piece).1.data.incidence.Edge)
    (rawEdge : (equation588CandidateRawIncidence sequence).Edge) : Prop :=
  ∃ port : (sequence.pieces piece).1.data.incidence.Port,
    (sequence.pieces piece).1.data.incidence.portEdge port = localEdge ∧
      rawEdge = equation588CandidateRawPortTargetEdge piece port

/-- Exact candidate raw segment obtained from one literal source-piece
traversal.  Its endpoint ports remain explicit, its ordered edge list is
pointwise related to the source list by exact port targets, and its atom list
is the literal carrier-equivalence encoding of the source atom list. -/
structure Equation588CandidateRawTraversalSegment
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    (walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top) where
  incomingPort : (sequence.pieces piece).1.data.incidence.Port
  incomingPort_atom :
    (sequence.pieces piece).1.data.incidence.portAtom incomingPort = atom
  incomingPort_side :
    (sequence.pieces piece).1.data.incidence.portSide incomingPort = .bottom
  incomingPort_edge :
    (sequence.pieces piece).1.data.incidence.portEdge incomingPort = incoming
  topPort : (sequence.pieces piece).1.data.incidence.Port
  topPort_atom :
    (sequence.pieces piece).1.data.incidence.portAtom topPort =
      RawIncidence.LineTraversal.terminalAtom walk
  topPort_side :
    (sequence.pieces piece).1.data.incidence.portSide topPort = .top
  topPort_edge :
    (sequence.pieces piece).1.data.incidence.portEdge topPort = top
  rawWalk : (equation588CandidateRawIncidence sequence).LineTraversal
    (equation588CandidateRawPortTargetEdge piece incomingPort)
    (equation588CandidateRawAtom piece atom)
    (equation588CandidateRawPortTargetEdge piece topPort)
  edges_exact : List.Forall₂
    (Equation588CandidateRawEdgeRepresentsLocal piece) walk.edges rawWalk.edges
  atoms_exact : rawWalk.atoms =
    walk.atoms.map (equation588CandidateRawAtom piece)
  terminal_atom_exact :
    RawIncidence.LineTraversal.terminalAtom rawWalk =
      equation588CandidateRawAtom piece
        (RawIncidence.LineTraversal.terminalAtom walk)

/-- Every local source traversal has an exact candidate raw traversal
segment.  At a recursive source bond, the serial top target, the parent-bond
target, and the recursive incoming target are identified only through their
equal literal source edge, never through a carrier cast or a cardinality. -/
theorem equation588CandidateRawTraversalSegment_nonempty
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    (walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top) :
    Nonempty (Equation588CandidateRawTraversalSegment piece walk) := by
  induction walk with
  | @finish incoming top atom serial =>
      rcases equation588CandidateRaw_exists_serialAt_of_local piece serial with
        ⟨bottomPort, topPort, bottomAtom, bottomSide, bottomEdge,
          topAtom, topSide, topEdge, rawSerial⟩
      let rawWalk : (equation588CandidateRawIncidence sequence).LineTraversal
          (equation588CandidateRawPortTargetEdge piece bottomPort)
          (equation588CandidateRawAtom piece atom)
          (equation588CandidateRawPortTargetEdge piece topPort) :=
        .finish rawSerial
      refine ⟨{
        incomingPort := bottomPort
        incomingPort_atom := bottomAtom
        incomingPort_side := bottomSide
        incomingPort_edge := bottomEdge
        topPort := topPort
        topPort_atom := topAtom
        topPort_side := topSide
        topPort_edge := topEdge
        rawWalk := rawWalk
        edges_exact := ?_
        atoms_exact := ?_
        terminal_atom_exact := ?_ }⟩
      · exact List.Forall₂.cons ⟨bottomPort, bottomEdge, rfl⟩
          (List.Forall₂.cons ⟨topPort, topEdge, rfl⟩
            List.Forall₂.nil)
      · rfl
      · rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      rcases ih with ⟨restSegment⟩
      rcases equation588CandidateRaw_exists_serialAt_of_local piece serial with
        ⟨bottomPort, serialTopPort, bottomAtom, bottomSide, bottomEdge,
          serialTopAtom, serialTopSide, serialTopEdge, rawSerial⟩
      rcases equation588CandidateRaw_exists_parentVia_of_local
          piece parentVia with
        ⟨parentBottomPort, parentTopPort, parentBottomAtom,
          parentBottomSide, parentBottomEdge, parentTopAtom,
          parentTopSide, parentTopEdge, rawParentVia⟩
      have serialTargetEqual :
          equation588CandidateRawPortTargetEdge piece serialTopPort =
            equation588CandidateRawPortTargetEdge
              piece restSegment.incomingPort :=
        equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq
          piece serialTopPort restSegment.incomingPort
            (serialTopEdge.trans restSegment.incomingPort_edge.symm)
      have rawSerial' :
          (equation588CandidateRawIncidence sequence).SerialAt
            (equation588CandidateRawAtom piece child)
            (equation588CandidateRawPortTargetEdge piece bottomPort)
            (equation588CandidateRawPortTargetEdge
              piece restSegment.incomingPort) := by
        rw [← serialTargetEqual]
        exact rawSerial
      have parentTargetEqual :
          equation588CandidateRawPortTargetEdge piece parentBottomPort =
            equation588CandidateRawPortTargetEdge
              piece restSegment.incomingPort :=
        equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq
          piece parentBottomPort restSegment.incomingPort
            (parentBottomEdge.trans restSegment.incomingPort_edge.symm)
      have rawParentVia' :
          (equation588CandidateRawIncidence sequence).ParentVia
            (equation588CandidateRawPortTargetEdge
              piece restSegment.incomingPort)
            (equation588CandidateRawAtom piece parent)
            (equation588CandidateRawAtom piece child) := by
        rw [← parentTargetEqual]
        exact rawParentVia
      let rawWalk : (equation588CandidateRawIncidence sequence).LineTraversal
          (equation588CandidateRawPortTargetEdge piece bottomPort)
          (equation588CandidateRawAtom piece child)
          (equation588CandidateRawPortTargetEdge piece restSegment.topPort) :=
        .step rawSerial' rawParentVia' restSegment.rawWalk
      refine ⟨{
        incomingPort := bottomPort
        incomingPort_atom := bottomAtom
        incomingPort_side := bottomSide
        incomingPort_edge := bottomEdge
        topPort := restSegment.topPort
        topPort_atom := restSegment.topPort_atom
        topPort_side := restSegment.topPort_side
        topPort_edge := restSegment.topPort_edge
        rawWalk := rawWalk
        edges_exact := ?_
        atoms_exact := ?_
        terminal_atom_exact := ?_ }⟩
      · exact List.Forall₂.cons ⟨bottomPort, bottomEdge, rfl⟩
          restSegment.edges_exact
      · change equation588CandidateRawAtom piece child ::
            restSegment.rawWalk.atoms =
          equation588CandidateRawAtom piece child ::
            rest.atoms.map (equation588CandidateRawAtom piece)
        rw [restSegment.atoms_exact]
      · exact restSegment.terminal_atom_exact

/-! ## Position-sensitive endpoint targets -/

/-- A port whose tagged source edge survives targets the literal surviving
source slot, transported only through the established final edge-carrier
equivalence. -/
theorem equation588CandidateRawPortTargetEdge_eq_source_of_survives
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (survives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence
        (⟨piece, port⟩ : Equation588TaggedPort sequence))) :
    equation588CandidateRawPortTargetEdge piece port =
      equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl ⟨equation588TaggedPortEdge sequence
          (⟨piece, port⟩ : Equation588TaggedPort sequence), survives⟩) := by
  rw [equation588CandidateRawPortTargetEdge,
    equation588GlobalPortEdge_of_survives _ survives]

/-- A port lying on one selected compression boundary targets exactly that
boundary's compression-bond slot.  The selected boundary role remains an
explicit witness in the hypothesis. -/
theorem equation588CandidateRawPortTargetEdge_eq_compression_of_boundary
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (sequence.pieces piece).1.data.incidence.Port)
    (bond : Equation588GlobalCompressionBond sequence)
    (role : Equation588MatchedEndRoleTag)
    (edgeEqual : equation588TaggedPortEdge sequence
        (⟨piece, port⟩ : Equation588TaggedPort sequence) =
      equation588GlobalCompressionBoundaryEdgeByRole bond role) :
    equation588CandidateRawPortTargetEdge piece port =
      equation588CandidateRawCompressionBondEdge bond := by
  have portEqual : (⟨piece, port⟩ : Equation588TaggedPort sequence) =
      equation588GlobalCompressionBoundaryPort (bond, role) :=
    equation588TaggedPort_eq_globalCompressionBoundaryPort_of_edge_eq
      (bond, role) ⟨piece, port⟩ edgeEqual
  rw [equation588CandidateRawPortTargetEdge,
    equation588CandidateRawCompressionBondEdge, portEqual,
    equation588GlobalPortEdge_boundaryPort]

/-- The incoming raw endpoint of a lifted segment has exactly the pushout
owner obtained from the literal source incoming edge. -/
@[simp] theorem Equation588CandidateRawTraversalSegment.incoming_target_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawPortTargetEdge piece segment.incomingPort) =
      equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence
          ⟨piece,
            (sequence.pieces piece).1.data.incidence.lineOfEdge incoming⟩) := by
  rw [equation588CandidateRawPortTargetEdge_owner,
    segment.incomingPort_edge]

/-- The top raw endpoint of a lifted segment has exactly the pushout owner
obtained from the literal source top edge. -/
@[simp] theorem Equation588CandidateRawTraversalSegment.top_target_owner
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588CandidateRawPortTargetEdge piece segment.topPort) =
      equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence
          ⟨piece,
            (sequence.pieces piece).1.data.incidence.lineOfEdge top⟩) := by
  rw [equation588CandidateRawPortTargetEdge_owner, segment.topPort_edge]

/-- The incoming endpoint port retains the exact tagged source incoming
edge, including its dependent piece owner. -/
@[simp] theorem Equation588CandidateRawTraversalSegment.incoming_taggedPortEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk) :
    equation588TaggedPortEdge sequence
        (⟨piece, segment.incomingPort⟩ : Equation588TaggedPort sequence) =
      (⟨piece, incoming⟩ : Equation588TaggedEdge sequence) := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq segment.incomingPort_edge

/-- The final endpoint port retains the exact tagged source top edge,
including its dependent piece owner. -/
@[simp] theorem Equation588CandidateRawTraversalSegment.top_taggedPortEdge
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk) :
    equation588TaggedPortEdge sequence
        (⟨piece, segment.topPort⟩ : Equation588TaggedPort sequence) =
      (⟨piece, top⟩ : Equation588TaggedEdge sequence) := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq segment.topPort_edge

/-- At a first nonempty occurrence, the lifted traversal's incoming target
is the exact surviving bottom source slot. -/
theorem Equation588CandidateRawTraversalSegment.incoming_target_eq_source_of_no_earlier
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    {startAtom :
      (sequence.pieces occurrence.1.1).1.data.incidence.Atom}
    {walk : (sequence.pieces occurrence.1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge occurrence).2
      startAtom
      (equation588PushoutLineOccurrenceTopEdge occurrence).2}
    (segment :
      Equation588CandidateRawTraversalSegment occurrence.1.1 walk)
    (noEarlier :
      ¬ ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex sequence owner
            occurrence) :
    ∃ survives : Equation588TaggedEdgeSurvives
        (equation588PushoutLineOccurrenceBottomEdge occurrence),
      equation588CandidateRawPortTargetEdge
          occurrence.1.1 segment.incomingPort =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588PushoutLineOccurrenceBottomEdge occurrence,
            survives⟩) := by
  let endpointSurvives :=
    equation588FirstNonemptyOccurrence_bottomEdge_survives
      occurrence nonempty noEarlier
  have taggedEqual : equation588TaggedPortEdge sequence
      (⟨occurrence.1.1, segment.incomingPort⟩ :
        Equation588TaggedPort sequence) =
      equation588PushoutLineOccurrenceBottomEdge occurrence :=
    segment.incoming_taggedPortEdge
  have portSurvives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence
        (⟨occurrence.1.1, segment.incomingPort⟩ :
          Equation588TaggedPort sequence)) := by
    rw [taggedEqual]
    exact endpointSurvives
  refine ⟨endpointSurvives, ?_⟩
  calc
    equation588CandidateRawPortTargetEdge
        occurrence.1.1 segment.incomingPort =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588TaggedPortEdge sequence
            (⟨occurrence.1.1, segment.incomingPort⟩ :
              Equation588TaggedPort sequence), portSurvives⟩) :=
      equation588CandidateRawPortTargetEdge_eq_source_of_survives
        occurrence.1.1 segment.incomingPort portSurvives
    _ = equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588PushoutLineOccurrenceBottomEdge occurrence,
            endpointSurvives⟩) := by
      apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
      apply congrArg Sum.inl
      apply Subtype.ext
      exact taggedEqual

/-- At a last nonempty occurrence, the lifted traversal's top target is the
exact surviving top source slot. -/
theorem Equation588CandidateRawTraversalSegment.top_target_eq_source_of_no_later
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    {startAtom :
      (sequence.pieces occurrence.1.1).1.data.incidence.Atom}
    {walk : (sequence.pieces occurrence.1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge occurrence).2
      startAtom
      (equation588PushoutLineOccurrenceTopEdge occurrence).2}
    (segment :
      Equation588CandidateRawTraversalSegment occurrence.1.1 walk)
    (noLater :
      ¬ ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex sequence owner
              occurrence < upper) :
    ∃ survives : Equation588TaggedEdgeSurvives
        (equation588PushoutLineOccurrenceTopEdge occurrence),
      equation588CandidateRawPortTargetEdge
          occurrence.1.1 segment.topPort =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588PushoutLineOccurrenceTopEdge occurrence,
            survives⟩) := by
  let endpointSurvives :=
    equation588LastNonemptyOccurrence_topEdge_survives
      occurrence nonempty noLater
  have taggedEqual : equation588TaggedPortEdge sequence
      (⟨occurrence.1.1, segment.topPort⟩ : Equation588TaggedPort sequence) =
      equation588PushoutLineOccurrenceTopEdge occurrence :=
    segment.top_taggedPortEdge
  have portSurvives : Equation588TaggedEdgeSurvives
      (equation588TaggedPortEdge sequence
        (⟨occurrence.1.1, segment.topPort⟩ :
          Equation588TaggedPort sequence)) := by
    rw [taggedEqual]
    exact endpointSurvives
  refine ⟨endpointSurvives, ?_⟩
  calc
    equation588CandidateRawPortTargetEdge occurrence.1.1 segment.topPort =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588TaggedPortEdge sequence
            (⟨occurrence.1.1, segment.topPort⟩ :
              Equation588TaggedPort sequence), portSurvives⟩) :=
      equation588CandidateRawPortTargetEdge_eq_source_of_survives
        occurrence.1.1 segment.topPort portSurvives
    _ = equation588GlobalEdgeSlotEquivIdentity sequence
          (Sum.inl ⟨equation588PushoutLineOccurrenceTopEdge occurrence,
            endpointSurvives⟩) := by
      apply congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
      apply congrArg Sum.inl
      apply Subtype.ext
      exact taggedEqual

/-- At a noninitial nonempty occurrence, the lifted traversal's incoming
target is the exact compression-bond slot selected by the earlier maximal
gap; the dependent bond and endpoint role remain explicit. -/
theorem Equation588CandidateRawTraversalSegment.incoming_target_eq_compression_of_earlier
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    {startAtom :
      (sequence.pieces occurrence.1.1).1.data.incidence.Atom}
    {walk : (sequence.pieces occurrence.1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge occurrence).2
      startAtom
      (equation588PushoutLineOccurrenceTopEdge occurrence).2}
    (segment :
      Equation588CandidateRawTraversalSegment occurrence.1.1 walk)
    (existsEarlier :
      ∃ lower : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner lower ∧
          lower < equation588PushoutLineOccurrenceEquivIndex sequence owner
            occurrence) :
    ∃ (bond : Equation588GlobalCompressionBond sequence)
        (role : Equation588MatchedEndRoleTag),
      equation588GlobalCompressionBoundaryEdgeByRole bond role =
          equation588PushoutLineOccurrenceBottomEdge occurrence ∧
        equation588CandidateRawPortTargetEdge
            occurrence.1.1 segment.incomingPort =
          equation588CandidateRawCompressionBondEdge bond := by
  rcases equation588NoninitialNonemptyOccurrence_bottomEdge_consumed
      occurrence nonempty existsEarlier with
    ⟨bond, role, boundaryEqual⟩
  have taggedEqual : equation588TaggedPortEdge sequence
      (⟨occurrence.1.1, segment.incomingPort⟩ :
        Equation588TaggedPort sequence) =
      equation588PushoutLineOccurrenceBottomEdge occurrence :=
    segment.incoming_taggedPortEdge
  refine ⟨bond, role, boundaryEqual, ?_⟩
  exact equation588CandidateRawPortTargetEdge_eq_compression_of_boundary
    occurrence.1.1 segment.incomingPort bond role
      (taggedEqual.trans boundaryEqual.symm)

/-- At a nonterminal nonempty occurrence, the lifted traversal's top target
is the exact compression-bond slot selected by the later maximal gap; the
dependent bond and endpoint role remain explicit. -/
theorem Equation588CandidateRawTraversalSegment.top_target_eq_compression_of_later
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence)
    {startAtom :
      (sequence.pieces occurrence.1.1).1.data.incidence.Atom}
    {walk : (sequence.pieces occurrence.1.1).1.data.incidence.LineTraversal
      (equation588PushoutLineOccurrenceBottomEdge occurrence).2
      startAtom
      (equation588PushoutLineOccurrenceTopEdge occurrence).2}
    (segment :
      Equation588CandidateRawTraversalSegment occurrence.1.1 walk)
    (existsLater :
      ∃ upper : Equation588PushoutLineOccurrenceIndex sequence owner,
        Equation588PushoutLineOccurrenceIndexIsNonempty
            sequence owner upper ∧
          equation588PushoutLineOccurrenceEquivIndex sequence owner
              occurrence < upper) :
    ∃ (bond : Equation588GlobalCompressionBond sequence)
        (role : Equation588MatchedEndRoleTag),
      equation588GlobalCompressionBoundaryEdgeByRole bond role =
          equation588PushoutLineOccurrenceTopEdge occurrence ∧
        equation588CandidateRawPortTargetEdge occurrence.1.1 segment.topPort =
          equation588CandidateRawCompressionBondEdge bond := by
  rcases equation588NonterminalNonemptyOccurrence_topEdge_consumed
      occurrence nonempty existsLater with
    ⟨bond, role, boundaryEqual⟩
  have taggedEqual : equation588TaggedPortEdge sequence
      (⟨occurrence.1.1, segment.topPort⟩ : Equation588TaggedPort sequence) =
      equation588PushoutLineOccurrenceTopEdge occurrence :=
    segment.top_taggedPortEdge
  refine ⟨bond, role, boundaryEqual, ?_⟩
  exact equation588CandidateRawPortTargetEdge_eq_compression_of_boundary
    occurrence.1.1 segment.topPort bond role
      (taggedEqual.trans boundaryEqual.symm)

/-! ## One chosen nonempty pushout occurrence -/

/-- A chosen nonempty pushout occurrence supplies a complete exact source
traversal certificate and its port-indexed candidate raw segment.  Source
edge and atom nodup and source edge-fiber coverage are retained verbatim;
none is inferred for the redirected raw lists. -/
theorem equation588CandidateRawTraversalSegment_exists_of_nonempty_occurrence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {owner : Equation588PushoutLine sequence}
    (occurrence : Equation588PushoutLineOccurrence sequence owner)
    (nonempty : ¬ Equation588PushoutLineOccurrenceIsEmpty occurrence) :
    ∃ (startAtom :
        (sequence.pieces occurrence.1.1).1.data.incidence.Atom)
      (walk : (sequence.pieces occurrence.1.1).1.data.incidence.LineTraversal
        (equation588PushoutLineOccurrenceBottomEdge occurrence).2
        startAtom
        (equation588PushoutLineOccurrenceTopEdge occurrence).2),
      walk.edges.Nodup ∧
        walk.atoms.Nodup ∧
        walk.edges.toFinset =
          (sequence.pieces occurrence.1.1).1.data.incidence.edgesOfLine
            occurrence.1.2 ∧
        Nonempty
          (Equation588CandidateRawTraversalSegment occurrence.1.1 walk) := by
  rcases (sequence.pieces occurrence.1.1).1.wellFormed.linePathWellFormed
      |>.exists_traversal_of_bottom_not_emptyEnd occurrence.1.2 nonempty with
    ⟨_topNonempty, startAtom, walk, edgesNodup, atomsNodup, edgesExact⟩
  exact ⟨startAtom, walk, edgesNodup, atomsNodup, edgesExact,
    equation588CandidateRawTraversalSegment_nonempty occurrence.1.1 walk⟩

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588CandidateRawAtom :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RawIncidence.Atom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece)))) →
              RawIncidence.Atom
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawEdgeRepresentsLocal :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RawIncidence.Edge
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece)))) →
              RawIncidence.Edge
                  (@equation588CandidateRawIncidence parameters ell H
                    sequence) →
                Prop :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawEdgeRepresentsLocal parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RawIncidence.Port
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece)))) →
              RawIncidence.Port
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawPort_atom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (RawIncidence.portAtom
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPort parameters ell H
          sequence piece port))
      (@equation588CandidateRawAtom parameters ell H
        sequence piece
        (RawIncidence.portAtom
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          port)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPort_atom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawPort_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (RawIncidence.portSide
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPort parameters ell H
          sequence piece port))
      (RawIncidence.portSide
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        port) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPort_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawPortTargetEdge :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            RawIncidence.Port
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece)))) →
              RawIncidence.Edge
                (@equation588CandidateRawIncidence parameters ell H
                  sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_edgeAtAtomOnSide_of_port :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    RawIncidence.EdgeAtAtomOnSide
      (@equation588CandidateRawIncidence parameters ell H
        sequence)
      (@equation588CandidateRawAtom parameters ell H
        sequence piece
        (RawIncidence.portAtom
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          port))
      (RawIncidence.portSide
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        port)
      (@equation588CandidateRawPortTargetEdge parameters ell H
        sequence piece port) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_edgeAtAtomOnSide_of_port parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_exists_parentVia_of_local :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    {bond :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {parent child :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))},
    RawIncidence.ParentVia
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        bond parent child →
      Exists.{1}
        fun
          (bottomPort :
            RawIncidence.Port
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      piece))))) =>
        Exists.{1}
          fun
            (topPort :
              RawIncidence.Port
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece))))) =>
          Eq.{1}
              (RawIncidence.portAtom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece))))
                bottomPort)
              parent ∧
            Eq.{1}
                (RawIncidence.portSide
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))
                  bottomPort)
                Side.bottom ∧
              Eq.{1}
                  (RawIncidence.portEdge
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))
                    bottomPort)
                  bond ∧
                Eq.{1}
                    (RawIncidence.portAtom
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      topPort)
                    child ∧
                  Eq.{1}
                      (RawIncidence.portSide
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                piece))))
                        topPort)
                      Side.top ∧
                    Eq.{1}
                        (RawIncidence.portEdge
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  piece))))
                          topPort)
                        bond ∧
                      RawIncidence.ParentVia
                        (@equation588CandidateRawIncidence parameters ell H
                          sequence)
                        (@equation588CandidateRawPortTargetEdge parameters ell H
                          sequence piece
                          bottomPort)
                        (@equation588CandidateRawAtom parameters ell H
                          sequence piece
                          parent)
                        (@equation588CandidateRawAtom parameters ell H
                          sequence piece
                          child) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_exists_parentVia_of_local parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_exists_serialAt_of_local :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {bottom top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))},
    RawIncidence.SerialAt
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        atom bottom top →
      Exists.{1}
        fun
          (bottomPort :
            RawIncidence.Port
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      piece))))) =>
        Exists.{1}
          fun
            (topPort :
              RawIncidence.Port
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        piece))))) =>
          Eq.{1}
              (RawIncidence.portAtom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece))))
                bottomPort)
              atom ∧
            Eq.{1}
                (RawIncidence.portSide
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))
                  bottomPort)
                Side.bottom ∧
              Eq.{1}
                  (RawIncidence.portEdge
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))
                    bottomPort)
                  bottom ∧
                Eq.{1}
                    (RawIncidence.portAtom
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      topPort)
                    atom ∧
                  Eq.{1}
                      (RawIncidence.portSide
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                piece))))
                        topPort)
                      Side.top ∧
                    Eq.{1}
                        (RawIncidence.portEdge
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  piece))))
                          topPort)
                        top ∧
                      RawIncidence.SerialAt
                        (@equation588CandidateRawIncidence parameters ell H
                          sequence)
                        (@equation588CandidateRawAtom parameters ell H
                          sequence piece
                          atom)
                        (@equation588CandidateRawPortTargetEdge parameters ell H
                          sequence piece
                          bottomPort)
                        (@equation588CandidateRawPortTargetEdge parameters ell H
                          sequence piece
                          topPort) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_exists_serialAt_of_local parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_parentVia_of_ports :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (bond :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (parent child :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (bottomPort topPort :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
        (RawIncidence.portAtom
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          bottomPort)
        parent →
      Eq.{1}
          (RawIncidence.portSide
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence piece))))
            bottomPort)
          Side.bottom →
        Eq.{1}
            (RawIncidence.portEdge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence piece))))
              bottomPort)
            bond →
          Eq.{1}
              (RawIncidence.portAtom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece))))
                topPort)
              child →
            Eq.{1}
                (RawIncidence.portSide
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))
                  topPort)
                Side.top →
              Eq.{1}
                  (RawIncidence.portEdge
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))
                    topPort)
                  bond →
                Eq.{1}
                    (RawIncidence.edgeForm
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      bond)
                    EdgeForm.bond →
                  RawIncidence.ParentVia
                    (@equation588CandidateRawIncidence parameters ell H
                      sequence)
                    (@equation588CandidateRawPortTargetEdge parameters ell H
                      sequence piece
                      bottomPort)
                    (@equation588CandidateRawAtom parameters ell H
                      sequence piece
                      parent)
                    (@equation588CandidateRawAtom parameters ell H
                      sequence piece child) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_parentVia_of_ports parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_serialAt_of_ports :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (localAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (bottomEdge topEdge :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (bottomPort topPort :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
        (RawIncidence.portAtom
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          bottomPort)
        localAtom →
      Eq.{1}
          (RawIncidence.portSide
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence piece))))
            bottomPort)
          Side.bottom →
        Eq.{1}
            (RawIncidence.portEdge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence piece))))
              bottomPort)
            bottomEdge →
          Eq.{1}
              (RawIncidence.portAtom
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece))))
                topPort)
              localAtom →
            Eq.{1}
                (RawIncidence.portSide
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))
                  topPort)
                Side.top →
              Eq.{1}
                  (RawIncidence.portEdge
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))
                    topPort)
                  topEdge →
                Eq.{1}
                    (RawIncidence.lineOfEdge
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      bottomEdge)
                    (RawIncidence.lineOfEdge
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      topEdge) →
                  RawIncidence.SerialAt
                    (@equation588CandidateRawIncidence parameters ell H
                      sequence)
                    (@equation588CandidateRawAtom parameters ell H
                      sequence piece
                      localAtom)
                    (@equation588CandidateRawPortTargetEdge parameters ell H
                      sequence piece
                      bottomPort)
                    (@equation588CandidateRawPortTargetEdge parameters ell H
                      sequence piece
                      topPort) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_serialAt_of_ports parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawPort_edge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (RawIncidence.portEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPort parameters ell H
          sequence piece port))
      (@equation588CandidateRawPortTargetEdge parameters ell H
        sequence piece port) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPort_edge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawPortTargetEdge_eq_compression_of_boundary :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence)
    (role : Equation588MatchedEndRoleTag),
    Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece port))
        (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
          sequence bond role) →
      Eq.{1}
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece port)
        (@equation588CandidateRawCompressionBondEdge parameters ell H
          sequence bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_eq_compression_of_boundary parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (first second :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
        (RawIncidence.portEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          first)
        (RawIncidence.portEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          second) →
      Eq.{1}
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece first)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_eq_of_localPortEdge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawPortTargetEdge_eq_source_of_survives :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (survives :
      @Equation588TaggedEdgeSurvives parameters ell H
        sequence
        (@equation588TaggedPortEdge parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece port))),
    Eq.{1}
      (@equation588CandidateRawPortTargetEdge parameters ell H
        sequence piece port)
      (DFunLike.coe.{1, 1, 1}
        (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
          sequence)
        (Sum.inl.{0, 0}
          (Subtype.mk.{1}
            (@equation588TaggedPortEdge parameters ell H
              sequence
              (Sigma.mk.{0, 0} piece port))
            survives))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_eq_source_of_survives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawPortTargetEdge_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece port))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        (@equation588PushoutLineMk parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece
            (RawIncidence.lineOfEdge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence piece))))
              (RawIncidence.portEdge
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence piece))))
                port))))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawTraversalSegment :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)) →
            {incoming top :
                RawIncidence.Edge
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))} →
              {atom :
                  RawIncidence.Atom
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))} →
                RawIncidence.LineTraversal
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))
                    incoming atom top →
                  Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawTraversalSegment_exists_of_nonempty_occurrence :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      Exists.{1}
        fun
          (startAtom :
            RawIncidence.Atom
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))) =>
        Exists.{1}
          fun
            (walk :
              RawIncidence.LineTraversal
                (MoleculeData.incidence
                  (LabeledMolecule.data
                    (Subtype.val.{1}
                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                        sequence
                        (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
                (Sigma.snd.{0, 0}
                  (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                    sequence owner
                    occurrence))
                startAtom
                (Sigma.snd.{0, 0}
                  (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                    sequence owner
                    occurrence))) =>
          List.Nodup.{0} (RawIncidence.LineTraversal.edges walk) ∧
            List.Nodup.{0} (RawIncidence.LineTraversal.atoms walk) ∧
              Eq.{1} (List.toFinset.{0} (RawIncidence.LineTraversal.edges walk))
                  (RawIncidence.edgesOfLine
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
                    (Sigma.snd.{0, 0} (Subtype.val.{1} occurrence))) ∧
                Nonempty.{1}
                  (@Equation588CandidateRawTraversalSegment parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                    (Sigma.snd.{0, 0}
                      (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                        sequence owner
                        occurrence))
                    (Sigma.snd.{0, 0}
                      (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                        sequence owner
                        occurrence))
                    startAtom walk) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawTraversalSegment_exists_of_nonempty_occurrence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawTraversalSegment_nonempty :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    (walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top),
    Nonempty.{1}
      (@Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawTraversalSegment_nonempty parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawTraversalSegment.incomingPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)} →
            {incoming top :
                RawIncidence.Edge
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))} →
              {atom :
                  RawIncidence.Atom
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))} →
                {walk :
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      incoming atom top} →
                  @Equation588CandidateRawTraversalSegment parameters ell H
                      sequence piece
                      incoming top atom walk →
                    RawIncidence.Port
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem Equation588CandidateRawTraversalSegment.incoming_taggedPortEdge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (@equation588TaggedPortEdge parameters ell H
        sequence
        (Sigma.mk.{0, 0} piece
          (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
            sequence piece incoming top
            atom walk segment)))
      (Sigma.mk.{0, 0} piece incoming) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incoming_taggedPortEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.incoming_target_eq_compression_of_earlier :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      ∀
        {startAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))}
        {walk :
          RawIncidence.LineTraversal
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            startAtom
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                occurrence))}
        (segment :
          @Equation588CandidateRawTraversalSegment parameters ell H
            sequence
            (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner occurrence))
            startAtom walk),
        (Exists.{1}
            fun
              (lower :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner lower ∧
              LT.lt.{0} lower
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                    sequence owner)
                  occurrence)) →
          Exists.{1}
            fun
              (bond :
                @Equation588GlobalCompressionBond parameters ell H
                  sequence) =>
            Exists.{1} fun (role : Equation588MatchedEndRoleTag) =>
              Eq.{1}
                  (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
                    sequence bond role)
                  (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                    sequence owner
                    occurrence) ∧
                Eq.{1}
                  (@equation588CandidateRawPortTargetEdge parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                    (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
                      sequence
                      (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          occurrence))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          occurrence))
                      startAtom walk segment))
                  (@equation588CandidateRawCompressionBondEdge parameters ell H
                    sequence bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incoming_target_eq_compression_of_earlier parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.incoming_target_eq_source_of_no_earlier :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      ∀
        {startAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))}
        {walk :
          RawIncidence.LineTraversal
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            startAtom
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                occurrence))}
        (segment :
          @Equation588CandidateRawTraversalSegment parameters ell H
            sequence
            (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner occurrence))
            startAtom walk),
        (¬Exists.{1}
              fun
                (lower :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) =>
              @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                  sequence owner lower ∧
                LT.lt.{0} lower
                  (DFunLike.coe.{1, 1, 1}
                    (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                      sequence owner)
                    occurrence)) →
          Exists.{0}
            fun
              (survives :
                @Equation588TaggedEdgeSurvives parameters ell H
                  sequence
                  (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                    sequence owner
                    occurrence)) =>
            Eq.{1}
              (@equation588CandidateRawPortTargetEdge parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                      sequence owner
                      occurrence))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                      sequence owner
                      occurrence))
                  startAtom walk segment))
              (DFunLike.coe.{1, 1, 1}
                (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
                  sequence)
                (Sum.inl.{0, 0}
                  (Subtype.mk.{1}
                    (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                      sequence owner
                      occurrence)
                    survives))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incoming_target_eq_source_of_no_earlier parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem Equation588CandidateRawTraversalSegment.incoming_target_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece
          (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
            sequence piece incoming top
            atom walk segment)))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        (@equation588PushoutLineMk parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece
            (RawIncidence.lineOfEdge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence piece))))
              incoming)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incoming_target_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.incomingPort_atom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.portAtom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
          sequence piece incoming top atom
          walk self))
      atom :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incomingPort_atom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.incomingPort_edge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.portEdge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
          sequence piece incoming top atom
          walk self))
      incoming :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incomingPort_edge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.incomingPort_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.portSide
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
          sequence piece incoming top atom
          walk self))
      Side.bottom :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.incomingPort_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[match_pattern] noncomputable abbrev Equation588CandidateRawTraversalSegment.mk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)} →
            {incoming top :
                RawIncidence.Edge
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))} →
              {atom :
                  RawIncidence.Atom
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))} →
                {walk :
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      incoming atom top} →
                  (incomingPort :
                      RawIncidence.Port
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                piece))))) →
                    Eq.{1}
                        (RawIncidence.portAtom
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  piece))))
                          incomingPort)
                        atom →
                      Eq.{1}
                          (RawIncidence.portSide
                            (MoleculeData.incidence
                              (LabeledMolecule.data
                                (Subtype.val.{1}
                                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                    sequence
                                    piece))))
                            incomingPort)
                          Side.bottom →
                        Eq.{1}
                            (RawIncidence.portEdge
                              (MoleculeData.incidence
                                (LabeledMolecule.data
                                  (Subtype.val.{1}
                                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                      sequence
                                      piece))))
                              incomingPort)
                            incoming →
                          (topPort :
                              RawIncidence.Port
                                (MoleculeData.incidence
                                  (LabeledMolecule.data
                                    (Subtype.val.{1}
                                      (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                        sequence
                                        piece))))) →
                            Eq.{1}
                                (RawIncidence.portAtom
                                  (MoleculeData.incidence
                                    (LabeledMolecule.data
                                      (Subtype.val.{1}
                                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                          sequence
                                          piece))))
                                  topPort)
                                (RawIncidence.LineTraversal.terminalAtom walk) →
                              Eq.{1}
                                  (RawIncidence.portSide
                                    (MoleculeData.incidence
                                      (LabeledMolecule.data
                                        (Subtype.val.{1}
                                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                            sequence
                                            piece))))
                                    topPort)
                                  Side.top →
                                Eq.{1}
                                    (RawIncidence.portEdge
                                      (MoleculeData.incidence
                                        (LabeledMolecule.data
                                          (Subtype.val.{1}
                                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                              sequence
                                              piece))))
                                      topPort)
                                    top →
                                  (rawWalk :
                                      RawIncidence.LineTraversal
                                        (@equation588CandidateRawIncidence parameters ell H
                                          sequence)
                                        (@equation588CandidateRawPortTargetEdge parameters ell H
                                          sequence
                                          piece incomingPort)
                                        (@equation588CandidateRawAtom parameters ell H
                                          sequence
                                          piece atom)
                                        (@equation588CandidateRawPortTargetEdge parameters ell H
                                          sequence
                                          piece topPort)) →
                                    List.Forall₂.{0, 0}
                                        (@Equation588CandidateRawEdgeRepresentsLocal parameters ell H
                                          sequence
                                          piece)
                                        (RawIncidence.LineTraversal.edges walk)
                                        (RawIncidence.LineTraversal.edges rawWalk) →
                                      Eq.{1} (RawIncidence.LineTraversal.atoms rawWalk)
                                          (List.map.{0, 0}
                                            (@equation588CandidateRawAtom parameters ell H
                                              sequence
                                              piece)
                                            (RawIncidence.LineTraversal.atoms walk)) →
                                        Eq.{1} (RawIncidence.LineTraversal.terminalAtom rawWalk)
                                            (@equation588CandidateRawAtom parameters ell H
                                              sequence
                                              piece (RawIncidence.LineTraversal.terminalAtom walk)) →
                                          @Equation588CandidateRawTraversalSegment parameters ell H
                                            sequence
                                            piece incoming top atom walk :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.mk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawTraversalSegment.topPort :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)} →
            {incoming top :
                RawIncidence.Edge
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))} →
              {atom :
                  RawIncidence.Atom
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))} →
                {walk :
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      incoming atom top} →
                  @Equation588CandidateRawTraversalSegment parameters ell H
                      sequence piece
                      incoming top atom walk →
                    RawIncidence.Port
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.topPort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawTraversalSegment.rawWalk :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)} →
            {incoming top :
                RawIncidence.Edge
                  (MoleculeData.incidence
                    (LabeledMolecule.data
                      (Subtype.val.{1}
                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                          sequence
                          piece))))} →
              {atom :
                  RawIncidence.Atom
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            piece))))} →
                {walk :
                    RawIncidence.LineTraversal
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              piece))))
                      incoming atom top} →
                  (self :
                      @Equation588CandidateRawTraversalSegment parameters ell H
                        sequence piece
                        incoming top atom walk) →
                    RawIncidence.LineTraversal
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)
                      (@equation588CandidateRawPortTargetEdge parameters ell H
                        sequence piece
                        (@Equation588CandidateRawTraversalSegment.incomingPort parameters ell H
                          sequence piece
                          incoming top atom walk self))
                      (@equation588CandidateRawAtom parameters ell H
                        sequence piece
                        atom)
                      (@equation588CandidateRawPortTargetEdge parameters ell H
                        sequence piece
                        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
                          sequence piece
                          incoming top atom walk self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.atoms_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.LineTraversal.atoms
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence piece incoming top atom
          walk self))
      (List.map.{0, 0}
        (@equation588CandidateRawAtom parameters ell H
          sequence piece)
        (RawIncidence.LineTraversal.atoms walk)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.atoms_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.edges_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    List.Forall₂.{0, 0}
      (@Equation588CandidateRawEdgeRepresentsLocal parameters ell H
        sequence piece)
      (RawIncidence.LineTraversal.edges walk)
      (RawIncidence.LineTraversal.edges
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence piece incoming top atom
          walk self)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.edges_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.terminal_atom_exact :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.LineTraversal.terminalAtom
        (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
          sequence piece incoming top atom
          walk self))
      (@equation588CandidateRawAtom parameters ell H
        sequence piece
        (RawIncidence.LineTraversal.terminalAtom walk)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.terminal_atom_exact parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem Equation588CandidateRawTraversalSegment.top_taggedPortEdge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (@equation588TaggedPortEdge parameters ell H
        sequence
        (Sigma.mk.{0, 0} piece
          (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
            sequence piece incoming top
            atom walk segment)))
      (Sigma.mk.{0, 0} piece top) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.top_taggedPortEdge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.top_target_eq_compression_of_later :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      ∀
        {startAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))}
        {walk :
          RawIncidence.LineTraversal
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            startAtom
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                occurrence))}
        (segment :
          @Equation588CandidateRawTraversalSegment parameters ell H
            sequence
            (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner occurrence))
            startAtom walk),
        (Exists.{1}
            fun
              (upper :
                @Equation588PushoutLineOccurrenceIndex parameters ell H
                  sequence owner) =>
            @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                sequence owner upper ∧
              LT.lt.{0}
                (DFunLike.coe.{1, 1, 1}
                  (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                    sequence owner)
                  occurrence)
                upper) →
          Exists.{1}
            fun
              (bond :
                @Equation588GlobalCompressionBond parameters ell H
                  sequence) =>
            Exists.{1} fun (role : Equation588MatchedEndRoleTag) =>
              Eq.{1}
                  (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
                    sequence bond role)
                  (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                    sequence owner
                    occurrence) ∧
                Eq.{1}
                  (@equation588CandidateRawPortTargetEdge parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                    (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
                      sequence
                      (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                          sequence owner
                          occurrence))
                      (Sigma.snd.{0, 0}
                        (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                          sequence owner
                          occurrence))
                      startAtom walk segment))
                  (@equation588CandidateRawCompressionBondEdge parameters ell H
                    sequence bond) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.top_target_eq_compression_of_later parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.top_target_eq_source_of_no_later :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {owner :
      @Equation588PushoutLine parameters ell H
        sequence}
    (occurrence :
      @Equation588PushoutLineOccurrence parameters ell H
        sequence owner),
    ¬@Equation588PushoutLineOccurrenceIsEmpty parameters ell H
          sequence owner occurrence →
      ∀
        {startAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))}
        {walk :
          RawIncidence.LineTraversal
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))))))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            startAtom
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner
                occurrence))}
        (segment :
          @Equation588CandidateRawTraversalSegment parameters ell H
            sequence
            (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                sequence owner occurrence))
            (Sigma.snd.{0, 0}
              (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                sequence owner occurrence))
            startAtom walk),
        (¬Exists.{1}
              fun
                (upper :
                  @Equation588PushoutLineOccurrenceIndex parameters ell H
                    sequence owner) =>
              @Equation588PushoutLineOccurrenceIndexIsNonempty parameters ell H
                  sequence owner upper ∧
                LT.lt.{0}
                  (DFunLike.coe.{1, 1, 1}
                    (@equation588PushoutLineOccurrenceEquivIndex parameters ell H
                      sequence owner)
                    occurrence)
                  upper) →
          Exists.{0}
            fun
              (survives :
                @Equation588TaggedEdgeSurvives parameters ell H
                  sequence
                  (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                    sequence owner
                    occurrence)) =>
            Eq.{1}
              (@equation588CandidateRawPortTargetEdge parameters ell H
                sequence
                (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} occurrence))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceBottomEdge parameters ell H
                      sequence owner
                      occurrence))
                  (Sigma.snd.{0, 0}
                    (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                      sequence owner
                      occurrence))
                  startAtom walk segment))
              (DFunLike.coe.{1, 1, 1}
                (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
                  sequence)
                (Sum.inl.{0, 0}
                  (Subtype.mk.{1}
                    (@equation588PushoutLineOccurrenceTopEdge parameters ell H
                      sequence owner
                      occurrence)
                    survives))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.top_target_eq_source_of_no_later parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem Equation588CandidateRawTraversalSegment.top_target_owner :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (@equation588CandidateRawPortTargetEdge parameters ell H
          sequence piece
          (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
            sequence piece incoming top
            atom walk segment)))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        (@equation588PushoutLineMk parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece
            (RawIncidence.lineOfEdge
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence piece))))
              top)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.top_target_owner parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.topPort_atom :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.portAtom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
          sequence piece incoming top atom
          walk self))
      (RawIncidence.LineTraversal.terminalAtom walk) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.topPort_atom parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.topPort_edge :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.portEdge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
          sequence piece incoming top atom
          walk self))
      top :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.topPort_edge parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.topPort_side :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (self :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    Eq.{1}
      (RawIncidence.portSide
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        (@Equation588CandidateRawTraversalSegment.topPort parameters ell H
          sequence piece incoming top atom
          walk self))
      Side.top :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.topPort_side parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalCompressionBoundaryEdge_form_ne_bond :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence)
    (role : Equation588MatchedEndRoleTag),
    Ne.{1}
      (@equation588TaggedEdgeForm parameters ell H
        sequence
        (@equation588GlobalCompressionBoundaryEdgeByRole parameters ell H
          sequence bond role))
      EdgeForm.bond :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalCompressionBoundaryEdge_form_ne_bond parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588GlobalPortEdge_eq_of_taggedPortEdge_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (first second :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
        (@equation588TaggedPortEdge parameters ell H
          sequence first)
        (@equation588TaggedPortEdge parameters ell H
          sequence second) →
      Eq.{1}
        (@equation588GlobalPortEdge parameters ell H
          sequence first)
        (@equation588GlobalPortEdge parameters ell H
          sequence second) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalPortEdge_eq_of_taggedPortEdge_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588TaggedBondEdge_survives :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (edge :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece)))))
    (port :
      RawIncidence.Port
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))),
    Eq.{1}
        (RawIncidence.portEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece))))
          port)
        edge →
      Eq.{1}
          (RawIncidence.edgeForm
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence piece))))
            edge)
          EdgeForm.bond →
        @Equation588TaggedEdgeSurvives parameters ell H
          sequence
          (Sigma.mk.{0, 0} piece edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedBondEdge_survives parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
