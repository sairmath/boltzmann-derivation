module

public import Boltzmann.HardSphere.Equation588GlobalPortRedirection

/-!
# Equation (5.88): candidate raw incidence and exact arity boundary

This module packages the exact global edge-slot carrier and total tagged-port
redirection into a candidate `RawIncidence`.  Every implementation carrier is
connected to its mathematical carrier by an explicit equivalence.  In
particular, edge and atom arities below are transported through pointwise
port-fiber equivalences; no termwise fact is inferred from an aggregate count.

The construction deliberately stops before line-path well-formedness.  It
does not yet define layer data or a molecule and therefore does not assert
equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-! ## Literal local fibers -/

/-- Exact local port fiber of one literal edge in its selected source piece. -/
abbrev Equation588LocalEdgePortFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) :=
  {port : (sequence.pieces edge.1).1.data.incidence.Port //
    (sequence.pieces edge.1).1.data.incidence.portEdge port = edge.2}

/-- A piece-local edge-port fiber is explicitly equivalent to the dependent
tagged source-edge fiber. -/
def equation588LocalEdgePortFiberEquivTagged
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) :
    Equation588LocalEdgePortFiber edge ≃
      Equation588TaggedEdgePortFiber edge := by
  rcases edge with ⟨piece, edge⟩
  apply Equiv.ofBijective
    (fun port => ⟨⟨piece, port.1⟩, Sigma.ext (by rfl) (heq_of_eq port.2)⟩)
  constructor
  · intro first second equal
    apply Subtype.ext
    have taggedEqual := congrArg Subtype.val equal
    exact eq_of_heq (Sigma.mk.inj_iff.mp taggedEqual).2
  · rintro ⟨⟨otherPiece, port⟩, taggedEdgeEqual⟩
    have pieceEqual : otherPiece = piece :=
      congrArg Sigma.fst taggedEdgeEqual
    subst otherPiece
    have localEdgeEqual :
        (sequence.pieces piece).1.data.incidence.portEdge port = edge :=
      eq_of_heq (Sigma.mk.inj_iff.mp taggedEdgeEqual).2
    refine ⟨⟨port, localEdgeEqual⟩, ?_⟩
    apply Subtype.ext
    rfl

/-! ## Candidate raw incidence -/

/-- Literal source atom kind on the dependent tagged carrier. -/
def equation588TaggedAtomKind
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (atom : Equation588TaggedAtom sequence) : AtomKind :=
  (sequence.pieces atom.1).1.data.incidence.atomKind atom.2

/-- Candidate raw incidence obtained from the exact global edge slots and the
total pointwise tagged-port redirection.  Links are retained as a carrier only;
their endpoints belong to the later initial-link-data reconstruction. -/
def equation588CandidateRawIncidence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    RawIncidence where
  atomCount := Fintype.card (Equation588TaggedAtom sequence)
  edgeCount := Fintype.card (Equation588GlobalEdgeSlot sequence)
  portCount := Fintype.card (Equation588TaggedPort sequence)
  lineCount := Fintype.card (Equation588PushoutLine sequence)
  linkCount := Fintype.card (Equation588TaggedLink sequence)
  atomKind atom := equation588TaggedAtomKind sequence
    ((equation588TaggedAtomEquivIdentity sequence).symm atom)
  edgeForm edge := equation588GlobalEdgeSlotForm sequence
    ((equation588GlobalEdgeSlotEquivIdentity sequence).symm edge)
  portEdge port := equation588GlobalEdgeSlotEquivIdentity sequence
    (equation588GlobalPortEdge
      ((equation588TaggedPortEquivIdentity sequence).symm port))
  portAtom port := equation588TaggedAtomEquivIdentity sequence
    (equation588TaggedPortAtom sequence
      ((equation588TaggedPortEquivIdentity sequence).symm port))
  portSide port := equation588TaggedPortSide sequence
    ((equation588TaggedPortEquivIdentity sequence).symm port)
  lineOfEdge edge := equation588PushoutLineEquivIdentity sequence
    (equation588GlobalEdgeSlotOwner sequence
      ((equation588GlobalEdgeSlotEquivIdentity sequence).symm edge))

@[simp] theorem equation588CandidateRawIncidence_atomKind_naming
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (atom : Equation588TaggedAtom sequence) :
    (equation588CandidateRawIncidence sequence).atomKind
        (equation588TaggedAtomEquivIdentity sequence atom) =
      equation588TaggedAtomKind sequence atom := by
  simp [equation588CandidateRawIncidence]

@[simp] theorem equation588CandidateRawIncidence_edgeForm_naming
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588GlobalEdgeSlot sequence) :
    (equation588CandidateRawIncidence sequence).edgeForm
        (equation588GlobalEdgeSlotEquivIdentity sequence edge) =
      equation588GlobalEdgeSlotForm sequence edge := by
  simp [equation588CandidateRawIncidence]

@[simp] theorem equation588CandidateRawIncidence_portEdge_naming
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (port : Equation588TaggedPort sequence) :
    (equation588CandidateRawIncidence sequence).portEdge
        (equation588TaggedPortEquivIdentity sequence port) =
      equation588GlobalEdgeSlotEquivIdentity sequence
        (equation588GlobalPortEdge port) := by
  simp [equation588CandidateRawIncidence]

@[simp] theorem equation588CandidateRawIncidence_portAtom_naming
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (port : Equation588TaggedPort sequence) :
    (equation588CandidateRawIncidence sequence).portAtom
        (equation588TaggedPortEquivIdentity sequence port) =
      equation588TaggedAtomEquivIdentity sequence
        (equation588TaggedPortAtom sequence port) := by
  simp [equation588CandidateRawIncidence]

@[simp] theorem equation588CandidateRawIncidence_portSide_naming
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (port : Equation588TaggedPort sequence) :
    (equation588CandidateRawIncidence sequence).portSide
        (equation588TaggedPortEquivIdentity sequence port) =
      equation588TaggedPortSide sequence port := by
  simp [equation588CandidateRawIncidence]

@[simp] theorem equation588CandidateRawIncidence_lineOfEdge_naming
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : Equation588GlobalEdgeSlot sequence) :
    (equation588CandidateRawIncidence sequence).lineOfEdge
        (equation588GlobalEdgeSlotEquivIdentity sequence edge) =
      equation588PushoutLineEquivIdentity sequence
        (equation588GlobalEdgeSlotOwner sequence edge) := by
  simp [equation588CandidateRawIncidence]

/-! ## Explicit implementation port-fiber bridge -/

/-- The literal `Identity`-implemented raw port fiber over one mathematical
global edge slot.  Membership is retained, rather than replaced by a card. -/
abbrev Equation588CandidateRawEdgePortFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) :=
  {port : (equation588CandidateRawIncidence sequence).Port //
    port ∈ (equation588CandidateRawIncidence sequence).portsOfEdge
      (equation588GlobalEdgeSlotEquivIdentity sequence slot)}

/-- Explicit equivalence from a mathematical final-slot port fiber to its
`Identity`-implemented raw-incidence fiber. -/
def equation588GlobalEdgeSlotPortFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) :
    Equation588GlobalEdgeSlotPortFiber slot ≃
      Equation588CandidateRawEdgePortFiber slot where
  toFun port := ⟨equation588TaggedPortEquivIdentity sequence port.1, by
    rw [(equation588CandidateRawIncidence sequence).mem_portsOfEdge]
    rw [equation588CandidateRawIncidence_portEdge_naming]
    exact congrArg (equation588GlobalEdgeSlotEquivIdentity sequence) port.2⟩
  invFun port :=
    ⟨(equation588TaggedPortEquivIdentity sequence).symm port.1, by
      have rawEdgeEqual :=
        ((equation588CandidateRawIncidence sequence).mem_portsOfEdge
          (equation588GlobalEdgeSlotEquivIdentity sequence slot) port.1).mp
            port.2
      simpa [equation588CandidateRawIncidence] using
        (equation588GlobalEdgeSlotEquivIdentity sequence).injective rawEdgeEqual⟩
  left_inv port := Subtype.ext
    ((equation588TaggedPortEquivIdentity sequence).left_inv port.1)
  right_inv port := Subtype.ext
    ((equation588TaggedPortEquivIdentity sequence).right_inv port.1)

/-- Raw edge-port cardinality is computed through the exact pointwise global
fiber equivalence. -/
theorem equation588CandidateRaw_portsOfEdge_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) :
    ((equation588CandidateRawIncidence sequence).portsOfEdge
      (equation588GlobalEdgeSlotEquivIdentity sequence slot)).card =
      Fintype.card (Equation588GlobalEdgeSlotPortFiber slot) := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr
    (equation588GlobalEdgeSlotPortFiberEquivCandidateRaw slot)).symm

/-! ## Source and side-resolved edge fibers -/

/-- The literal local port fiber of a surviving source edge is explicitly
equivalent to its implemented candidate raw fiber. -/
def equation588SurvivingLocalEdgePortFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    Equation588LocalEdgePortFiber edge.1 ≃
      Equation588CandidateRawEdgePortFiber (Sum.inl edge) :=
  (equation588LocalEdgePortFiberEquivTagged edge.1).trans
    ((equation588GlobalSourceSlotPortFiberEquiv edge).symm.trans
      (equation588GlobalEdgeSlotPortFiberEquivCandidateRaw (Sum.inl edge)))

/-- Side-resolved subtype of one piece-local edge-port fiber. -/
abbrev Equation588LocalEdgePortSideFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) (side : Side) :=
  {port : Equation588LocalEdgePortFiber edge //
    (sequence.pieces edge.1).1.data.incidence.portSide port.1 = side}

/-- Side-resolved subtype of one implemented candidate raw edge-port fiber. -/
abbrev Equation588CandidateRawEdgePortSideFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) (side : Side) :=
  {port : Equation588CandidateRawEdgePortFiber slot //
    (equation588CandidateRawIncidence sequence).portSide port.1 = side}

/-- A surviving source edge has exactly the same side-resolved local and raw
port fibers. -/
def equation588SurvivingLocalEdgePortSideFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) (side : Side) :
    Equation588LocalEdgePortSideFiber edge.1 side ≃
      Equation588CandidateRawEdgePortSideFiber (Sum.inl edge) side :=
  Equiv.subtypeEquiv
    (equation588SurvivingLocalEdgePortFiberEquivCandidateRaw edge)
    (fun port => by
      change
        (sequence.pieces edge.1.1).1.data.incidence.portSide port.1 = side ↔
          (equation588CandidateRawIncidence sequence).portSide
            (equation588TaggedPortEquivIdentity sequence
              ⟨edge.1.1, port.1⟩) = side
      rw [equation588CandidateRawIncidence_portSide_naming]
      rfl)

/-- Explicit flattening of a source piece's usual side-filtered finite set to
the nested local edge-and-side fiber used for transport. -/
def equation588LocalPortsOfEdgeOnSideEquivFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) (side : Side) :
    {port // port ∈
      (sequence.pieces edge.1).1.data.incidence.portsOfEdgeOnSide
        edge.2 side} ≃
      Equation588LocalEdgePortSideFiber edge side where
  toFun port := by
    have facts :=
      ((sequence.pieces edge.1).1.data.incidence.mem_portsOfEdgeOnSide
        edge.2 side port.1).mp port.2
    exact ⟨⟨port.1, facts.1⟩, facts.2⟩
  invFun port := ⟨port.1.1,
    ((sequence.pieces edge.1).1.data.incidence.mem_portsOfEdgeOnSide
      edge.2 side port.1.1).mpr ⟨port.1.2, port.2⟩⟩
  left_inv port := Subtype.ext rfl
  right_inv port := Subtype.ext (Subtype.ext rfl)

/-- Explicit flattening of the candidate raw side-filtered finite set to its
nested edge-and-side implementation fiber. -/
def equation588CandidateRawPortsOfEdgeOnSideEquivFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) (side : Side) :
    {port // port ∈ (equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
      (equation588GlobalEdgeSlotEquivIdentity sequence slot) side} ≃
      Equation588CandidateRawEdgePortSideFiber slot side where
  toFun port := by
    have facts :=
      ((equation588CandidateRawIncidence sequence).mem_portsOfEdgeOnSide
        (equation588GlobalEdgeSlotEquivIdentity sequence slot)
          side port.1).mp port.2
    exact ⟨⟨port.1,
      ((equation588CandidateRawIncidence sequence).mem_portsOfEdge
        (equation588GlobalEdgeSlotEquivIdentity sequence slot)
          port.1).mpr facts.1⟩, facts.2⟩
  invFun port := ⟨port.1.1,
    ((equation588CandidateRawIncidence sequence).mem_portsOfEdgeOnSide
      (equation588GlobalEdgeSlotEquivIdentity sequence slot)
        side port.1.1).mpr ⟨
          ((equation588CandidateRawIncidence sequence).mem_portsOfEdge
            (equation588GlobalEdgeSlotEquivIdentity sequence slot)
              port.1.1).mp port.1.2,
          port.2⟩⟩
  left_inv port := Subtype.ext rfl
  right_inv port := Subtype.ext (Subtype.ext rfl)

/-- Complete pointwise equivalence between a source edge's local side fiber
and the candidate raw side fiber. -/
def equation588SourcePortsOfEdgeOnSideEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) (side : Side) :
    {port // port ∈
      (sequence.pieces edge.1.1).1.data.incidence.portsOfEdgeOnSide
        edge.1.2 side} ≃
      {port // port ∈
        (equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
          (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge))
          side} :=
  (equation588LocalPortsOfEdgeOnSideEquivFiber edge.1 side).trans
    ((equation588SurvivingLocalEdgePortSideFiberEquivCandidateRaw
      edge side).trans
      (equation588CandidateRawPortsOfEdgeOnSideEquivFiber
        (Sum.inl edge) side).symm)

/-- Side-resolved raw edge-port cardinality for a surviving source slot is
transported pointwise from the corresponding source piece. -/
theorem equation588CandidateRaw_source_portsOfEdgeOnSide_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) (side : Side) :
    ((equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
      (equation588GlobalEdgeSlotEquivIdentity sequence (Sum.inl edge))
      side).card =
      ((sequence.pieces edge.1.1).1.data.incidence.portsOfEdgeOnSide
        edge.1.2 side).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr
      (equation588SourcePortsOfEdgeOnSideEquivCandidateRaw edge side)).symm

/-! ## Compression-bond side fibers -/

/-- A mathematical final-slot fiber restricted to one tagged source side. -/
abbrev Equation588GlobalEdgeSlotPortSideFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) (side : Side) :=
  {port : Equation588GlobalEdgeSlotPortFiber slot //
    equation588TaggedPortSide sequence port.1 = side}

/-- The global-to-raw port-fiber bridge restricts to every exact side. -/
def equation588GlobalEdgeSlotPortSideFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (slot : Equation588GlobalEdgeSlot sequence) (side : Side) :
    Equation588GlobalEdgeSlotPortSideFiber slot side ≃
      Equation588CandidateRawEdgePortSideFiber slot side :=
  Equiv.subtypeEquiv
    (equation588GlobalEdgeSlotPortFiberEquivCandidateRaw slot)
    (fun port => by
      change equation588TaggedPortSide sequence port.1 = side ↔
        (equation588CandidateRawIncidence sequence).portSide
          (equation588TaggedPortEquivIdentity sequence port.1) = side
      rw [equation588CandidateRawIncidence_portSide_naming])

/-- The role carrier of one compression bond restricted to the side prescribed
by the endpoint role. -/
abbrev Equation588CompressionBondRoleSideFiber (side : Side) :=
  {role : Equation588MatchedEndRoleTag //
    (match role with
      | .leftTop => Side.top
      | .rightBottom => Side.bottom) = side}

/-- Exact role-to-port equivalence for one side of a compression bond. -/
def equation588CompressionBondRoleSideFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) (side : Side) :
    Equation588CompressionBondRoleSideFiber side ≃
      Equation588CandidateRawEdgePortSideFiber
        (Sum.inr (Sum.inl bond)) side :=
  (Equiv.subtypeEquiv
    (equation588GlobalCompressionBondRoleEquivPortFiber bond)
    (fun role => by
      change
        (match role with
          | .leftTop => Side.top
          | .rightBottom => Side.bottom) = side ↔
        equation588TaggedPortSide sequence
          (equation588GlobalCompressionBoundaryPort (bond, role)) = side
      rw [equation588GlobalPortEdge_boundaryPort_side]
      rfl)).trans
    (equation588GlobalEdgeSlotPortSideFiberEquivCandidateRaw
      (Sum.inr (Sum.inl bond)) side)

/-- Each compression bond has exactly one implemented raw port on either
side, proved through the exact role-side fiber rather than total arity. -/
theorem equation588CandidateRaw_compression_portsOfEdgeOnSide_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (bond : Equation588GlobalCompressionBond sequence) (side : Side) :
    ((equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
      (equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inr (Sum.inl bond))) side).card = 1 := by
  rw [← Fintype.card_coe]
  rw [Fintype.card_congr
    (equation588CandidateRawPortsOfEdgeOnSideEquivFiber
      (Sum.inr (Sum.inl bond)) side)]
  rw [← Fintype.card_congr
    (equation588CompressionBondRoleSideFiberEquivCandidateRaw bond side)]
  cases side <;> decide

/-! ## Oriented bond well-formedness -/

/-- Every candidate bond has exactly one port on each requested side.  Source
bonds are transported from their exact piece-local side fibers; compression
bonds are transported from their two endpoint roles. -/
theorem equation588CandidateRaw_bond_portsOfEdgeOnSide_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H)
    (edge : (equation588CandidateRawIncidence sequence).Edge)
    (bond : (equation588CandidateRawIncidence sequence).edgeForm edge =
      .bond)
    (side : Side) :
    ((equation588CandidateRawIncidence sequence).portsOfEdgeOnSide
      edge side).card = 1 := by
  let slot := (equation588GlobalEdgeSlotEquivIdentity sequence).symm edge
  have edgeName :
      equation588GlobalEdgeSlotEquivIdentity sequence slot = edge :=
    (equation588GlobalEdgeSlotEquivIdentity sequence).apply_symm_apply edge
  rw [← edgeName] at bond ⊢
  rcases slot with source | compressionOrEmpty
  · rw [equation588CandidateRaw_source_portsOfEdgeOnSide_card]
    have sourceBond :
        (sequence.pieces source.1.1).1.data.incidence.edgeForm
          source.1.2 = .bond := by
      simpa [equation588TaggedEdgeForm] using bond
    cases side with
    | bottom =>
        exact (sequence.pieces source.1.1).1.wellFormed.bondOrientation
          |>.bottomPort_card source.1.2 sourceBond
    | top =>
        exact (sequence.pieces source.1.1).1.wellFormed.bondOrientation
          |>.topPort_card source.1.2 sourceBond
  · rcases compressionOrEmpty with compression | empty
    · exact
        equation588CandidateRaw_compression_portsOfEdgeOnSide_card
          compression side
    · simp [equation588CandidateRawIncidence] at bond

/-- The candidate raw incidence satisfies the complete oriented-bond
certificate, independently of any later line-path construction. -/
theorem equation588CandidateRawIncidence_bondOrientationWellFormed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).BondOrientationWellFormed where
  bottomPort_card edge bond :=
    equation588CandidateRaw_bond_portsOfEdgeOnSide_card
      sequence edge bond .bottom
  topPort_card edge bond :=
    equation588CandidateRaw_bond_portsOfEdgeOnSide_card
      sequence edge bond .top

/-! ## Remaining edge arities -/

/-- Explicit flattening of a source piece's usual edge-port finite set to its
literal equality fiber. -/
def equation588LocalPortsOfEdgeEquivFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588TaggedEdge sequence) :
    {port // port ∈
      (sequence.pieces edge.1).1.data.incidence.portsOfEdge edge.2} ≃
      Equation588LocalEdgePortFiber edge where
  toFun port := ⟨port.1,
    ((sequence.pieces edge.1).1.data.incidence.mem_portsOfEdge
      edge.2 port.1).mp port.2⟩
  invFun port := ⟨port.1,
    ((sequence.pieces edge.1).1.data.incidence.mem_portsOfEdge
      edge.2 port.1).mpr port.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Complete pointwise source-to-candidate equivalence for the unsplit port
fiber of one surviving edge. -/
def equation588SourcePortsOfEdgeEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    {port // port ∈
      (sequence.pieces edge.1.1).1.data.incidence.portsOfEdge edge.1.2} ≃
      Equation588CandidateRawEdgePortFiber (Sum.inl edge) :=
  (equation588LocalPortsOfEdgeEquivFiber edge.1).trans
    (equation588SurvivingLocalEdgePortFiberEquivCandidateRaw edge)

/-- A surviving source edge has the exact port cardinality of its literal
piece-local edge. -/
theorem equation588CandidateRaw_source_portsOfEdge_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (edge : Equation588SurvivingTaggedEdge sequence) :
    ((equation588CandidateRawIncidence sequence).portsOfEdge
      (equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inl edge))).card =
      ((sequence.pieces edge.1.1).1.data.incidence.portsOfEdge
        edge.1.2).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr
      (equation588SourcePortsOfEdgeEquivCandidateRaw edge)).symm

/-- A retained all-empty line slot has no candidate raw ports. -/
theorem equation588CandidateRaw_allEmpty_portsOfEdge_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (line : Equation588AllEmptyPushoutLine sequence) :
    ((equation588CandidateRawIncidence sequence).portsOfEdge
      (equation588GlobalEdgeSlotEquivIdentity sequence
        (Sum.inr (Sum.inr line)))).card = 0 := by
  rw [equation588CandidateRaw_portsOfEdge_card]
  simpa using Fintype.card_congr
    (equation588GlobalAllEmptySlotPortFiberEquivEmpty line)

/-- Every nonempty end of the candidate raw incidence has exactly one port. -/
theorem equation588CandidateRawIncidence_nonemptyEndsHaveOnePort
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).NonemptyEndsHaveOnePort := by
  intro edge status nonempty
  let slot := (equation588GlobalEdgeSlotEquivIdentity sequence).symm edge
  have edgeName :
      equation588GlobalEdgeSlotEquivIdentity sequence slot = edge :=
    (equation588GlobalEdgeSlotEquivIdentity sequence).apply_symm_apply edge
  rw [← edgeName] at nonempty ⊢
  rcases slot with source | compressionOrEmpty
  · rw [equation588CandidateRaw_source_portsOfEdge_card]
    have sourceNonempty :
        (sequence.pieces source.1.1).1.data.incidence.edgeForm source.1.2 =
          .nonemptyEnd status := by
      simpa [equation588TaggedEdgeForm] using nonempty
    exact (sequence.pieces source.1.1).1.wellFormed.nonemptyEndsHaveOnePort
      source.1.2 status sourceNonempty
  · rcases compressionOrEmpty with compression | empty <;>
      simp [equation588CandidateRawIncidence] at nonempty

/-- Every empty end of the candidate raw incidence has no ports. -/
theorem equation588CandidateRawIncidence_emptyEndsHaveNoPorts
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).EmptyEndsHaveNoPorts := by
  intro edge emptyEnd
  let slot := (equation588GlobalEdgeSlotEquivIdentity sequence).symm edge
  have edgeName :
      equation588GlobalEdgeSlotEquivIdentity sequence slot = edge :=
    (equation588GlobalEdgeSlotEquivIdentity sequence).apply_symm_apply edge
  rw [← edgeName] at emptyEnd ⊢
  rcases slot with source | compressionOrEmpty
  · rw [equation588CandidateRaw_source_portsOfEdge_card]
    have sourceEmpty :
        (sequence.pieces source.1.1).1.data.incidence.edgeForm source.1.2 =
          .emptyEnd := by
      simpa [equation588TaggedEdgeForm] using emptyEnd
    exact (sequence.pieces source.1.1).1.wellFormed.emptyEndsHaveNoPorts
      source.1.2 sourceEmpty
  · rcases compressionOrEmpty with compression | empty
    · simp [equation588CandidateRawIncidence] at emptyEnd
    · exact equation588CandidateRaw_allEmpty_portsOfEdge_card empty

/-! ## Atom-side valence fibers -/

/-- Exact tagged source-port fiber over one tagged atom and one local side. -/
abbrev Equation588TaggedAtomPortSideFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (atom : Equation588TaggedAtom sequence) (side : Side) :=
  {port : Equation588TaggedPort sequence //
    equation588TaggedPortAtom sequence port = atom ∧
      equation588TaggedPortSide sequence port = side}

/-- One piece-local atom-side finite-set fiber is explicitly equivalent to
the corresponding dependent tagged source-port fiber. -/
def equation588LocalAtomPortSideFiberEquivTagged
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (atom : Equation588TaggedAtom sequence) (side : Side) :
    {port // port ∈
      (sequence.pieces atom.1).1.data.incidence.portsAtAtomOnSide
        atom.2 side} ≃
      Equation588TaggedAtomPortSideFiber atom side := by
  rcases atom with ⟨piece, atom⟩
  apply Equiv.ofBijective
    (fun port => by
      have localFacts :=
        ((sequence.pieces piece).1.data.incidence.mem_portsAtAtomOnSide
          atom side port.1).mp port.2
      exact ⟨⟨piece, port.1⟩, ⟨
        Sigma.ext (by rfl) (heq_of_eq localFacts.1),
        localFacts.2⟩⟩)
  constructor
  · intro first second equal
    apply Subtype.ext
    have taggedEqual := congrArg Subtype.val equal
    exact eq_of_heq (Sigma.mk.inj_iff.mp taggedEqual).2
  · rintro ⟨⟨otherPiece, port⟩, atomEqual, sideEqual⟩
    have pieceEqual : otherPiece = piece := congrArg Sigma.fst atomEqual
    subst otherPiece
    have localAtomEqual :
        (sequence.pieces piece).1.data.incidence.portAtom port = atom :=
      eq_of_heq (Sigma.mk.inj_iff.mp atomEqual).2
    refine ⟨⟨port,
      ((sequence.pieces piece).1.data.incidence.mem_portsAtAtomOnSide
        atom side port).mpr ⟨localAtomEqual, sideEqual⟩⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- The `Identity`-implemented candidate raw atom-side finite-set fiber. -/
abbrev Equation588CandidateRawAtomPortSideFiber
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (atom : Equation588TaggedAtom sequence) (side : Side) :=
  {port : (equation588CandidateRawIncidence sequence).Port //
    port ∈ (equation588CandidateRawIncidence sequence).portsAtAtomOnSide
      (equation588TaggedAtomEquivIdentity sequence atom) side}

/-- Explicit bridge from a dependent tagged atom-side fiber to its canonical
`Identity` raw-incidence implementation. -/
def equation588TaggedAtomPortSideFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (atom : Equation588TaggedAtom sequence) (side : Side) :
    Equation588TaggedAtomPortSideFiber atom side ≃
      Equation588CandidateRawAtomPortSideFiber atom side where
  toFun port := ⟨equation588TaggedPortEquivIdentity sequence port.1, by
    apply ((equation588CandidateRawIncidence sequence).mem_portsAtAtomOnSide
      (equation588TaggedAtomEquivIdentity sequence atom) side _).mpr
    constructor
    · rw [equation588CandidateRawIncidence_portAtom_naming, port.2.1]
    · rw [equation588CandidateRawIncidence_portSide_naming]
      exact port.2.2⟩
  invFun port := by
    let taggedPort :=
      (equation588TaggedPortEquivIdentity sequence).symm port.1
    have rawFacts :=
      ((equation588CandidateRawIncidence sequence).mem_portsAtAtomOnSide
        (equation588TaggedAtomEquivIdentity sequence atom)
          side port.1).mp port.2
    have atomEqual : equation588TaggedPortAtom sequence taggedPort = atom := by
      apply (equation588TaggedAtomEquivIdentity sequence).injective
      simpa [taggedPort, equation588CandidateRawIncidence] using rawFacts.1
    have sideEqual : equation588TaggedPortSide sequence taggedPort = side := by
      simpa [taggedPort, equation588CandidateRawIncidence] using rawFacts.2
    exact ⟨taggedPort, atomEqual, sideEqual⟩
  left_inv port := Subtype.ext
    ((equation588TaggedPortEquivIdentity sequence).left_inv port.1)
  right_inv port := Subtype.ext
    ((equation588TaggedPortEquivIdentity sequence).right_inv port.1)

/-- Complete piece-local-to-candidate equivalence at one tagged atom and
fixed side. -/
def equation588LocalAtomPortSideFiberEquivCandidateRaw
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (atom : Equation588TaggedAtom sequence) (side : Side) :
    {port // port ∈
      (sequence.pieces atom.1).1.data.incidence.portsAtAtomOnSide
        atom.2 side} ≃
      Equation588CandidateRawAtomPortSideFiber atom side :=
  (equation588LocalAtomPortSideFiberEquivTagged atom side).trans
    (equation588TaggedAtomPortSideFiberEquivCandidateRaw atom side)

/-- Candidate raw atom-side cardinality is transported pointwise from the
exact corresponding source-piece fiber. -/
theorem equation588CandidateRaw_portsAtAtomOnSide_card
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (atom : Equation588TaggedAtom sequence) (side : Side) :
    ((equation588CandidateRawIncidence sequence).portsAtAtomOnSide
      (equation588TaggedAtomEquivIdentity sequence atom) side).card =
      ((sequence.pieces atom.1).1.data.incidence.portsAtAtomOnSide
        atom.2 side).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr
      (equation588LocalAtomPortSideFiberEquivCandidateRaw atom side)).symm

/-- Every candidate atom has exactly two top ports. -/
theorem equation588CandidateRawIncidence_atomsHaveTwoTopPorts
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).AtomsHaveTwoTopPorts := by
  intro rawAtom
  let atom := (equation588TaggedAtomEquivIdentity sequence).symm rawAtom
  have atomName : equation588TaggedAtomEquivIdentity sequence atom = rawAtom :=
    (equation588TaggedAtomEquivIdentity sequence).apply_symm_apply rawAtom
  change ((equation588CandidateRawIncidence sequence).portsAtAtomOnSide
    rawAtom .top).card = 2
  rw [← atomName, equation588CandidateRaw_portsAtAtomOnSide_card]
  exact (sequence.pieces atom.1).1.wellFormed.atomsHaveTwoTopPorts atom.2

/-- Every candidate atom has exactly two bottom ports. -/
theorem equation588CandidateRawIncidence_atomsHaveTwoBottomPorts
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).AtomsHaveTwoBottomPorts := by
  intro rawAtom
  let atom := (equation588TaggedAtomEquivIdentity sequence).symm rawAtom
  have atomName : equation588TaggedAtomEquivIdentity sequence atom = rawAtom :=
    (equation588TaggedAtomEquivIdentity sequence).apply_symm_apply rawAtom
  change ((equation588CandidateRawIncidence sequence).portsAtAtomOnSide
    rawAtom .bottom).card = 2
  rw [← atomName, equation588CandidateRaw_portsAtAtomOnSide_card]
  exact (sequence.pieces atom.1).1.wellFormed.atomsHaveTwoBottomPorts atom.2

/-! ## Complete incidence-local arity certificate -/

/-- The candidate raw incidence satisfies all five edge-arity and atom-valence
clauses.  This is an incidence-local boundary only: no line paths, initial-link
data, layers, molecule, or equation (5.88) are asserted here. -/
theorem equation588CandidateRawIncidence_arityWellFormed
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Section15StructuralSequence parameters ell H) :
    (equation588CandidateRawIncidence sequence).ArityWellFormed :=
  ⟨(equation588CandidateRawIncidence_bondOrientationWellFormed sequence)
      |>.bondsHaveTwoPorts,
    equation588CandidateRawIncidence_nonemptyEndsHaveOnePort sequence,
    equation588CandidateRawIncidence_emptyEndsHaveNoPorts sequence,
    equation588CandidateRawIncidence_atomsHaveTwoTopPorts sequence,
    equation588CandidateRawIncidence_atomsHaveTwoBottomPorts sequence⟩

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev Equation588CandidateRawAtomPortSideFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedAtom parameters ell H
              sequence →
            Side → Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawAtomPortSideFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawEdgePortFiber :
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
    @Section15StructuralEngine.Equation588CandidateRawEdgePortFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CandidateRawEdgePortSideFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalEdgeSlot parameters ell H
              sequence →
            Side → Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawEdgePortSideFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawIncidence :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_allEmpty_portsOfEdge_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (line :
      @Equation588AllEmptyPushoutLine parameters ell H
        sequence),
    Eq.{1}
      (Finset.card.{0}
        (RawIncidence.portsOfEdge
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            (Sum.inr.{0, 0} (Sum.inr.{0, 0} line)))))
      (OfNat.ofNat.{0} 0) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_allEmpty_portsOfEdge_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_bond_portsOfEdgeOnSide_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      RawIncidence.Edge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    Eq.{1}
        (RawIncidence.edgeForm
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          edge)
        EdgeForm.bond →
      ∀ (side : Side),
        Eq.{1}
          (Finset.card.{0}
            (RawIncidence.portsOfEdgeOnSide
              (@equation588CandidateRawIncidence parameters ell H
                sequence)
              edge side))
          (OfNat.ofNat.{0} 1) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRaw_bond_portsOfEdgeOnSide_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_compression_portsOfEdgeOnSide_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (bond :
      @Equation588GlobalCompressionBond parameters ell H
        sequence)
    (side : Side),
    Eq.{1}
      (Finset.card.{0}
        (RawIncidence.portsOfEdgeOnSide
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond)))
          side))
      (OfNat.ofNat.{0} 1) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_compression_portsOfEdgeOnSide_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_portsAtAtomOnSide_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (atom :
      @Equation588TaggedAtom parameters ell H
        sequence)
    (side : Side),
    Eq.{1}
      (Finset.card.{0}
        (RawIncidence.portsAtAtomOnSide
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588TaggedAtomEquivIdentity parameters ell H
              sequence)
            atom)
          side))
      (Finset.card.{0}
        (RawIncidence.portsAtAtomOnSide
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} atom)))))
          (Sigma.snd.{0, 0} atom) side)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_portsAtAtomOnSide_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_portsOfEdge_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (slot :
      @Equation588GlobalEdgeSlot parameters ell H
        sequence),
    Eq.{1}
      (Finset.card.{0}
        (RawIncidence.portsOfEdge
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            slot)))
      (Fintype.card.{0}
        (@Equation588GlobalEdgeSlotPortFiber parameters ell H
          sequence slot)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_portsOfEdge_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_portsOfEdge_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence),
    Eq.{1}
      (Finset.card.{0}
        (RawIncidence.portsOfEdge
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            (Sum.inl.{0, 0} edge))))
      (Finset.card.{0}
        (RawIncidence.portsOfEdge
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
          (Sigma.snd.{0, 0} (Subtype.val.{1} edge)))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_portsOfEdge_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRaw_source_portsOfEdgeOnSide_card :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (edge :
      @Equation588SurvivingTaggedEdge parameters ell H
        sequence)
    (side : Side),
    Eq.{1}
      (Finset.card.{0}
        (RawIncidence.portsOfEdgeOnSide
          (@equation588CandidateRawIncidence parameters ell H
            sequence)
          (DFunLike.coe.{1, 1, 1}
            (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
              sequence)
            (Sum.inl.{0, 0} edge))
          side))
      (Finset.card.{0}
        (RawIncidence.portsOfEdgeOnSide
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence
                  (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
          (Sigma.snd.{0, 0} (Subtype.val.{1} edge)) side)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRaw_source_portsOfEdgeOnSide_card parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_arityWellFormed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.ArityWellFormed
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_arityWellFormed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_atomsHaveTwoBottomPorts :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.AtomsHaveTwoBottomPorts
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_atomsHaveTwoBottomPorts parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_atomsHaveTwoTopPorts :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.AtomsHaveTwoTopPorts
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_atomsHaveTwoTopPorts parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_bondOrientationWellFormed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.BondOrientationWellFormed
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_bondOrientationWellFormed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawIncidence_edgeForm_naming :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      @Equation588GlobalEdgeSlot parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.edgeForm
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          edge))
      (@equation588GlobalEdgeSlotForm parameters ell H
        sequence edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_edgeForm_naming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_emptyEndsHaveNoPorts :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.EmptyEndsHaveNoPorts
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_emptyEndsHaveNoPorts parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawIncidence_lineOfEdge_naming :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (edge :
      @Equation588GlobalEdgeSlot parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.lineOfEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
            sequence)
          edge))
      (DFunLike.coe.{1, 1, 1}
        (@equation588PushoutLineEquivIdentity parameters ell H
          sequence)
        (@equation588GlobalEdgeSlotOwner parameters ell H
          sequence edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_lineOfEdge_naming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawIncidence_nonemptyEndsHaveOnePort :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    RawIncidence.NonemptyEndsHaveOnePort
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_nonemptyEndsHaveOnePort parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawIncidence_portAtom_naming :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.portAtom
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588TaggedPortEquivIdentity parameters ell H
            sequence)
          port))
      (DFunLike.coe.{1, 1, 1}
        (@equation588TaggedAtomEquivIdentity parameters ell H
          sequence)
        (@equation588TaggedPortAtom parameters ell H
          sequence port)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_portAtom_naming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawIncidence_portEdge_naming :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.portEdge
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588TaggedPortEquivIdentity parameters ell H
            sequence)
          port))
      (DFunLike.coe.{1, 1, 1}
        (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
          sequence)
        (@equation588GlobalPortEdge parameters ell H
          sequence port)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_portEdge_naming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawIncidence_portSide_naming :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (port :
      @Equation588TaggedPort parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.portSide
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588TaggedPortEquivIdentity parameters ell H
            sequence)
          port))
      (@equation588TaggedPortSide parameters ell H
        sequence port) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_portSide_naming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588CandidateRawPortsOfEdgeOnSideEquivFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (slot :
              @Equation588GlobalEdgeSlot parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (Subtype.{1}
                  fun
                    (port :
                      RawIncidence.Port
                        (@equation588CandidateRawIncidence parameters ell H
                          sequence)) =>
                  Membership.mem.{0, 0}
                    (RawIncidence.portsOfEdgeOnSide
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)
                      (DFunLike.coe.{1, 1, 1}
                        (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
                          sequence)
                        slot)
                      side)
                    port)
                (@Equation588CandidateRawEdgePortSideFiber parameters ell H
                  sequence slot side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortsOfEdgeOnSideEquivFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588CompressionBondRoleSideFiber :=
  Section15StructuralEngine.Equation588CompressionBondRoleSideFiber

noncomputable abbrev equation588CompressionBondRoleSideFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (bond :
              @Equation588GlobalCompressionBond parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1} (Equation588CompressionBondRoleSideFiber side)
                (@Equation588CandidateRawEdgePortSideFiber parameters ell H
                  sequence
                  (Sum.inr.{0, 0} (Sum.inl.{0, 0} bond)) side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CompressionBondRoleSideFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalEdgeSlotPortFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (slot :
              @Equation588GlobalEdgeSlot parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588GlobalEdgeSlotPortFiber parameters ell H
                sequence slot)
              (@Equation588CandidateRawEdgePortFiber parameters ell H
                sequence slot) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotPortFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588GlobalEdgeSlotPortSideFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588GlobalEdgeSlot parameters ell H
              sequence →
            Side → Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588GlobalEdgeSlotPortSideFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588GlobalEdgeSlotPortSideFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (slot :
              @Equation588GlobalEdgeSlot parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (@Equation588GlobalEdgeSlotPortSideFiber parameters ell H
                  sequence slot side)
                (@Equation588CandidateRawEdgePortSideFiber parameters ell H
                  sequence slot side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588GlobalEdgeSlotPortSideFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LocalAtomPortSideFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (atom :
              @Equation588TaggedAtom parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (Subtype.{1}
                  fun
                    (port :
                      RawIncidence.Port
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                (Sigma.fst.{0, 0} atom)))))) =>
                  Membership.mem.{0, 0}
                    (RawIncidence.portsAtAtomOnSide
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0} atom)))))
                      (Sigma.snd.{0, 0} atom) side)
                    port)
                (@Equation588CandidateRawAtomPortSideFiber parameters ell H
                  sequence atom side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LocalAtomPortSideFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588LocalEdgePortFiber :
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
    @Section15StructuralEngine.Equation588LocalEdgePortFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LocalEdgePortFiberEquivTagged :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588TaggedEdge parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588LocalEdgePortFiber parameters ell H
                sequence edge)
              (@Equation588TaggedEdgePortFiber parameters ell H
                sequence edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LocalEdgePortFiberEquivTagged parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588LocalEdgePortSideFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedEdge parameters ell H
              sequence →
            Side → Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588LocalEdgePortSideFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LocalPortsOfEdgeEquivFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588TaggedEdge parameters ell H
                sequence) →
            Equiv.{1, 1}
              (Subtype.{1}
                fun
                  (port :
                    RawIncidence.Port
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0} edge)))))) =>
                Membership.mem.{0, 0}
                  (RawIncidence.portsOfEdge
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            (Sigma.fst.{0, 0} edge)))))
                    (Sigma.snd.{0, 0} edge))
                  port)
              (@Equation588LocalEdgePortFiber parameters ell H
                sequence edge) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LocalPortsOfEdgeEquivFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LocalPortsOfEdgeOnSideEquivFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588TaggedEdge parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (Subtype.{1}
                  fun
                    (port :
                      RawIncidence.Port
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                (Sigma.fst.{0, 0} edge)))))) =>
                  Membership.mem.{0, 0}
                    (RawIncidence.portsOfEdgeOnSide
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0} edge)))))
                      (Sigma.snd.{0, 0} edge) side)
                    port)
                (@Equation588LocalEdgePortSideFiber parameters ell H
                  sequence edge side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LocalPortsOfEdgeOnSideEquivFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588SourcePortsOfEdgeEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence) →
            Equiv.{1, 1}
              (Subtype.{1}
                fun
                  (port :
                    RawIncidence.Port
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))) =>
                Membership.mem.{0, 0}
                  (RawIncidence.portsOfEdge
                    (MoleculeData.incidence
                      (LabeledMolecule.data
                        (Subtype.val.{1}
                          (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                            sequence
                            (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
                    (Sigma.snd.{0, 0} (Subtype.val.{1} edge)))
                  port)
              (@Equation588CandidateRawEdgePortFiber parameters ell H
                sequence
                (Sum.inl.{0, 0} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588SourcePortsOfEdgeEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588SourcePortsOfEdgeOnSideEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (Subtype.{1}
                  fun
                    (port :
                      RawIncidence.Port
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))) =>
                  Membership.mem.{0, 0}
                    (RawIncidence.portsOfEdgeOnSide
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0} (Subtype.val.{1} edge))))))
                      (Sigma.snd.{0, 0} (Subtype.val.{1} edge)) side)
                    port)
                (Subtype.{1}
                  fun
                    (port :
                      RawIncidence.Port
                        (@equation588CandidateRawIncidence parameters ell H
                          sequence)) =>
                  Membership.mem.{0, 0}
                    (RawIncidence.portsOfEdgeOnSide
                      (@equation588CandidateRawIncidence parameters ell H
                        sequence)
                      (DFunLike.coe.{1, 1, 1}
                        (@equation588GlobalEdgeSlotEquivIdentity parameters ell H
                          sequence)
                        (Sum.inl.{0, 0} edge))
                      side)
                    port) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588SourcePortsOfEdgeOnSideEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588SurvivingLocalEdgePortFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence) →
            Equiv.{1, 1}
              (@Equation588LocalEdgePortFiber parameters ell H
                sequence
                (Subtype.val.{1} edge))
              (@Equation588CandidateRawEdgePortFiber parameters ell H
                sequence
                (Sum.inl.{0, 0} edge)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588SurvivingLocalEdgePortFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588SurvivingLocalEdgePortSideFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (edge :
              @Equation588SurvivingTaggedEdge parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (@Equation588LocalEdgePortSideFiber parameters ell H
                  sequence
                  (Subtype.val.{1} edge) side)
                (@Equation588CandidateRawEdgePortSideFiber parameters ell H
                  sequence
                  (Sum.inl.{0, 0} edge) side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588SurvivingLocalEdgePortSideFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedAtomKind :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) →
          @Equation588TaggedAtom parameters ell H
              sequence →
            AtomKind :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588TaggedAtomKind parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateRawIncidence_atomKind_naming :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (atom :
      @Equation588TaggedAtom parameters ell H
        sequence),
    Eq.{1}
      (RawIncidence.atomKind
        (@equation588CandidateRawIncidence parameters ell H
          sequence)
        (DFunLike.coe.{1, 1, 1}
          (@equation588TaggedAtomEquivIdentity parameters ell H
            sequence)
          atom))
      (@equation588TaggedAtomKind parameters ell H
        sequence atom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateRawIncidence_atomKind_naming parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev Equation588TaggedAtomPortSideFiber :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          @Equation588TaggedAtom parameters ell H
              sequence →
            Side → Type :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588TaggedAtomPortSideFiber parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588LocalAtomPortSideFiberEquivTagged :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (atom :
              @Equation588TaggedAtom parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (Subtype.{1}
                  fun
                    (port :
                      RawIncidence.Port
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                (Sigma.fst.{0, 0} atom)))))) =>
                  Membership.mem.{0, 0}
                    (RawIncidence.portsAtAtomOnSide
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              (Sigma.fst.{0, 0} atom)))))
                      (Sigma.snd.{0, 0} atom) side)
                    port)
                (@Equation588TaggedAtomPortSideFiber parameters ell H
                  sequence atom side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588LocalAtomPortSideFiberEquivTagged parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

noncomputable abbrev equation588TaggedAtomPortSideFiberEquivCandidateRaw :
  {parameters : Proposition325Parameters} →
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)} →
      {H : Finset.{0} ℕ} →
        {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} →
          (atom :
              @Equation588TaggedAtom parameters ell H
                sequence) →
            (side : Side) →
              Equiv.{1, 1}
                (@Equation588TaggedAtomPortSideFiber parameters ell H
                  sequence atom side)
                (@Equation588CandidateRawAtomPortSideFiber parameters ell H
                  sequence atom side) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588TaggedAtomPortSideFiberEquivCandidateRaw parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
