module

public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: exact shared-bond read after write

Locked source: arXiv:2408.07818v3, Definition 7.3(1)--(4), Remark 7.4,
and proof part 3 of Proposition 7.5, printed pages 64--66.  The top edge of
an earlier child atom and the bottom edge of its later parent are the same
literal edge variable.  They must therefore be connected by an exact
read-after-write theorem, not treated as independent atom-local variables.

Building on the committed edge decomposition, this module numbers
bottom ports as well as top ports by `Fin 2`.  For every `ParentVia edge
parent child`, it recovers the unique child output slot and unique parent
input slot naming that exact raw edge.  Updating the child then places the
corresponding component of its ordered local output at precisely the
coordinate read through the parent's ordered incoming pair.

This is only a literal all-edge reader-state identity.  It does not choose
an atom schedule, bind kernels, preserve a fixed-end fiber, assert measure
preservation or independence, construct `Delta_n`, or prove equation (7.15).
-/

namespace Boltzmann.Molecule

noncomputable section

/-! ## Ordered phase pairs indexed by the literal two-slot carrier -/

/-- Read component zero or one of an ordered Definition 7.3 phase pair. -/
def definition73PhasePairAtSlot {d : ℕ}
    (phases : PhasePoint d × PhasePoint d) (slot : Fin 2) : PhasePoint d :=
  if slot = 0 then phases.1 else phases.2

@[simp]
theorem definition73PhasePairAtSlot_zero {d : ℕ}
    (phases : PhasePoint d × PhasePoint d) :
    definition73PhasePairAtSlot phases 0 = phases.1 := by
  simp [definition73PhasePairAtSlot]

@[simp]
theorem definition73PhasePairAtSlot_one {d : ℕ}
    (phases : PhasePoint d × PhasePoint d) :
    definition73PhasePairAtSlot phases 1 = phases.2 := by
  simp [definition73PhasePairAtSlot]

namespace RawIncidence

variable {M : RawIncidence}

namespace Definition73AtomBranchPresentation

variable {atom : M.Atom}

/-! ## Bottom input slots dual to the committed top-output slots -/

/-- The literal bottom port in slot zero or one of a branch presentation. -/
def bottomPortAtSlot
    (presentation : M.Definition73AtomBranchPresentation atom)
    (slot : Fin 2) : M.Port :=
  if slot = 0 then presentation.bottomFirst else presentation.bottomSecond

@[simp]
theorem bottomPortAtSlot_zero
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.bottomPortAtSlot 0 = presentation.bottomFirst := by
  simp [bottomPortAtSlot]

@[simp]
theorem bottomPortAtSlot_one
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.bottomPortAtSlot 1 = presentation.bottomSecond := by
  simp [bottomPortAtSlot]

/-- Every displayed bottom slot is a member of the literal bottom-port
fiber. -/
theorem bottomPortAtSlot_mem
    (presentation : M.Definition73AtomBranchPresentation atom)
    (slot : Fin 2) :
    presentation.bottomPortAtSlot slot ∈ M.bottomPortsAt atom := by
  fin_cases slot
  · simpa using presentation.bottomFirst_mem
  · simpa using presentation.bottomSecond_mem

/-- The two bottom slots retain their distinct raw port identities. -/
theorem bottomPortAtSlot_injective
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Function.Injective presentation.bottomPortAtSlot := by
  intro first second heq
  fin_cases first <;> fin_cases second
  · rfl
  · exact False.elim
      (presentation.bottomFirst_ne_second (by simpa using heq))
  · exact False.elim
      (presentation.bottomFirst_ne_second (by simpa using heq.symm))
  · rfl

/-- The literal edge read by a displayed bottom input slot. -/
def bottomEdgeAtSlot
    (presentation : M.Definition73AtomBranchPresentation atom)
    (slot : Fin 2) : M.Edge :=
  M.portEdge (presentation.bottomPortAtSlot slot)

@[simp]
theorem bottomEdgeAtSlot_zero
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.bottomEdgeAtSlot 0 =
      M.portEdge presentation.bottomFirst := by
  rfl

@[simp]
theorem bottomEdgeAtSlot_one
    (presentation : M.Definition73AtomBranchPresentation atom) :
    presentation.bottomEdgeAtSlot 1 =
      M.portEdge presentation.bottomSecond := by
  rfl

/-- A displayed bottom edge retains its actual bottom-side atom incidence. -/
theorem bottomEdgeAtSlot_incidence
    (presentation : M.Definition73AtomBranchPresentation atom)
    (slot : Fin 2) :
    M.EdgeAtAtomOnSide atom .bottom
      (presentation.bottomEdgeAtSlot slot) := by
  exact M.edgeAtAtomOnBottom_portEdge
    (presentation.bottomPortAtSlot_mem slot)

/-- Well-formed edge arity upgrades distinct displayed bottom ports to
distinct literal edge identities. -/
theorem bottomEdgeAtSlot_injective
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed) :
    Function.Injective presentation.bottomEdgeAtSlot := by
  intro first second hedge
  apply presentation.bottomPortAtSlot_injective
  exact hpath.eq_port_of_same_edge_on_side hedge
    ((M.mem_bottomPortsAt atom _).mp
      (presentation.bottomPortAtSlot_mem first)).2
    ((M.mem_bottomPortsAt atom _).mp
      (presentation.bottomPortAtSlot_mem second)).2

/-! ## Slotwise phase readers and writers -/

/-- Read the all-edge phase at one displayed bottom input slot. -/
def incomingPhaseAtSlot {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (slot : Fin 2) : PhasePoint d :=
  zEdges (presentation.bottomEdgeAtSlot slot)

@[simp]
theorem incomingPhaseAtSlot_zero {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    presentation.incomingPhaseAtSlot zEdges 0 =
      (presentation.incomingPhasePair zEdges).1 := by
  rfl

@[simp]
theorem incomingPhaseAtSlot_one {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    presentation.incomingPhaseAtSlot zEdges 1 =
      (presentation.incomingPhasePair zEdges).2 := by
  rfl

/-- The slotwise bottom reader is exactly component selection from the
existing ordered incoming phase pair. -/
theorem incomingPhaseAtSlot_eq_phasePairAtSlot {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (slot : Fin 2) :
    presentation.incomingPhaseAtSlot zEdges slot =
      definition73PhasePairAtSlot
        (presentation.incomingPhasePair zEdges) slot := by
  fin_cases slot <;> rfl

/-- The literal two-edge update writes the selected component of the ordered
output pair at the selected top-slot edge. -/
@[simp]
theorem updateOutgoingAllEdgePhase_apply_topEdgeAtSlot {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) (slot : Fin 2) :
    presentation.updateOutgoingAllEdgePhase zEdges outgoing
        (presentation.topEdgeAtSlot slot) =
      definition73PhasePairAtSlot outgoing slot := by
  fin_cases slot
  · exact presentation.updateOutgoingAllEdgePhase_apply_first
      hpath zEdges outgoing
  · exact presentation.updateOutgoingAllEdgePhase_apply_second
      zEdges outgoing

/-- The complete phase--time state update has the same exact slotwise phase
write law. -/
@[simp]
theorem updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    (slot : Fin 2) :
    (presentation.updateAllEdgePhaseTimeState global localOutput).1
        (presentation.topEdgeAtSlot slot) =
      definition73PhasePairAtSlot localOutput.1 slot := by
  exact presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot
    hpath global.1 localOutput.1 slot

end Definition73AtomBranchPresentation

/-! ## Unique child-output and parent-input slots of a shared bond -/

/-- An oriented parent bond has exactly one displayed top slot at its child.
The raw edge identity is retained in the predicate. -/
theorem existsUnique_definition73ChildTopSlot_of_parentVia
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hparent : M.ParentVia edge parent child) :
    ∃! slot : Fin 2,
      (presentations child).topEdgeAtSlot slot = edge := by
  have hmem : edge ∈
      M.definition73OutgoingEdgeSupport presentations child :=
    (M.parentVia_iff_mem_definition73Incoming_outgoing
      hpath presentations edge parent child).mp hparent |>.2
  change edge ∈ (presentations child).outgoingEdgeSupport at hmem
  simp only [Definition73AtomBranchPresentation.outgoingEdgeSupport,
    Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hfirst | hsecond
  · refine ⟨0, ?_, ?_⟩
    · simpa using hfirst.symm
    · intro candidate hcandidate
      apply (presentations child).topEdgeAtSlot_injective hpath
      calc
        (presentations child).topEdgeAtSlot candidate = edge := hcandidate
        _ = (presentations child).topEdgeAtSlot 0 := by
          simpa using hfirst
  · refine ⟨1, ?_, ?_⟩
    · simpa using hsecond.symm
    · intro candidate hcandidate
      apply (presentations child).topEdgeAtSlot_injective hpath
      calc
        (presentations child).topEdgeAtSlot candidate = edge := hcandidate
        _ = (presentations child).topEdgeAtSlot 1 := by
          simpa using hsecond

/-- The same oriented bond has exactly one displayed bottom slot at its
parent.  This is not an end-coordinate decomposition: the edge remains the
same shared bond produced by the child. -/
theorem existsUnique_definition73ParentBottomSlot_of_parentVia
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hparent : M.ParentVia edge parent child) :
    ∃! slot : Fin 2,
      (presentations parent).bottomEdgeAtSlot slot = edge := by
  have hmem : edge ∈
      M.definition73IncomingEdgeSupport presentations parent :=
    (M.parentVia_iff_mem_definition73Incoming_outgoing
      hpath presentations edge parent child).mp hparent |>.1
  change edge ∈ (presentations parent).incomingEdgeSupport at hmem
  simp only [Definition73AtomBranchPresentation.incomingEdgeSupport,
    Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hfirst | hsecond
  · refine ⟨0, ?_, ?_⟩
    · simpa using hfirst.symm
    · intro candidate hcandidate
      apply (presentations parent).bottomEdgeAtSlot_injective hpath
      calc
        (presentations parent).bottomEdgeAtSlot candidate = edge := hcandidate
        _ = (presentations parent).bottomEdgeAtSlot 0 := by
          simpa using hfirst
  · refine ⟨1, ?_, ?_⟩
    · simpa using hsecond.symm
    · intro candidate hcandidate
      apply (presentations parent).bottomEdgeAtSlot_injective hpath
      calc
        (presentations parent).bottomEdgeAtSlot candidate = edge := hcandidate
        _ = (presentations parent).bottomEdgeAtSlot 1 := by
          simpa using hsecond

/-- Explicit membership alternatives in the parent's existing ordered
incoming edge pair.  No relabeling or line quotient appears. -/
theorem definition73ParentIncomingEdgePair_alternatives_of_parentVia
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hparent : M.ParentVia edge parent child) :
    edge = (presentations parent).incomingEdgePair.1 ∨
      edge = (presentations parent).incomingEdgePair.2 := by
  have hmem : edge ∈
      M.definition73IncomingEdgeSupport presentations parent :=
    (M.parentVia_iff_mem_definition73Incoming_outgoing
      hpath presentations edge parent child).mp hparent |>.1
  change edge ∈ (presentations parent).incomingEdgeSupport at hmem
  simp only [Definition73AtomBranchPresentation.incomingEdgeSupport,
    Finset.mem_insert, Finset.mem_singleton] at hmem
  change edge = M.portEdge (presentations parent).bottomFirst ∨
    edge = M.portEdge (presentations parent).bottomSecond
  exact hmem

/-! ## The exact shared-coordinate read-after-write law -/

/-- If the displayed child and parent slots name the oriented bond, then the
parent reads exactly the selected component written by the child at that same
raw edge. -/
theorem definition73SharedBond_readAfterWrite {d : ℕ}
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (_hparent : M.ParentVia edge parent child)
    {childSlot parentSlot : Fin 2}
    (hchildSlot : (presentations child).topEdgeAtSlot childSlot = edge)
    (hparentSlot :
      (presentations parent).bottomEdgeAtSlot parentSlot = edge)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    (presentations parent).incomingPhaseAtSlot
        ((presentations child).updateAllEdgePhaseTimeState
          global localOutput).1 parentSlot =
      definition73PhasePairAtSlot localOutput.1 childSlot := by
  unfold Definition73AtomBranchPresentation.incomingPhaseAtSlot
  rw [hparentSlot, ← hchildSlot]
  exact (presentations child).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
    hpath global localOutput childSlot

/-- The exact read-after-write slots exist uniquely as a pair.  The first
coordinate is the child's output slot and the second is the parent's input
slot; both equations retain the original `ParentVia` edge identity. -/
theorem existsUnique_definition73SharedBondSlots_readAfterWrite {d : ℕ}
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hparent : M.ParentVia edge parent child)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    ∃! slots : Fin 2 × Fin 2,
      (presentations child).topEdgeAtSlot slots.1 = edge ∧
        (presentations parent).bottomEdgeAtSlot slots.2 = edge ∧
        (presentations parent).incomingPhaseAtSlot
            ((presentations child).updateAllEdgePhaseTimeState
              global localOutput).1 slots.2 =
          definition73PhasePairAtSlot localOutput.1 slots.1 := by
  rcases M.existsUnique_definition73ChildTopSlot_of_parentVia
      hpath presentations hparent with
    ⟨childSlot, hchildSlot, hchildUnique⟩
  rcases M.existsUnique_definition73ParentBottomSlot_of_parentVia
      hpath presentations hparent with
    ⟨parentSlot, hparentSlot, hparentUnique⟩
  refine ⟨(childSlot, parentSlot),
    ⟨hchildSlot, hparentSlot,
      M.definition73SharedBond_readAfterWrite hpath presentations hparent
        hchildSlot hparentSlot global localOutput⟩, ?_⟩
  intro candidate hcandidate
  apply Prod.ext
  · exact hchildUnique candidate.1 hcandidate.1
  · exact hparentUnique candidate.2 hcandidate.2.1

/-- In the parent's existing ordered incoming phase pair, the child write is
visible in exactly the first or second component according to the unique
bottom slot.  The separate uniqueness theorem above makes these alternatives
an exact coordinate classification rather than an aggregate assertion. -/
theorem definition73ParentIncomingPhasePair_readAfterWrite_alternatives
    {d : ℕ}
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hparent : M.ParentVia edge parent child)
    {childSlot : Fin 2}
    (hchildSlot : (presentations child).topEdgeAtSlot childSlot = edge)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    (edge = (presentations parent).incomingEdgePair.1 ∧
        ((presentations parent).incomingPhasePair
          ((presentations child).updateAllEdgePhaseTimeState
            global localOutput).1).1 =
          definition73PhasePairAtSlot localOutput.1 childSlot) ∨
      (edge = (presentations parent).incomingEdgePair.2 ∧
        ((presentations parent).incomingPhasePair
          ((presentations child).updateAllEdgePhaseTimeState
            global localOutput).1).2 =
          definition73PhasePairAtSlot localOutput.1 childSlot) := by
  rcases M.existsUnique_definition73ParentBottomSlot_of_parentVia
      hpath presentations hparent with
    ⟨parentSlot, hparentSlot, _hparentUnique⟩
  fin_cases parentSlot
  · apply Or.inl
    constructor
    · simpa using hparentSlot.symm
    · simpa using
        (M.definition73SharedBond_readAfterWrite hpath presentations hparent
          hchildSlot hparentSlot global localOutput)
  · apply Or.inr
    constructor
    · simpa using hparentSlot.symm
    · simpa using
        (M.definition73SharedBond_readAfterWrite hpath presentations hparent
          hchildSlot hparentSlot global localOutput)

end RawIncidence

end

end Boltzmann.Molecule
