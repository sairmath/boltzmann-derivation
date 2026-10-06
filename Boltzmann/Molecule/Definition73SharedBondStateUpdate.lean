module

public import Boltzmann.Molecule.Definition73TopOutputInsertion

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: shared-bond supports and a literal phase--time state update

Locked source: arXiv:2408.07818v3, Definition 7.3(1)--(4), Remark 7.4,
and proof part 3 of Proposition 7.5, printed pages 64--66.  The paper assigns
one phase variable to each literal edge.  Hence a top edge of an earlier
atom and the serial bottom edge of its later parent are one shared global
coordinate, not two independent atom-local coordinates.

This module exposes that dependency before any global product of the
local distributions is attempted.  A presentation family gives exact
two-edge input and output supports at every atom.  Same-side supports of
distinct atoms are disjoint, while an input/output overlap is exactly an
oriented `ParentVia` bond, with the input atom the parent and the output atom
the child.

The final construction is a literal update on the complete all-edge/real-time
reader carrier: it writes an atom's two top-edge phases and its own time.
It is intentionally not an update on the equation-(7.6) integration carrier.
In particular it does not preserve a fixed-end fiber unless the separate
compatibility condition from `Definition73TopOutputInsertion` is supplied.
No atomwise measure independence, schedule equality, `Delta_n`, kernel
composition, or equation (7.15) is claimed here.
-/

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence

/-! ## Presentation families and their exact two-edge supports -/

/-- One literal ordered branch presentation at every actual atom.  This is
only a family of coordinate charts; no global independence is built into the
type. -/
abbrev Definition73AtomBranchPresentationFamily (M : RawIncidence) :=
  (atom : M.Atom) → M.Definition73AtomBranchPresentation atom

namespace Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-- The two literal bottom-edge identities read by one atom-local kernel. -/
def incomingEdgeSupport
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Finset M.Edge :=
  {M.portEdge presentation.bottomFirst,
    M.portEdge presentation.bottomSecond}

/-- The two literal top-edge identities written by one atom-local output. -/
def outgoingEdgeSupport
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Finset M.Edge :=
  {M.portEdge presentation.topFirst,
    M.portEdge presentation.topSecond}

@[simp]
theorem mem_incomingEdgeSupport_iff
    (presentation : M.Definition73AtomBranchPresentation atom)
    (edge : M.Edge) :
    edge ∈ presentation.incomingEdgeSupport ↔
      M.EdgeAtAtomOnSide atom .bottom edge := by
  constructor
  · intro hedge
    simp only [incomingEdgeSupport, Finset.mem_insert,
      Finset.mem_singleton] at hedge
    rcases hedge with rfl | rfl
    · exact M.edgeAtAtomOnBottom_portEdge presentation.bottomFirst_mem
    · exact M.edgeAtAtomOnBottom_portEdge presentation.bottomSecond_mem
  · intro hedge
    rcases (M.edgeAtAtomOnSide_iff atom .bottom edge).mp hedge with
      ⟨port, hAtom, hSide, hEdge⟩
    have hport : port ∈ M.bottomPortsAt atom :=
      (M.mem_bottomPortsAt atom port).mpr ⟨hAtom, hSide⟩
    rcases presentation.bottom_exhaustive port hport with hfirst | hsecond
    · rw [← hEdge]
      exact Finset.mem_insert.mpr
        (Or.inl (congrArg M.portEdge hfirst))
    · rw [← hEdge]
      exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (congrArg M.portEdge hsecond)))

@[simp]
theorem mem_outgoingEdgeSupport_iff
    (presentation : M.Definition73AtomBranchPresentation atom)
    (edge : M.Edge) :
    edge ∈ presentation.outgoingEdgeSupport ↔
      M.EdgeAtAtomOnSide atom .top edge := by
  constructor
  · intro hedge
    simp only [outgoingEdgeSupport, Finset.mem_insert,
      Finset.mem_singleton] at hedge
    rcases hedge with rfl | rfl
    · rw [M.edgeAtAtomOnSide_iff]
      exact ⟨presentation.topFirst,
        (M.mem_topPortsAt atom presentation.topFirst).mp
          presentation.topFirst_mem |>.1,
        (M.mem_topPortsAt atom presentation.topFirst).mp
          presentation.topFirst_mem |>.2,
        rfl⟩
    · rw [M.edgeAtAtomOnSide_iff]
      exact ⟨presentation.topSecond,
        (M.mem_topPortsAt atom presentation.topSecond).mp
          presentation.topSecond_mem |>.1,
        (M.mem_topPortsAt atom presentation.topSecond).mp
          presentation.topSecond_mem |>.2,
        rfl⟩
  · intro hedge
    rcases (M.edgeAtAtomOnSide_iff atom .top edge).mp hedge with
      ⟨port, hAtom, hSide, hEdge⟩
    have hport : port ∈ M.topPortsAt atom :=
      (M.mem_topPortsAt atom port).mpr ⟨hAtom, hSide⟩
    rcases presentation.top_exhaustive port hport with hfirst | hsecond
    · rw [← hEdge]
      exact Finset.mem_insert.mpr
        (Or.inl (congrArg M.portEdge hfirst))
    · rw [← hEdge]
      exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (congrArg M.portEdge hsecond)))

end Definition73AtomBranchPresentation

variable {M : RawIncidence}

/-- The literal input support at an atom selected by a complete presentation
family. -/
def definition73IncomingEdgeSupport
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) : Finset M.Edge :=
  (presentations atom).incomingEdgeSupport

/-- The literal output support at an atom selected by a complete presentation
family. -/
def definition73OutgoingEdgeSupport
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) : Finset M.Edge :=
  (presentations atom).outgoingEdgeSupport

@[simp]
theorem mem_definition73IncomingEdgeSupport_iff
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (edge : M.Edge) :
    edge ∈ M.definition73IncomingEdgeSupport presentations atom ↔
      M.EdgeAtAtomOnSide atom .bottom edge := by
  exact (presentations atom).mem_incomingEdgeSupport_iff edge

@[simp]
theorem mem_definition73OutgoingEdgeSupport_iff
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (edge : M.Edge) :
    edge ∈ M.definition73OutgoingEdgeSupport presentations atom ↔
      M.EdgeAtAtomOnSide atom .top edge := by
  exact (presentations atom).mem_outgoingEdgeSupport_iff edge

/-! ## Exact shared-bond orientation -/

/-- In line-path data, an edge carrying both a bottom and a top incidence is
necessarily a bond.  This local copy avoids importing the later O-surgery
classification merely to recover the elementary arity consequence. -/
theorem LinePathWellFormed.definition73EdgeForm_eq_bond_of_bottom_top
    (hpath : M.LinePathWellFormed) {edge : M.Edge}
    {bottomAtom topAtom : M.Atom}
    (hbottom : M.EdgeAtAtomOnSide bottomAtom .bottom edge)
    (htop : M.EdgeAtAtomOnSide topAtom .top edge) :
    M.edgeForm edge = .bond := by
  rcases (M.edgeAtAtomOnSide_iff bottomAtom .bottom edge).mp hbottom with
    ⟨bottomPort, _, hbottomSide, hbottomEdge⟩
  rcases (M.edgeAtAtomOnSide_iff topAtom .top edge).mp htop with
    ⟨topPort, _, htopSide, htopEdge⟩
  have hbottomMem : bottomPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge bottomPort).mpr hbottomEdge
  have htopMem : topPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge topPort).mpr htopEdge
  cases hedge : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have hcard : (M.portsOfEdge edge).card = 1 :=
        hpath.nonemptyEndArity edge status hedge
      have hports : bottomPort = topPort :=
        (Finset.card_eq_one_iff_existsUnique.mp hcard).unique
          hbottomMem htopMem
      subst topPort
      simp [hbottomSide] at htopSide
  | emptyEnd =>
      have hempty : M.portsOfEdge edge = ∅ :=
        M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hedge
      rw [hempty] at hbottomMem
      simp at hbottomMem

/-- A literal edge is bottom-input at `parent` and top-output at `child`
exactly when it is the oriented bond witnessing `parent` over `child`.
The argument order is intentionally the paper's parent/child orientation. -/
theorem parentVia_iff_mem_definition73Incoming_outgoing
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (parent child : M.Atom) :
    M.ParentVia edge parent child ↔
      edge ∈ M.definition73IncomingEdgeSupport presentations parent ∧
        edge ∈ M.definition73OutgoingEdgeSupport presentations child := by
  constructor
  · intro hparent
    exact ⟨
      (M.mem_definition73IncomingEdgeSupport_iff
        presentations parent edge).mpr hparent.2.1,
      (M.mem_definition73OutgoingEdgeSupport_iff
        presentations child edge).mpr hparent.2.2⟩
  · rintro ⟨hincoming, houtgoing⟩
    have hbottom : M.EdgeAtAtomOnSide parent .bottom edge :=
      (M.mem_definition73IncomingEdgeSupport_iff
        presentations parent edge).mp hincoming
    have htop : M.EdgeAtAtomOnSide child .top edge :=
      (M.mem_definition73OutgoingEdgeSupport_iff
        presentations child edge).mp houtgoing
    exact ⟨hpath.definition73EdgeForm_eq_bond_of_bottom_top hbottom htop,
      hbottom, htop⟩

/-- The shared coordinates through which an output at `child` feeds an input
at `parent`. -/
def definition73ParentBondSupport
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (parent child : M.Atom) : Finset M.Edge :=
  M.definition73IncomingEdgeSupport presentations parent ∩
    M.definition73OutgoingEdgeSupport presentations child

@[simp]
theorem mem_definition73ParentBondSupport_iff_parentVia
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (parent child : M.Atom) (edge : M.Edge) :
    edge ∈ M.definition73ParentBondSupport presentations parent child ↔
      M.ParentVia edge parent child := by
  rw [definition73ParentBondSupport, Finset.mem_inter]
  exact (M.parentVia_iff_mem_definition73Incoming_outgoing
    hpath presentations edge parent child).symm

/-- A shared output/input coordinate forces the exact strict paper order:
the output atom is the child and therefore precedes the input atom. -/
theorem precedes_of_mem_definition73Incoming_outgoing
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {edge : M.Edge} {parent child : M.Atom}
    (hincoming :
      edge ∈ M.definition73IncomingEdgeSupport presentations parent)
    (houtgoing :
      edge ∈ M.definition73OutgoingEdgeSupport presentations child) :
    M.Precedes child parent := by
  exact M.precedes_of_parent ⟨edge,
    (M.parentVia_iff_mem_definition73Incoming_outgoing
      hpath presentations edge parent child).mpr ⟨hincoming, houtgoing⟩⟩

/-! ## Same-side supports of different atoms are disjoint -/

/-- Distinct atoms never read the same literal bottom-edge coordinate. -/
theorem disjoint_definition73IncomingEdgeSupport_of_ne
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {first second : M.Atom} (hne : first ≠ second) :
    Disjoint
      (M.definition73IncomingEdgeSupport presentations first)
      (M.definition73IncomingEdgeSupport presentations second) := by
  refine Finset.disjoint_left.mpr ?_
  intro edge hfirst hsecond
  apply hne
  exact hpath.eq_atom_of_edgeAtAtomOnSide
    ((M.mem_definition73IncomingEdgeSupport_iff
      presentations first edge).mp hfirst)
    ((M.mem_definition73IncomingEdgeSupport_iff
      presentations second edge).mp hsecond)

/-- Distinct atoms never write the same literal top-edge coordinate. -/
theorem disjoint_definition73OutgoingEdgeSupport_of_ne
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {first second : M.Atom} (hne : first ≠ second) :
    Disjoint
      (M.definition73OutgoingEdgeSupport presentations first)
      (M.definition73OutgoingEdgeSupport presentations second) := by
  refine Finset.disjoint_left.mpr ?_
  intro edge hfirst hsecond
  apply hne
  exact hpath.eq_atom_of_edgeAtAtomOnSide
    ((M.mem_definition73OutgoingEdgeSupport_iff
      presentations first edge).mp hfirst)
    ((M.mem_definition73OutgoingEdgeSupport_iff
      presentations second edge).mp hsecond)

namespace Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Literal all-edge phase and phase--time state updates -/

/-- Write one ordered output pair into the two literal top-edge coordinates.
This acts on the complete reader carrier and may therefore change a fixed-end
coordinate; fixed-fiber compatibility is a separate condition. -/
def updateOutgoingAllEdgePhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    Definition73AllEdgePhaseConfiguration d M :=
  Function.update
    (Function.update zEdges
      (M.portEdge presentation.topFirst) outgoing.1)
    (M.portEdge presentation.topSecond) outgoing.2

@[simp]
theorem updateOutgoingAllEdgePhase_apply_first {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    presentation.updateOutgoingAllEdgePhase zEdges outgoing
        (M.portEdge presentation.topFirst) = outgoing.1 := by
  simp [updateOutgoingAllEdgePhase, presentation.topEdge_ne hpath]

@[simp]
theorem updateOutgoingAllEdgePhase_apply_second {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    presentation.updateOutgoingAllEdgePhase zEdges outgoing
        (M.portEdge presentation.topSecond) = outgoing.2 := by
  simp [updateOutgoingAllEdgePhase]

/-- Every phase coordinate outside the exact two-edge output support is
unchanged by the literal update. -/
theorem updateOutgoingAllEdgePhase_apply_of_not_mem {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (edge : M.Edge) (hnot : edge ∉ presentation.outgoingEdgeSupport) :
    presentation.updateOutgoingAllEdgePhase zEdges outgoing edge =
      zEdges edge := by
  simp only [outgoingEdgeSupport, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hnot
  simp [updateOutgoingAllEdgePhase, hnot.1, hnot.2]

/-- The pair reader recovers exactly the pair just written. -/
@[simp]
theorem outgoingPhasePair_updateOutgoingAllEdgePhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    presentation.outgoingPhasePair
      (presentation.updateOutgoingAllEdgePhase zEdges outgoing) =
        outgoing := by
  apply Prod.ext
  · exact presentation.updateOutgoingAllEdgePhase_apply_first
      hpath zEdges outgoing
  · exact presentation.updateOutgoingAllEdgePhase_apply_second
      zEdges outgoing

/-- The two-edge all-edge phase update is jointly measurable in the previous
phase tuple and the requested output pair. -/
theorem measurable_updateOutgoingAllEdgePhase {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable
      (fun source : Definition73AllEdgePhaseConfiguration d M ×
          (PhasePoint d × PhasePoint d) ↦
        presentation.updateOutgoingAllEdgePhase source.1 source.2) := by
  unfold updateOutgoingAllEdgePhase
  fun_prop

/-- Write one local phase-before-time output into the complete literal state:
the phase pair goes to the two top edges and the time goes to this atom. -/
def updateAllEdgePhaseTimeState {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (presentation.updateOutgoingAllEdgePhase global.1 localOutput.1,
    Function.update global.2 atom localOutput.2)

@[simp]
theorem updateAllEdgePhaseTimeState_outgoingPhasePair {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    presentation.outgoingPhasePair
        (presentation.updateAllEdgePhaseTimeState global localOutput).1 =
      localOutput.1 := by
  exact presentation.outgoingPhasePair_updateOutgoingAllEdgePhase
    hpath global.1 localOutput.1

@[simp]
theorem updateAllEdgePhaseTimeState_time_self {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    (presentation.updateAllEdgePhaseTimeState global localOutput).2 atom =
      localOutput.2 := by
  simp [updateAllEdgePhaseTimeState]

/-- An unrelated phase coordinate is unchanged by the complete state update. -/
theorem updateAllEdgePhaseTimeState_phase_apply_of_not_mem {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    (edge : M.Edge) (hnot : edge ∉ presentation.outgoingEdgeSupport) :
    (presentation.updateAllEdgePhaseTimeState global localOutput).1 edge =
      global.1 edge := by
  exact presentation.updateOutgoingAllEdgePhase_apply_of_not_mem
    global.1 localOutput.1 edge hnot

/-- Every other atom's time coordinate is unchanged. -/
theorem updateAllEdgePhaseTimeState_time_of_ne {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    {other : M.Atom} (hne : other ≠ atom) :
    (presentation.updateAllEdgePhaseTimeState global localOutput).2 other =
      global.2 other := by
  simp [updateAllEdgePhaseTimeState, hne]

/-- The complete literal state update is jointly measurable in the previous
state and the local phase-before-time output. -/
theorem measurable_updateAllEdgePhaseTimeState {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M ×
          ((PhasePoint d × PhasePoint d) × ℝ) ↦
        presentation.updateAllEdgePhaseTimeState source.1 source.2) := by
  unfold updateAllEdgePhaseTimeState
  have hphase : Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M ×
          ((PhasePoint d × PhasePoint d) × ℝ) ↦
        presentation.updateOutgoingAllEdgePhase source.1.1 source.2.1) :=
    presentation.measurable_updateOutgoingAllEdgePhase.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))
  have htime : Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M ×
          ((PhasePoint d × PhasePoint d) × ℝ) ↦
        Function.update source.1.2 atom source.2.2) :=
    measurable_update'.comp
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
  exact hphase.prodMk htime

end Definition73AtomBranchPresentation

/-! ## Exact noninterference consequences -/

/-- Updating one atom's output leaves the output reader of every distinct
atom unchanged, including that other atom's time coordinate. -/
theorem definition73KernelOutputCoordinates_updateState_of_ne {d : ℕ}
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {writer reader : M.Atom} (hne : writer ≠ reader)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    (presentations reader).kernelOutputCoordinates
        ((presentations writer).updateAllEdgePhaseTimeState
          global localOutput) =
      (presentations reader).kernelOutputCoordinates global := by
  have hdisjoint := M.disjoint_definition73OutgoingEdgeSupport_of_ne
    hpath presentations hne
  have hnotFirst :
      M.portEdge (presentations reader).topFirst ∉
        (presentations writer).outgoingEdgeSupport := by
    intro hmem
    exact (Finset.disjoint_left.mp hdisjoint hmem)
      (by
        change M.portEdge (presentations reader).topFirst ∈
          (presentations reader).outgoingEdgeSupport
        simp [Definition73AtomBranchPresentation.outgoingEdgeSupport])
  have hnotSecond :
      M.portEdge (presentations reader).topSecond ∉
        (presentations writer).outgoingEdgeSupport := by
    intro hmem
    exact (Finset.disjoint_left.mp hdisjoint hmem)
      (by
        change M.portEdge (presentations reader).topSecond ∈
          (presentations reader).outgoingEdgeSupport
        simp [Definition73AtomBranchPresentation.outgoingEdgeSupport])
  apply Prod.ext
  · apply Prod.ext
    · exact (presentations writer).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
        global localOutput _ hnotFirst
    · exact (presentations writer).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
        global localOutput _ hnotSecond
  · exact (presentations writer).updateAllEdgePhaseTimeState_time_of_ne
      global localOutput hne.symm

/-- An atom's input reader is unchanged by another atom's output update when
the reader is not a direct parent of the writer.  The hypothesis is exact:
the preceding support theorem shows that any changed input coordinate would
itself witness that parent relation. -/
theorem definition73IncomingPhasePair_updateState_of_not_parent {d : ℕ}
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {writer reader : M.Atom} (hnotParent : ¬ M.Parent reader writer)
    (global : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ) :
    (presentations reader).incomingPhasePair
        ((presentations writer).updateAllEdgePhaseTimeState
          global localOutput).1 =
      (presentations reader).incomingPhasePair global.1 := by
  have hnotSupport : ∀ edge ∈
      M.definition73IncomingEdgeSupport presentations reader,
      edge ∉ (presentations writer).outgoingEdgeSupport := by
    intro edge hincoming houtgoing
    apply hnotParent
    exact ⟨edge,
      (M.parentVia_iff_mem_definition73Incoming_outgoing
        hpath presentations edge reader writer).mpr
          ⟨hincoming, houtgoing⟩⟩
  apply Prod.ext
  · exact (presentations writer).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
      global localOutput _
        (hnotSupport _ (by
          change M.portEdge (presentations reader).bottomFirst ∈
            (presentations reader).incomingEdgeSupport
          simp [Definition73AtomBranchPresentation.incomingEdgeSupport]))
  · exact (presentations writer).updateAllEdgePhaseTimeState_phase_apply_of_not_mem
      global localOutput _
        (hnotSupport _ (by
          change M.portEdge (presentations reader).bottomSecond ∈
            (presentations reader).incomingEdgeSupport
          simp [Definition73AtomBranchPresentation.incomingEdgeSupport]))

end RawIncidence

end

end Boltzmann.Molecule
