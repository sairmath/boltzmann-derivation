module

public import Boltzmann.Molecule.ActualCreatedClassSplit
public import Boltzmann.Molecule.ActualTerminalRootGrouping

/-!
# Actual deep copied boundaries read their SAME original class root

For every specified creation event anywhere in the actual tree, construct
its actual original split class and canonical bond. Prove the owner is
strictly earlier and identify its fixed parameter with that SAME native root
on the independently normalized original source. Any terminal native bond
in the fixed end's class then reads that very boundary. This is the concrete
anchor input to the canonical chain/copy factor identification in (9.64),
not a source law inferred merely from contact support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeepCopiedClassRoot

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualCreatedEventOrigin ActualCreatedClassSplit ActualTerminalOriginalForms
open ActualTerminalClassReflection ActualTerminalAllEdgeOrigin ActualTerminalAtomPartition
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalClassStarSource ActualTerminalRootGrouping ActualTerminalOwnedChain
open RawIncidence.OvSegment AffectedSegmentPorts

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (event : CreatedEvent tree)

/-- The specified earlier STAR is this canonical ORIGINAL bond, even
when its actual terminal form has become a nonempty free end. -/
def createdOriginalBond : OriginalBond
    (canonicalOriginalSegment wf.linePathWellFormed (createdOriginalClass tree event).val) := by
  let bond : data.incidence.BondEdge :=
    ⟨(terminalStarSigmaEquiv tree (createdStarLocation tree event)).val,
      createdEvent_original_bond tree event⟩
  refine ⟨bond, (mem_bondsInSegment _ bond).mpr ?_⟩
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact data.incidence.mem_maximalOvSegmentOf bond.val

theorem createdOriginalBond_starBlock :
    starBlockEquiv tree (Sum.inr ⟨createdOriginalClass tree event,
      createdOriginalBond tree event⟩) =
      terminalStarSigmaEquiv tree (createdStarLocation tree event) :=
  Subtype.ext rfl

theorem createdOriginalBond_terminal :
    bondTerminal tree (createdOriginalClass tree event).val (createdOriginalBond tree event) =
      (createdStarLocation tree event).1 := by
  change ((terminalStarSigmaEquiv tree).symm
    (starBlockEquiv tree (Sum.inr ⟨createdOriginalClass tree event,
      createdOriginalBond tree event⟩))).1 = _
  rw [createdOriginalBond_starBlock, Equiv.symm_apply_apply]

/-- The class root is genuinely earlier than its specified copied boundary,
including every nested free/fixed context. -/
theorem createdOriginalClass_owner_before :
    terminalEquivFin tree (classOwner tree (createdOriginalClass tree event)) <
      terminalEquivFin tree (createdFixedLocation tree event).1 := by
  have weak := owner_le_of_mem tree (createdOriginalClass tree event).val
    (splitClass_bondCount_positive tree (createdOriginalClass tree event))
    (createdStarLocation tree event).1 (createdOriginalBond tree event)
    ((mem_terminalBonds tree _ _ _).mpr (createdOriginalBond_terminal tree event))
  exact lt_of_le_of_lt weak (createdEvent_earlier tree event).1

/-- Pointwise on the independently normalized original source, retaining
ALL original fixed parameters and SAME complete signed-clock tuple. -/
theorem createdFixed_eq_originalClassRoot (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    terminalFixedParameters tree d fixed
      (terminalMeasurableEquiv tree d
        (starReader tree d (groupedBlockReader tree d grouped), times))
      (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 =
      grouped.2 (classOwner tree (createdOriginalClass tree event))
        ⟨createdOriginalClass tree event, rfl⟩ := by
  rw [(createdEvent_earlier tree event).2.2, terminalMeasurableEquiv_phase,
    ← createdOriginalBond_starBlock]
  simp only [starReader_block]
  rfl

/-- A native terminal bond in the copied end's class is a bond of that
SAME canonical original class. This is not a bijection of all bonds. -/
def terminalBondInCreatedClass
    (bond : (terminalData tree (createdFixedLocation tree event).1).incidence.BondEdge)
    (same : (terminalData tree (createdFixedLocation tree event).1).incidence.SameMaximalOvSegment
      bond.val (createdFixedLocation tree event).2.val) :
    OriginalBond
      (canonicalOriginalSegment wf.linePathWellFormed (createdOriginalClass tree event).val) := by
  let original := terminalOriginalEdge tree (createdFixedLocation tree event).1 bond.val
  have form : data.incidence.edgeForm original = .bond := by
    rcases terminalOriginalEdge_form_or_bond tree (createdFixedLocation tree event).1 bond.val
      with retained | originalBond
    · exact retained.trans bond.property
    · exact originalBond
  let originalBond : data.incidence.BondEdge := ⟨original, form⟩
  refine ⟨originalBond, (mem_bondsInSegment _ originalBond).mpr ?_⟩
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  have originalSame := terminalOriginalEdge_sameClass tree
    (createdFixedLocation tree event).1 bond.val (createdFixedLocation tree event).2.val same
  rw [createdEvent_originalEdge] at originalSame
  change original ∈ data.incidence.maximalOvSegmentEdges
    (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val
  rw [← (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mpr originalSame]
  exact data.incidence.mem_maximalOvSegmentOf original

/-- Concrete anchor compatibility consumed by the terminal native copy
factor: the native bond equals THIS actual fixed boundary on the SAME root
source. No alignment premise and no ambient-to-singular AE restriction. -/
theorem terminal_nativeBond_eq_createdFixed
    (bond : (terminalData tree (createdFixedLocation tree event).1).incidence.BondEdge)
    (same : (terminalData tree (createdFixedLocation tree event).1).incidence.SameMaximalOvSegment
      bond.val (createdFixedLocation tree event).2.val)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    (terminalState tree d fixed
      (starReader tree d (groupedBlockReader tree d grouped), times)
      (createdFixedLocation tree event).1).1 bond.val =
      terminalFixedParameters tree d fixed
        (terminalMeasurableEquiv tree d
          (starReader tree d (groupedBlockReader tree d grouped), times))
        (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
  rw [terminalState_phase_eq_original, createdFixed_eq_originalClassRoot]
  exact allEdgeReader_grouped_bond tree d fixed grouped
    (createdOriginalClass tree event) (terminalBondInCreatedClass tree event bond same)

end

end Boltzmann.Molecule.ActualDeepCopiedClassRoot
