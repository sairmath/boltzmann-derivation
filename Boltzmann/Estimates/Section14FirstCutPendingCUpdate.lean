module

public import Boltzmann.Estimates.Section14FirstCutFrozenOwners
public import Boltzmann.Estimates.Section14FirstCutOverlapKernel

/-!
# Actual C updates preserve the still-pending copied O inputs

A pending frozen O owner decodes to its literal original internal port.
A nonselected C sharing that owner would have rank below the O, whereas
this backward recursion is currently above it. Thus neither ordered C
update touches the remaining pins. This is the concrete invariant step
needed by the SAME physical14.28 backward source comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutPendingCUpdate

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutAnchors OriginalPortBridge
open GeneralCutFixedData MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFixedLine TerminalFixedLineEmbedding
open Section14FirstCutFrozenOwners Section14FirstCutPendingRank Section14FirstCutOverlapKernel
open Section14FirstCutInternalBottom ActualInternalCopyRoute BackwardPrefixSuccessor

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

private def originalIndex (index : Fin (Fixed).atomCount) : Fin data.incidence.atomCount :=
  ⟨index.val, by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have bound := index.isLt
    omega⟩

include fixedAreTop selectedC

omit fixedAreTop in
private theorem pending_internal_owner_avoids_C
    (current pending : Fin (Fixed).atomCount) (before : pending.val < current.val)
    (currentPort : data.incidence.Port)
    (currentAtom : data.incidence.portAtom currentPort =
      schedule.atomAt (originalIndex data wf schedule last hlast current))
    (collision : data.incidence.atomKind (data.incidence.portAtom currentPort) = .C)
    (port : (Fixed).Port)
    (pendingMem : port ∈ (Fixed).bottomPortsAt ((fixedSchedule).atomAt pending))
    (line : (Fixed).Line) (owner : (Fixed).lineOfEdge ((Fixed).portEdge port) = line)
    (member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges)
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass))
    (copyRead : internalFixedCopy data wf selection entry =
      generalCutOutputFixedEdge data wf selection false
        ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩) :
    outputOldLine data wf selection false line ≠
      data.incidence.lineOfEdge (data.incidence.portEdge currentPort) := by
  let r := generalCutOutputRealization data wf selection false
  let oldPort := r.portEquiv.symm port
  have side := ((Fixed).mem_bottomPortsAt _ port).mp pendingMem |>.2
  have originalPort := actual_internal_bottom_owner_original_port data wf schedule last
    ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩
    ((fixedPath).lineEnds.bottomEndOf line).property entry copyRead port side
    (owner.trans ((fixedPath).lineEnds.lineOfEdge_bottomEndOf line).symm)
  have oldAtom : data.incidence.portAtom oldPort.val =
      (generalCutOutputAtomEquiv data wf selection false ((fixedSchedule).atomAt pending)).val := by
    have mappedAtom := r.portAtom_map oldPort
    rw [Equiv.apply_symm_apply] at mappedAtom
    have atomEq : oldPort.atom = r.atomEquiv.symm ((fixedSchedule).atomAt pending) := by
      apply r.atomEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact mappedAtom.symm.trans (((Fixed).mem_bottomPortsAt _ _).mp pendingMem).1
    exact congrArg Subtype.val atomEq
  have pendingOriginal := terminalFixedSchedule_originalAtom data wf schedule last hlast pending
  have oldAtomRead := oldAtom.trans pendingOriginal
  rw [originalPort] at oldAtomRead
  have ports := internal_pair_original_ports data wf selection entry.1 entry.2
  have overlapAtom : data.incidence.portAtom
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp entry.1.val)
        (Incidence.topPort entry.2.val entry.2.property.1)).val =
        schedule.atomAt (originalIndex data wf schedule last hlast pending) :=
    ports.2.2.2.2.2.1.trans oldAtomRead
  have projection : outputOldLine data wf selection false line =
      data.incidence.lineOfEdge (data.incidence.portEdge
        (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp entry.1.val)
          (Incidence.bottomPort entry.2.val entry.2.property.2.1)).val) := by
    rw [← owner, outputOldLine_port, originalPort]
  have notSelected : data.incidence.portAtom currentPort ≠ schedule.atomAt last := by
    intro equal
    have indexEq := schedule.atomAt.injective (currentAtom.symm.trans equal)
    have size := terminalFixed_atomCount data wf schedule last hlast
    have bounded := current.isLt
    have vals := congrArg Fin.val indexEq
    change current.val = last.val at vals
    omega
  intro sameLine
  have rank := original_collision_rank_before_internal_O data wf schedule last hlast selectedC entry
    currentPort collision notSelected (sameLine.symm.trans projection)
  rw [currentAtom, overlapAtom, schedule.indexOf_atomAt, schedule.indexOf_atomAt] at rank
  change current.val < pending.val at rank
  omega

omit fixedAreTop in
private theorem pending_frozen_owner_avoids_C_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (current pending : Fin (Fixed).atomCount) (before : pending.val < current.val)
    (currentPort : data.incidence.Port)
    (currentAtom : data.incidence.portAtom currentPort =
      schedule.atomAt (originalIndex data wf schedule last hlast current))
    (collision : data.incidence.atomKind (data.incidence.portAtom currentPort) = .C)
    (port : (Fixed).Port)
    (pendingMem : port ∈ (Fixed).bottomPortsAt ((fixedSchedule).atomAt pending))
    (line : (Fixed).Line) (owner : (Fixed).lineOfEdge ((Fixed).portEdge port) = line)
    (member : ((fixedPath).lineEnds.bottomEndOf line).val ∈ (Fixed).fixedEndEdges) :
    outputOldLine data wf selection false line ≠
      data.incidence.lineOfEdge (data.incidence.portEdge currentPort) := by
  let edge : Definition73FixedEdge Fixed := ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩
  let r := generalCutOutputRealization data wf selection false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, ((fixedPath).lineEnds.bottomEndOf line).property⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [Equiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (generalCutData data wf selection).incidence.IsBottomEnd
      (generalCutOutputFixedEdge data wf selection false edge).val := by
    change (generalCutData data wf selection).incidence.IsBottomEnd (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  rcases first_cut_fixed_bottom_inherited_or_internal data wf schedule last hlast
      (generalCutOutputFixedEdge data wf selection false edge) wholeBottom with
    inherited | internal
  · obtain ⟨original, originalBottom, tag⟩ := inherited
    have named := congrArg (generalCutFixedEdgeEquiv hp ha selection).symm tag
    rw [Equiv.symm_apply_apply] at named
    have literal := (congrArg Subtype.val named).trans
      (generalCutFixedEdgeEquiv_symm_original_val hp ha selection original)
    change (r.edgeEquiv.symm edge.val).val = _ at literal
    have endOwner : outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val) =
        data.incidence.lineOfEdge original.val := by
      rw [outputOldLine_lineOfEdge]
      change (generalCutRaw hp ha selection).lineOfEdge (r.edgeEquiv.symm edge.val).val = _
      rw [literal]
      exact generalCutRaw_untouched_lineOfEdge hp ha selection
        (originalFixedUntouched hp selection original)
    have lineOwner : outputOldLine data wf selection false line =
        data.incidence.lineOfEdge original.val :=
      (congrArg (outputOldLine data wf selection false)
        ((fixedPath).lineEnds.lineOfEdge_bottomEndOf line).symm).trans endOwner
    rw [lineOwner]
    exact (inheritedFrozen original originalBottom currentPort collision).symm
  · obtain ⟨entry, copyRead⟩ := internal
    exact pending_internal_owner_avoids_C data wf schedule last hlast selectedC
      current pending before currentPort currentAtom collision port pendingMem line owner member entry copyRead

variable {d : ℕ}

omit fixedAreTop in
/-- EACH ordered C output preserves exactly the still-pending O pins.
Only lower pending indices survive this reverse recursion step. -/
theorem first_cut_pending_pins_C_two_update_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (collision : (Fixed).atomKind ((fixedSchedule).atomAt index) = .C)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live)
    (a b : PhasePoint d) :
    let owners := actualBottomOwnerPair schedule presentations
      (originalIndex data wf schedule last hlast index)
    PendingOverlapPins data wf schedule last presentations index.val fixed
      (Function.update (Function.update live owners.1 a) owners.2 b) := by
  dsimp only
  let originalAtom := schedule.atomAt (originalIndex data wf schedule last hlast index)
  let p := presentations originalAtom
  have originalC : data.incidence.atomKind originalAtom = .C := by
    have kind := generalCutOutput_atomKind data wf selection false ((fixedSchedule).atomAt index)
    rw [terminalFixedSchedule_originalAtom data wf schedule last hlast] at kind
    exact kind.symm.trans collision
  have firstAtom := (data.incidence.mem_bottomPortsAt originalAtom p.bottomFirst).mp p.bottomFirst_mem |>.1
  have secondAtom := (data.incidence.mem_bottomPortsAt originalAtom p.bottomSecond).mp p.bottomSecond_mem |>.1
  have firstC : data.incidence.atomKind (data.incidence.portAtom p.bottomFirst) = .C :=
    (congrArg data.incidence.atomKind firstAtom).trans originalC
  have secondC : data.incidence.atomKind (data.incidence.portAtom p.bottomSecond) = .C :=
    (congrArg data.incidence.atomKind secondAtom).trans originalC
  intro pending before overlap line owner member
  have pin := pins pending (by omega) overlap line owner member
  let pendingP := fixedP presentations ((fixedSchedule).atomAt pending)
  have avoid : ∀ currentPort : data.incidence.Port,
      data.incidence.portAtom currentPort = originalAtom →
      data.incidence.atomKind (data.incidence.portAtom currentPort) = .C →
      outputOldLine data wf selection false line ≠
        data.incidence.lineOfEdge (data.incidence.portEdge currentPort) := by
    intro currentPort atom kind
    rcases owner with first | second
    · exact pending_frozen_owner_avoids_C_of_inherited data wf schedule last hlast selectedC inheritedFrozen
        index pending before currentPort atom kind pendingP.bottomFirst pendingP.bottomFirst_mem line first.symm member
    · exact pending_frozen_owner_avoids_C_of_inherited data wf schedule last hlast selectedC inheritedFrozen
        index pending before currentPort atom kind pendingP.bottomSecond pendingP.bottomSecond_mem line second.symm member
  have avoidFirst := avoid p.bottomFirst firstAtom firstC
  have avoidSecond := avoid p.bottomSecond secondAtom secondC
  change fixed ⟨((fixedPath).lineEnds.bottomEndOf line).val, member⟩ =
    Function.update (Function.update live
      (data.incidence.lineOfEdge (data.incidence.portEdge p.bottomFirst)) a)
      (data.incidence.lineOfEdge (data.incidence.portEdge p.bottomSecond)) b
      (outputOldLine data wf selection false line)
  rw [Function.update_of_ne avoidSecond, Function.update_of_ne avoidFirst]
  exact pin

/-- EACH ordered C output preserves exactly the still-pending O pins.
Only lower pending indices survive this reverse recursion step. -/
theorem first_cut_pending_pins_C_two_update
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (Fixed).atomCount)
    (collision : (Fixed).atomKind ((fixedSchedule).atomAt index) = .C)
    (fixed : Definition73FixedPhaseConfiguration d (Fixed))
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pins : PendingOverlapPins data wf schedule last presentations (index.val + 1) fixed live)
    (a b : PhasePoint d) :
    let owners := actualBottomOwnerPair schedule presentations
      (originalIndex data wf schedule last hlast index)
    PendingOverlapPins data wf schedule last presentations index.val fixed
      (Function.update (Function.update live owners.1 a) owners.2 b) := by
  apply first_cut_pending_pins_C_two_update_of_inherited data wf schedule last hlast selectedC
    _ presentations index collision fixed live pins a b
  intro original originalBottom _originalPort _collision
  have originalTop := fixedAreTop original.val original.property
  exact False.elim (data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wf.linePathWellFormed.nonemptyEndArity
    (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp)
    ⟨originalBottom, originalTop⟩)

end
end Boltzmann.Molecule.Section14FirstCutPendingCUpdate
