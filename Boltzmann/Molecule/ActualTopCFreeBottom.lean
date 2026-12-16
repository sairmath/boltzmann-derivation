module

public import Boltzmann.Molecule.ActualTopCPostFirstLive
public import Boltzmann.Molecule.ActualNormalCFreeReadback

/-!
# Actual top-first cut-free bottom and complete raw readback

An actual free bottom is either an inherited original bottom off the two
first-site update lines, or a selected bottom bond port whose opposite
original top port is at the omitted site. This is the genuine cut phase
reader, not an assumed alignment with the post-first history. Original
empty lines occur in the inherited arm. The existing original affected-
bond diagonal is used only to read an affected port's original phase.
No source law, AE transfer, positivity or native-state identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFreeBottom

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutArity
open GeneralCutLinePath GeneralCutInheritedEnds GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open OriginalSelectedAdjacentPorts CanonicalSelectedCutPortFiber TerminalFixedLine
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCBottomAngular
open ActualNormalCFreeReadback ActualTopCShiftedSuffix ActualTopCChosenPair
open ActualTopCFreeRawSource ActualTopCFreeHistoryReadback ActualTopCPostFirstLive
open ActualTopCSourceAngular BackwardSpectatorReconstruction

noncomputable section

private theorem selected_original_edge_same_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (lower upper : M.Port)
    (lowerSide : M.portSide lower = .bottom) (upperSide : M.portSide upper = .top)
    (lowerSelected : M.portAtom lower ∈ selection) (upperSelected : M.portAtom upper ∈ selection)
    (same : M.portEdge lower = M.portEdge upper) :
    (generalCutIncidence path acyclic selection).portEdge lower =
      (generalCutIncidence path acyclic selection).portEdge upper := by
  let segment := M.maximalOvSegmentOf (M.portEdge lower)
  have lowerMember : M.portEdge lower ∈ segment.val := M.mem_maximalOvSegmentOf _
  have upperMember : M.portEdge upper ∈ segment.val := by
    rw [← same]
    exact lowerMember
  have adjacent := (original_opposite_ports_same_edge_iff_adjacent path acyclic
    segment lower upper lowerMember upperMember lowerSide upperSide).mp same
  apply (selected_port_fiber_iff path acyclic selection segment lower upper
    lowerMember upperMember lowerSide upperSide lowerSelected upperSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Whole" => MoleculeData.incidence (generalCutData source wf S)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- Exhaustive ACTUAL free-bottom geometry. A new bottom has a selected
bottom port and the SAME original bond's omitted top port, not an inherited end. -/
theorem free_bottom_cases
    (edge : (Whole).Edge) (bottom : (Whole).IsBottomEnd edge)
    (free : GeneralCutEdgeFree source wf S edge) :
    (∃ original : (M).BottomEnd,
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original).val = edge) ∨
    ∃ lower upper : (M).Port,
      (M).portSide lower = .bottom ∧ (M).portAtom lower ∈ S ∧
      (M).portSide upper = .top ∧ (M).portAtom upper = site ∧
      (M).edgeForm ((M).portEdge lower) = .bond ∧
      (M).portEdge upper = (M).portEdge lower ∧ (Whole).portEdge lower = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S).surjective edge
  · left
    have originalBottom : (M).IsBottomEnd untouched.val := by
      rw [(M).isBottomEnd_iff, (M).mem_endEdges]
      change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).IsBottomEnd
        (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
          (Sum.inl untouched)) at bottom
      rw [RawIncidence.isBottomEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at bottom
      exact bottom
    exact ⟨⟨untouched.val, originalBottom⟩, rfl⟩
  · right
    obtain ⟨endMember, empty | ⟨lower, member, lowerSide⟩⟩ :=
      ((Whole).isBottomEnd_iff _).mp bottom
    · exact False.elim ((generalCutRaw_affected_not_empty wf.linePathWellFormed
        wf.parentAcyclic S edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ lower).mp member
      have selected := (generalCutEdgeFree_iff_of_port source wf S _ lower incident).mp free
      obtain ⟨localPort, samePort, _⟩ :=
        (generalCutRaw_affected_fiber wf.linePathWellFormed wf.parentAcyclic S
          edgeClass localEdge lower).mp incident
      obtain ⟨bond, edgeRead⟩ := localPort.property
      have originalBond : (M).edgeForm ((M).portEdge lower) = .bond := by
        rw [← samePort, edgeRead]
        exact bond.val.property
      let actualBond : (M).BondEdge := ⟨(M).portEdge lower, originalBond⟩
      let upper := wf.linePathWellFormed.bondOrientation.portOnSide actualBond .top
      have upperSide : (M).portSide upper = .top :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide actualBond .top
      have upperEdge : (M).portEdge upper = (M).portEdge lower :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide actualBond .top
      change (M).portSide lower = .bottom at lowerSide
      have notSelected : (M).portAtom upper ∉ S := by
        intro upperSelected
        have upperIncident : (Whole).portEdge upper =
            generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
              (Sum.inr ⟨edgeClass, localEdge⟩) :=
          (selected_original_edge_same_cut wf.linePathWellFormed wf.parentAcyclic S
            lower upper lowerSide upperSide selected upperSelected upperEdge.symm).symm.trans incident
        have cutBond :=
          (generalCutData_wellFormed source wf S).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
            (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨lower, rfl, lowerSide, incident⟩)
            (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨upper, rfl, upperSide, upperIncident⟩)
        have forms := ((Whole).mem_endEdges _).mp endMember
        rw [cutBond] at forms
        simp only [reduceCtorEq, or_self] at forms
      have atSite : (M).portAtom upper = site := by
        by_contra different
        exact notSelected (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
      exact ⟨lower, upper, lowerSide, selected, upperSide, atSite,
        originalBond, upperEdge, incident⟩

private theorem first_frontier_update
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bound : 1 ≤ (M).atomCount) :
    schedule.definition73ScheduledFrontierEdges wf.linePathWellFormed presentations 1 bound =
      Function.update (Function.update
        (fun line => (wf.linePathWellFormed.lineEnds.bottomEndOf line).val)
        ((M).lineOfEdge ((M).portEdge (presentations site).bottomFirst))
        ((M).portEdge (presentations site).topFirst))
        ((M).lineOfEdge ((M).portEdge (presentations site).bottomSecond))
        ((M).portEdge (presentations site).topSecond) := by
  change Function.update (Function.update
    (fun line => (wf.linePathWellFormed.lineEnds.bottomEndOf line).val)
    ((M).lineOfEdge ((M).portEdge (presentations (schedule.atomAt
      (firstIndex source site schedule))).bottomFirst))
    ((M).portEdge (presentations (schedule.atomAt
      (firstIndex source site schedule))).topFirst))
    ((M).lineOfEdge ((M).portEdge (presentations (schedule.atomAt
      (firstIndex source site schedule))).bottomSecond))
    ((M).portEdge (presentations (schedule.atomAt
      (firstIndex source site schedule))).topSecond) = _
  rw [firstIndex_atom source site schedule first]

private theorem first_frontier_topPort
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bound : 1 ≤ (M).atomCount) (port : (M).Port)
    (member : port ∈ (M).topPortsAt site) :
    schedule.definition73ScheduledFrontierEdges wf.linePathWellFormed presentations 1 bound
      ((M).lineOfEdge ((M).portEdge port)) = (M).portEdge port := by
  let p := presentations site
  let pair : (M).BottomPortPair site :=
    ⟨p.bottomFirst, p.bottomSecond, p.bottomFirst_ne_second, p.bottomPortsAt_eq_pair⟩
  have different := pair.lineOfPortEdge_ne wf.linePathWellFormed
  rw [first_frontier_update source wf site schedule first presentations bound]
  rcases p.top_exhaustive port member with equal | equal
  · rw [equal, ← p.first_serial.2.2, Function.update_of_ne different, Function.update_self]
  · rw [equal, ← p.second_serial.2.2, Function.update_self]

private theorem inherited_free_bottom_not_first_owner
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (original : (M).BottomEnd)
    (free : GeneralCutEdgeFree source wf S
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original).val)
    (port : (M).Port) (member : port ∈ (M).bottomPortsAt site) :
    (M).lineOfEdge original.val ≠ (M).lineOfEdge ((M).portEdge port) := by
  intro same
  have before := schedule.definition73ScheduledFrontierEdges_bottomPort wf.linePathWellFormed
    presentations (firstIndex source site schedule) port
    (by simpa only [firstIndex_atom source site schedule first] using member)
  change (wf.linePathWellFormed.lineEnds.bottomEndOf
    ((M).lineOfEdge ((M).portEdge port))).val = (M).portEdge port at before
  have edgeRead : (M).portEdge port = original.val := by
    rw [← before, ← same, wf.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge]
  have incident : (Whole).portEdge port =
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original).val :=
    (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic S
      ⟨original.val, (((M).isBottomEnd_iff original.val).mp original.property).1⟩ port).mpr edgeRead
  have selected := (generalCutEdgeFree_iff_of_port source wf S _ port incident).mp free
  rw [(((M).mem_bottomPortsAt site port).mp member).1] at selected
  exact Finset.notMem_erase site Finset.univ selected

/-- The genuine actual free-bottom phase is the SAME original first
frontier phase. The old-line projection is not replaced by a chosen bijection. -/
theorem free_output_bottom_frontier
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bound : 1 ≤ (M).atomCount) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (M))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1)
    (line : (Free).Line) :
    (actualFreeReader source wf site state).1 ((freePath).lineEnds.bottomEndOf line).val =
      state.1 (schedule.definition73ScheduledFrontierEdges wf.linePathWellFormed presentations
        1 bound (outputOldLine source wf S true line)) := by
  let restriction := generalCutOutputRealization source wf S true
  let bottom := (freePath).lineEnds.bottomEndOf line
  let retained := restriction.bottomEndEquiv.symm bottom
  have edgeDecode : (restriction.edgeEquiv.symm bottom.val).val = retained.val.val := by
    have mapped := restriction.bottomEndEquiv_edge retained
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  have free : GeneralCutEdgeFree source wf S retained.val.val :=
    of_decide_eq_true ((generalCutOutput_component_mem_iff source wf S
      true retained.val.val).mp retained.property)
  have owner : outputOldLine source wf S true line =
      (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).lineOfEdge retained.val.val := by
    have read := outputOldLine_lineOfEdge source wf S true bottom.val
    rw [edgeDecode] at read
    simpa only [bottom, RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using read
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
    (restriction.edgeEquiv.symm bottom.val).val = _
  rw [edgeDecode]
  rcases free_bottom_cases source wf site retained.val.val retained.val.property free with
    ⟨original, inherited⟩ | ⟨lower, upper, _, _, upperSide, atSite, _, same, incident⟩
  · have inheritedFree : GeneralCutEdgeFree source wf S
        (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original).val :=
      inherited.symm ▸ free
    have oldOwner : outputOldLine source wf S true line = (M).lineOfEdge original.val := by
      rw [owner, ← inherited]
      exact generalCutRaw_untouched_lineOfEdge wf.linePathWellFormed wf.parentAcyclic S
        (generalCutEndUntouched wf.linePathWellFormed S
          ⟨original.val, (((M).isBottomEnd_iff _).mp original.property).1⟩)
    have notFirst := inherited_free_bottom_not_first_owner source wf site schedule first
      presentations original inheritedFree _ (presentations site).bottomFirst_mem
    have notSecond := inherited_free_bottom_not_first_owner source wf site schedule first
      presentations original inheritedFree _ (presentations site).bottomSecond_mem
    rw [oldOwner, first_frontier_update source wf site schedule first presentations bound,
      Function.update_of_ne notSecond, Function.update_of_ne notFirst,
      wf.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge, ← inherited]
    exact generalCutPhaseReader_named_untouched wf.linePathWellFormed wf.parentAcyclic S d state.1
      (generalCutEndUntouched wf.linePathWellFormed S
        ⟨original.val, (((M).isBottomEnd_iff _).mp original.property).1⟩)
  · have oldOwner : outputOldLine source wf S true line =
        (M).lineOfEdge ((M).portEdge upper) := by
      rw [owner, ← incident]
      exact (generalCutRaw_port_oldLine wf.linePathWellFormed wf.parentAcyclic S lower).trans
        (congrArg (M).lineOfEdge same.symm)
    rw [oldOwner, first_frontier_topPort source wf site schedule first presentations bound upper
      (((M).mem_topPortsAt site upper).mpr ⟨atSite, upperSide⟩), ← incident]
    change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
      ((generalCutIncidence wf.linePathWellFormed wf.parentAcyclic S).portEdge lower) =
        state.1 ((M).portEdge upper)
    exact (generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic S d state.1
      diagonal lower).trans (congrArg state.1 same.symm)

private theorem bottom_line_evaluate {N : RawIncidence} (ends : N.LineEndWellFormed)
    {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d N) (line : N.Line) :
    definition73BottomEndToLinePhaseMeasurableEquiv ends d bottom line =
      bottom (ends.bottomEndOf line) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : N.Line => PhasePoint d) ends.lineEquivBottomEnd.symm bottom
    (ends.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at read
  exact read

/-- Actual cut-free bottom of the complete original restoration equals
the derived post-first free initial bottom, with the existing diagonal explicit. -/
theorem actualFreeReader_restoreRaw_bottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (restoreRaw source wf site schedule first presentations earlier raw).1) :
    definition73BottomEndPhaseRestriction
        (actualFreeReader source wf site
          (restoreRaw source wf site schedule first presentations earlier raw)).1 =
      freeInitialBottom source wf site full kind shape schedule presentations earlier := by
  let state := restoreRaw source wf site schedule first presentations earlier raw
  let bound : 1 ≤ (M).atomCount := by have := (schedule.indexOf site).isLt; omega
  let chart := definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
    (d := d)
  have live := schedule.definition73GrowingLivePhaseReader_prefixProjection
    wf.linePathWellFormed presentations 1 bound (chart state)
  rw [chart.symm_apply_apply] at live
  have firstPrefix := restoreRaw_firstPrefix source wf site schedule first presentations earlier raw
  change schedule.definition73GrowingHistoryPrefixProjection bound (chart state) = earlier at firstPrefix
  rw [firstPrefix] at live
  apply (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).injective
  change _ = definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
    ((definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm
      (LiveLineRestriction.lineRestrict (freeLineEmbedding source wf site full kind shape)
        (postFirstLive source wf site schedule presentations earlier)))
  rw [MeasurableEquiv.apply_symm_apply]
  funext line
  rw [bottom_line_evaluate]
  change (actualFreeReader source wf site state).1 ((freePath).lineEnds.bottomEndOf line).val =
    postFirstLive source wf site schedule presentations earlier
      (outputOldLine source wf S true line)
  exact (free_output_bottom_frontier source wf site schedule first presentations bound
    state diagonal line).trans (congrFun live (outputOldLine source wf S true line)).symm

/-- At the genuine first-history decoder, the ACTUAL cut-free bottom
is exactly the supplied raw free bottom. No reader equation is a premise. -/
theorem actualFreeReader_pairRestore_bottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (pairRestore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) raw phase output).1) :
    definition73BottomEndPhaseRestriction
        (actualFreeReader source wf site
          (pairRestore source wf site full kind shape schedule first
            (chosenPresentations source wf site full kind shape presentations) raw phase output)).1 =
      definition73BottomEndPhaseRestriction raw.1 := by
  exact (actualFreeReader_restoreRaw_bottom source wf site full kind shape schedule first
    (chosenPresentations source wf site full kind shape presentations)
    (firstHistory source wf site full kind shape (definition73BottomEndPhaseRestriction raw.1)
      phase output) raw diagonal).trans
      (freeInitialBottom_firstHistory source wf site full kind shape schedule first presentations
        (definition73BottomEndPhaseRestriction raw.1) phase output)

/-- Combining the proved actual bottoms with C2284's retained full
outputs/clocks identifies the COMPLETE actual cut-free raw state. -/
theorem actualFreeReader_pairRestore_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (pairRestore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) raw phase output).1) :
    actualFreeReader source wf site
        (pairRestore source wf site full kind shape schedule first
          (chosenPresentations source wf site full kind shape presentations) raw phase output) = raw := by
  let P := chosenPresentations source wf site full kind shape presentations
  let state := pairRestore source wf site full kind shape schedule first P raw phase output
  apply (definition73AtomOutputHistoryMeasurableEquiv freePath
    (freePresentations source wf site P) (d := d)).injective
  apply Prod.ext
  · exact actualFreeReader_pairRestore_bottom source wf site full kind shape schedule first
      presentations raw phase output diagonal
  · funext atom
    exact (actualFreeReader_outputCoordinates source wf site P state diagonal atom).trans
      (restoreRaw_retainedOutput source wf site schedule first P
        (firstHistory source wf site full kind shape (definition73BottomEndPhaseRestriction raw.1)
          phase output) raw atom)

/-- The actual angular restoration has the supplied complete raw free
reader on the SAME original bond diagonal, with genuine C output and time. -/
theorem actualFreeReader_restore_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free))
    (theta : ActualNormalThreeAngularChart.AngularVariables d)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (ActualTopCSourceAngular.restore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) epsilon raw theta).1) :
    actualFreeReader source wf site
        (ActualTopCSourceAngular.restore source wf site full kind shape schedule first
          (chosenPresentations source wf site full kind shape presentations) epsilon raw theta) = raw := by
  exact actualFreeReader_pairRestore_of_diagonal source wf site full kind shape schedule first
    presentations raw _ _ diagonal

end

end Boltzmann.Molecule.ActualTopCFreeBottom
