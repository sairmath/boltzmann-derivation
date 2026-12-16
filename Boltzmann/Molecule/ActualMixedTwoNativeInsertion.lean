module

public import Boltzmann.Molecule.ActualMixedFixedClockKernel
public import Boltzmann.Molecule.ActualMixedTwoClockSource
public import Boltzmann.Molecule.ActualMixedFixedPortPresentation
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters
public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.ActualComplementPartnerReadback

/-!
# The actual mixed-two fixed output: native coordinates and copied parameters

This is the source-facing portion of the mixed `{2}` insertion for the
co-singleton deletion cut.  In particular, the fixed tuple below is always
the Definition 8.12 tuple read from the *same* complete free output state.
Its entries cannot be inherited original fixed data when the source is full.

The independently defined `mixedFixedKernel` is evaluated at that literal
tuple and the complete original test is composed with the existing
`recoverOriginalCutPair`.  The kernel-to-clock conversion is pointwise at
every free state, including its zero-mass branch.  The last identification
of the two copied anchor coordinates with the deleted site's ordered
incoming pair, and of the recovered local update with the zero expansion,
is recorded in the handoff; it is not made a premise here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoNativeInsertion

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource ActualOneAtomMixedOFixedEvaluation
open ReviewerP814MixedFixedClockKernel OverlapClockKernel
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutFixedData
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualComplementPartnerReadback ActualDeletedFreeEdgeEquiv ActualDeletedFullSelection
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- Empty whole-cut edges always belong to the free output, so the actual
fixed output has no isolated empty spectator, even if the original molecule
does.  This is the condition required by the existing singleton bottom
chart, and follows from the allocation law rather than an extra hypothesis. -/
theorem fixed_output_no_empty (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf selection false).incidence.Edge) :
    (generalCutOutputData data wf selection false).incidence.edgeForm edge ≠ .emptyEnd := by
  intro empty
  have emptyWhole : (generalCutData data wf selection).incidence.edgeForm
      (generalCutOutputEdgeEquiv data wf selection false edge).val = .emptyEnd :=
    (generalCutOutputEdgeEquiv_edgeForm data wf selection false edge).trans empty
  have free := generalCutEdgeFree_of_emptyEnd data wf selection
    (generalCutOutputEdgeEquiv data wf selection false edge).val emptyWhole
  have fixed := generalCutOutputEdgeEquiv_allocation data wf selection false edge
  rw [decide_eq_true free] at fixed
  cases fixed

/-- The full original molecule has a unique fixed-end tuple.  This concrete
reader eliminates a spurious original-parameter input at the final source
identity while retaining the actual Definition 8.12 copied coordinates. -/
def full_original_fixed (data : MoleculeData) (full : data.IsFull) (d : ℕ) :
    Definition73FixedPhaseConfiguration d data.incidence :=
  fun edge => False.elim
    (((data.incidence.isFull_iff_no_fixedEnd).mp full edge.val)
      ((data.incidence.mem_fixedEndEdges edge.val).mp edge.property))

/-- For THIS actual fixed output, a whole `{2}` shape and its literal mixed
top/bottom fixed ports produce the true one-atom `O` presentation, complete
fixed carrier, and complete bottom carrier.  No canonical component model is
substituted for the general-cut output. -/
theorem exists_actual_mixed_two_family
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (schedule : (generalCutOutputData data wf selection false).incidence.Definition73AtomLinearization)
    (shape : (generalCutOutputData data wf selection false).incidence.PieceIsTwo
      Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData data wf selection false).incidence.Port)
    (upperSide : (generalCutOutputData data wf selection false).incidence.portSide upper = .top)
    (lowerSide : (generalCutOutputData data wf selection false).incidence.portSide lower = .bottom)
    (upperFixed : (generalCutOutputData data wf selection false).incidence.edgeForm
      ((generalCutOutputData data wf selection false).incidence.portEdge upper) =
        .nonemptyEnd .fixed)
    (lowerFixed : (generalCutOutputData data wf selection false).incidence.edgeForm
      ((generalCutOutputData data wf selection false).incidence.portEdge lower) =
        .nonemptyEnd .fixed) :
    let N := (generalCutOutputData data wf selection false).incidence
    ∃ one : N.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ presentations : N.Definition73AtomBranchPresentationFamily,
        N.atomKind atom = .O ∧
        (presentations atom).topPortAtSlot 0 = upper ∧
        (presentations atom).bottomPortAtSlot 1 = lower ∧
        (∀ edge : N.Edge, edge ∈ N.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : N.Edge, N.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) := by
  classical
  intro N
  let target := generalCutOutputData data wf selection false
  have targetWF : target.WellFormed :=
    generalCutOutputData_wellFormed data wf selection false
  obtain ⟨chosen, allAtoms, atChosen⟩ := shape
  have cardinal : Fintype.card N.Atom = 1 := by
    rw [← Finset.card_univ, allAtoms, Finset.card_singleton]
  have one : N.atomCount = 1 := by
    simpa only [Identity.card] using cardinal
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : N.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  have atAtom : N.PieceIsTwoAt Finset.univ Finset.univ atom := by
    simpa only [onlyAtom chosen] using atChosen
  have upperAtom : N.portAtom upper = atom := onlyAtom _
  have lowerAtom : N.portAtom lower = atom := onlyAtom _
  obtain ⟨hO, p, topRead, bottomRead, fixedShape⟩ :=
    ActualMixedFixedPortPresentation.exists_presentation_of_whole_two_mixed_fixed_ports
      N targetWF.linePathWellFormed targetWF.atomsHaveTwoTopPorts
      targetWF.atomsHaveTwoBottomPorts atom onlyAtom atAtom upper lower
      upperAtom lowerAtom upperSide lowerSide upperFixed lowerFixed
  let base : N.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty N
      targetWF.linePathWellFormed targetWF.atomsHaveTwoBottomPorts other).some
  let presentations : N.Definition73AtomBranchPresentationFamily :=
    Function.update base atom p
  have atPresentation : presentations atom = p := Function.update_self atom p base
  refine ⟨one, presentations, hO, ?_, ?_, ?_, ?_⟩
  · rw [atPresentation]
    exact topRead
  · rw [atPresentation]
    exact bottomRead
  · intro edge
    rw [atPresentation]
    exact fixedShape edge
  · intro edge
    exact OrientedTwoAtomCutCarriers.single_atom_bottom_shape
      targetWF.linePathWellFormed targetWF.parentAcyclic atom onlyAtom
      (fixed_output_no_empty data wf selection) (presentations atom) edge

/-- On a full original source, *every* fixed edge of the actual fixed output
is a new cut copy.  Its Definition 8.12 value is an actual star coordinate of
the same free output, for every original fixed tuple and complete outer
input.  The existential block is the literal affected-class/fixed-copy
identity returned by the established fixed-edge equivalence. -/
theorem anchored_fixed_output_edge_reads_free_anchor
    (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (selection : Finset data.incidence.Atom)
    (d : ℕ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (outer : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (edge : Definition73FixedEdge
      (generalCutOutputData data wf selection false).incidence) :
    ∃ (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
      (copy : AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass),
      generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection
          (generalCutOutputFixedEdge data wf selection false edge) =
            Sum.inr ⟨edgeClass, copy⟩ ∧
        generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed outer) edge =
          outer.1 (generalCutAnchorFreeStar data wf selection edgeClass) := by
  let wholeEdge := generalCutOutputFixedEdge data wf selection false edge
  cases named : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic
      selection wholeEdge with
  | inl inherited =>
      exact False.elim
        (((data.incidence.isFull_iff_no_fixedEnd).mp full inherited.val)
          ((data.incidence.mem_fixedEndEdges inherited.val).mp inherited.property))
  | inr block =>
      refine ⟨block.1, block.2, rfl, ?_⟩
      have decoded :
          (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).symm
              (Sum.inr block) = wholeEdge := by
        apply (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic
          selection).injective
        rw [Equiv.apply_symm_apply, named]
      change generalCutFixedPhaseFromFree data wf selection d originalFixed outer.1 wholeEdge = _
      rw [← decoded]
      exact generalCutFixedPhaseFromFree_new data wf selection d originalFixed outer.1
        block.1 block.2

/-- The original-full specialization has no freely supplied original fixed
tuple; its only remaining parameter is the actual complete free state. -/
theorem anchored_full_fixed_output_edge_reads_free_anchor
    (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (selection : Finset data.incidence.Atom)
    (d : ℕ)
    (outer : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (edge : Definition73FixedEdge
      (generalCutOutputData data wf selection false).incidence) :
    ∃ (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
      (copy : AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass),
      generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection
          (generalCutOutputFixedEdge data wf selection false edge) =
            Sum.inr ⟨edgeClass, copy⟩ ∧
        generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d
              (full_original_fixed data full d) outer) edge =
          outer.1 (generalCutAnchorFreeStar data wf selection edgeClass) :=
  anchored_fixed_output_edge_reads_free_anchor data wf full selection d
    (full_original_fixed data full d) outer edge

private theorem nonempty_replacement_old_preimage {source target : MoleculeData}
    (deletion : ODeletion source target) (edge : target.incidence.Edge)
    (nonempty : target.incidence.edgeForm edge ≠ .emptyEnd) :
    ∃ old : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge,
      deletedFullFreeEdgeEquiv deletion (Sum.inl old) = edge := by
  obtain ⟨coordinate, same⟩ := (deletedFullFreeEdgeEquiv deletion).surjective edge
  cases coordinate with
  | inl old => exact ⟨old, same⟩
  | inr extra =>
      have literal := deletedFullFreeEdgeEquiv_extra deletion extra
      have equal : extra.val = edge := literal.symm.trans same
      exact False.elim (nonempty (equal ▸ extra.property.2))

/-- A genuine original branch choice places the first deletion strand in
bottom slot zero.  Both nonempty replacements are then OLD edges of the
same actual free output, and the deleted site's ordered incoming pair reads
exactly those two old phases.  This is pointwise, including free states off
regular-contact support; no copied-parameter equality is posited. -/
theorem exists_site_incoming_old_pair {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
        Finset.univ Finset.univ) :
    let A := (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence
    ∃ (p : source.incidence.Definition73AtomBranchPresentation deletion.site.atom)
      (first second : A.Edge),
      source.incidence.portEdge p.bottomFirst = deletion.site.first.lower ∧
      source.incidence.portEdge p.bottomSecond = deletion.site.second.lower ∧
      deletedFullFreeEdgeEquiv deletion (Sum.inl first) = deletion.firstReplacement ∧
      deletedFullFreeEdgeEquiv deletion (Sum.inl second) = deletion.secondReplacement ∧
      ∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A),
        p.incomingPhasePair (zeroExpansion deletion
          (deletedWholeStateEquiv deletion d (state, fun _ => 0))).1 =
            (state.1 first, state.1 second) := by
  classical
  intro A
  let M := source.incidence
  obtain ⟨firstPort, firstAtom, firstSide, firstEdge⟩ :=
    (M.edgeAtAtomOnSide_iff _ _ _).mp deletion.site.first.serial.1
  obtain ⟨p, firstPortRead⟩ :=
    OriginalFixedPortPresentation.exists_presentation_at_port
      M deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.atomsHaveTwoBottomPorts deletion.site.atom
      firstPort .bottom firstAtom firstSide 0
  change p.bottomFirst = firstPort at firstPortRead
  have firstRead : M.portEdge p.bottomFirst = deletion.site.first.lower :=
    (congrArg M.portEdge firstPortRead).trans firstEdge
  have secondSide : M.portSide p.bottomSecond = .bottom :=
    ((M.mem_bottomPortsAt _ _).mp p.bottomSecond_mem).2
  have firstSideRead : M.portSide p.bottomFirst = .bottom :=
    ((M.mem_bottomPortsAt _ _).mp p.bottomFirst_mem).2
  have secondIncident : M.EdgeAtAtomOnSide deletion.site.atom .bottom
      (M.portEdge p.bottomSecond) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p.bottomSecond, ((M.mem_bottomPortsAt _ _).mp p.bottomSecond_mem).1,
        secondSide, rfl⟩
  have secondRead : M.portEdge p.bottomSecond = deletion.site.second.lower := by
    rcases (deletion.site.bottom_edges _).mp secondIncident with same | second
    · have edges : M.portEdge p.bottomFirst = M.portEdge p.bottomSecond :=
        firstRead.trans same.symm
      exact False.elim (p.bottomFirst_ne_second
        (deletion.sourceWellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
          edges firstSideRead secondSide))
    · exact second
  obtain ⟨firstNonempty, secondNonempty⟩ :=
    ReviewerP814MixedTwoNoExtra.replacement_not_empty deletion shape
  obtain ⟨first, firstOld⟩ :=
    nonempty_replacement_old_preimage deletion deletion.firstReplacement firstNonempty
  obtain ⟨second, secondOld⟩ :=
    nonempty_replacement_old_preimage deletion deletion.secondReplacement secondNonempty
  refine ⟨p, first, second, firstRead, secondRead, firstOld, secondOld, ?_⟩
  intro d state
  apply Prod.ext
  · change (deletedWholeStateEquiv deletion d (state, fun _ => 0)).1
      (deletion.edgeMap (M.portEdge p.bottomFirst)) = state.1 first
    have indexRead := (congrArg deletion.edgeMap firstRead).trans
      (deletion.edgeMap_first_lower.trans firstOld.symm)
    exact (congrArg (fun edge : target.incidence.Edge =>
      (deletedWholeStateEquiv deletion d (state, fun _ => 0)).1 edge) indexRead).trans
        (deletedWholeStateEquiv_phase deletion state (fun _ => 0) (Sum.inl first))
  · change (deletedWholeStateEquiv deletion d (state, fun _ => 0)).1
      (deletion.edgeMap (M.portEdge p.bottomSecond)) = state.1 second
    have indexRead := (congrArg deletion.edgeMap secondRead).trans
      (deletion.edgeMap_second_lower.trans secondOld.symm)
    exact (congrArg (fun edge : target.incidence.Edge =>
      (deletedWholeStateEquiv deletion d (state, fun _ => 0)).1 edge) indexRead).trans
        (deletedWholeStateEquiv_phase deletion state (fun _ => 0) (Sum.inl second))

/-- The native mixed fixed kernel at the *actual dependent cut parameter*
is the overlap-clock fiber, with the whole original observable recovered
from this same free/fixed output pair.  No fixed-volume restriction or
source equality is supplied. -/
theorem lintegral_actual_anchored_mixed_kernel_eq_clock
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (fixedSchedule : (generalCutOutputData data wf selection false).incidence.Definition73AtomLinearization)
    (fixedPresentations : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentationFamily)
    (one : (generalCutOutputData data wf selection false).incidence.atomCount = 1)
    (bottomShape : ∀ edge : (generalCutOutputData data wf selection false).incidence.Edge,
      (generalCutOutputData data wf selection false).incidence.IsBottomEnd edge ↔
        edge = (fixedPresentations (fixedSchedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (fixedPresentations (fixedSchedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge : (generalCutOutputData data wf selection false).incidence.Edge,
      edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges ↔
        edge = (fixedPresentations (fixedSchedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
        edge = (fixedPresentations (fixedSchedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (hO : (generalCutOutputData data wf selection false).incidence.atomKind
      (fixedSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let fixed := generalCutOutputFixedParameters data wf selection d false
      (generalCutAnchoredParameters data wf selection d originalFixed
        (definition73RestrictStarPhase d
          (generalCutOutputData data wf selection true).incidence freeState.1,
          freeState.2))
    let p := fixedPresentations (fixedSchedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))
    let chart := fixedPairChart d
      (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
      p fixedShape
    let seed := definition73BottomSeed
      ((bottomPairChart d
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        p bottomShape).symm (chart fixed))
    (∫⁻ fixedState, Q (recoverOriginalCutPair data wf selection d
        (freeState, fixedState))
      ∂mixedFixedKernel fixedSchedule
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        fixedPresentations one bottomShape fixedShape epsilon fixed) =
      ∫⁻ time, Q (recoverOriginalCutPair data wf selection d
        (freeState, p.updateAllEdgePhaseTimeState seed (chart fixed, time)))
        ∂overlapClockKernel d (epsilon, chart fixed) := by
  intro fixed p chart seed
  have htest : Measurable (fun fixedState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence =>
      Q (recoverOriginalCutPair data wf selection d (freeState, fixedState))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wf selection d).comp
      (measurable_const.prodMk measurable_id))
  have hupdate : Measurable (fun time : ℝ =>
      p.updateAllEdgePhaseTimeState seed (chart fixed, time)) :=
    p.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [mixedFixedKernel_eq_map_clock fixedSchedule
    (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
    fixedPresentations one bottomShape fixedShape hO epsilon fixed]
  exact lintegral_map htest hupdate

end
end Boltzmann.Molecule.ReviewerP814MixedTwoNativeInsertion
