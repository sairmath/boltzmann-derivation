module

public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion
public import Boltzmann.Molecule.ActualTerminalPresentationLift
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.ActualMixedTwoFreeReadback
public import Boltzmann.Molecule.ActualODeletionReducedSource

/-!
# Actual mixed-two copied-anchor and presentation readback

The fixed child presentation is chosen first from its actual mixed ports.
It is then lifted through the actual component restriction and the same-port
original-to-cut map.  This removes an alignment premise from the future
mixed-two insertion.  At a complete free state matching the original-cut
reader, the Definition 8.12 fixed tuple is exactly the fixed restriction of
the original phase reader.  In the final source use, that free-state match
is supplied almost everywhere by the actual free-source readback, not by an
ambient fixed-volume trace.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoAnchorReadback

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.Definition73AtomBranchPresentation
open ReviewerP814MixedTwoNativeInsertion
open ReviewerP814MixedTwoFreeReadback
open ActualOneAtomMixedOFixedSource
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualODeletionRetainedContact ActualODeletionReducedSource
open RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

private theorem presentation_eq_of_direct
    {M : RawIncidence} {atom : M.Atom}
    {first second : M.Definition73AtomBranchPresentation atom}
    (direct : Direct first second) : first = second := by
  cases first
  cases second
  simp_all [Direct]

private theorem component_target_source
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    {atom : target.incidence.Atom}
    (p : target.incidence.Definition73AtomBranchPresentation atom) :
    restriction.targetAtomBranchPresentation (restriction.sourceAtomBranchPresentation p) = p := by
  apply presentation_eq_of_direct
  have direct := restriction.targetAtomBranchPresentation_source_direct
    (restriction.sourceAtomBranchPresentation p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.1
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.2.1
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.2.2.1
  · apply restriction.portEquiv.symm.injective
    apply Subtype.ext
    exact direct.2.2.2

private def originalFromWhole
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) {atom : M.Atom}
    (p : (generalCutIncidence path acyclic selection).Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomFirst
  bottomSecond := p.bottomSecond
  topFirst := p.topFirst
  topSecond := p.topSecond
  bottomFirst_mem := p.bottomFirst_mem
  bottomSecond_mem := p.bottomSecond_mem
  topFirst_mem := p.topFirst_mem
  topSecond_mem := p.topSecond_mem
  bottomFirst_ne_second := p.bottomFirst_ne_second
  topFirst_ne_second := p.topFirst_ne_second
  first_serial := (generalCut_definition73SerialPairAt_iff path acyclic selection atom
    p.bottomFirst p.topFirst).mp p.first_serial
  second_serial := (generalCut_definition73SerialPairAt_iff path acyclic selection atom
    p.bottomSecond p.topSecond).mp p.second_serial
  bottom_exhaustive := p.bottom_exhaustive
  top_exhaustive := p.top_exhaustive

private theorem whole_original_roundtrip
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) {atom : M.Atom}
    (p : (generalCutIncidence path acyclic selection).Definition73AtomBranchPresentation atom) :
    generalCutOriginalBranchPresentation path acyclic selection
      (originalFromWhole path acyclic selection p) = p := by
  exact presentation_eq_of_direct ⟨rfl, rfl, rfl, rfl⟩

/-- Any chosen genuine presentation of the ACTUAL fixed output has a source
family whose original-to-cut and complete-component lift returns exactly
that presentation at the same actual output atom.  The branch alignment is
constructed here; it is not a later analytic hypothesis. -/
theorem exists_source_family_lifting_fixed_presentation
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (fixedAtom : (generalCutOutputData data wf selection false).incidence.Atom)
    (p : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentation
      fixedAtom) :
    ∃ sourcePresentations : data.incidence.Definition73AtomBranchPresentationFamily,
      (generalCutOutputBranchPresentationFamily data wf selection false
        (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
          wf.parentAcyclic selection sourcePresentations) fixedAtom) = p := by
  classical
  let restriction := generalCutOutputRealization data wf selection false
  let cutAtom := (restriction.atomEquiv.symm fixedAtom).val
  let cutP := restriction.sourceAtomBranchPresentation p
  let sourceP := originalFromWhole wf.linePathWellFormed wf.parentAcyclic selection cutP
  let base : data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty data.incidence
      wf.linePathWellFormed wf.atomsHaveTwoBottomPorts atom).some
  let family : data.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update base cutAtom sourceP
  refine ⟨family, ?_⟩
  have atCut : family cutAtom = sourceP := Function.update_self cutAtom sourceP base
  change restriction.targetAtomBranchPresentation
    (generalCutOriginalBranchPresentation wf.linePathWellFormed wf.parentAcyclic
      selection (family cutAtom)) = p
  rw [atCut, whole_original_roundtrip]
  exact component_target_source restriction p

/-- A full source has no inherited fixed tuple.  If one complete free state
is the actual free restriction of its expanded original-cut state, then the
Definition 8.12 copied fixed tuple at that SAME free state is the fixed
restriction of the actual fixed output reader.  The only pointwise condition
is the separate true free-reader equality; no fixed-parameter or branch
alignment is assumed. -/
theorem anchored_fixed_tuple_eq_actual_reader_of_free_readback
    (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (selection : Finset data.incidence.Atom) {d : ℕ}
    (sourceState : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (freeRead : freeState = generalCutOutputState data wf selection true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection sourceState)) :
    generalCutOutputFixedParameters data wf selection d false
        (generalCutAnchoredParameters data wf selection d
          (full_original_fixed data full d)
          (definition73RestrictStarPhase d
            (generalCutOutputData data wf selection true).incidence freeState.1,
            freeState.2)) =
      definition73RestrictFixedPhase d
        (generalCutOutputData data wf selection false).incidence
        (generalCutOutputState data wf selection false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic
            selection sourceState)).1 := by
  classical
  funext edge
  let wholeEdge := generalCutOutputFixedEdge data wf selection false edge
  obtain ⟨edgeClass, copy, named, copied⟩ :=
    anchored_full_fixed_output_edge_reads_free_anchor data wf full selection d
      (definition73RestrictStarPhase d
        (generalCutOutputData data wf selection true).incidence freeState.1,
        freeState.2) edge
  rw [copied]
  have anchorRead : freeState.1
      (generalCutAnchorFreeStar data wf selection edgeClass).val =
        sourceState.1
          (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic
            selection edgeClass).val.val := by
    rw [freeRead]
    change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic
      selection d sourceState.1)
        (generalCutOutputEdgeEquiv data wf selection true
          (generalCutAnchorFreeStar data wf selection edgeClass).val).val = _
    have label := generalCutAnchorFreeStar_original_label data wf selection edgeClass
    change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic
      selection d sourceState.1)
        (generalCutOutputStarSumEquiv data wf selection
          (Sum.inl (generalCutAnchorFreeStar data wf selection edgeClass))).val = _
    rw [generalCutPhaseReader_star]
    exact congrArg sourceState.1 label
  change freeState.1 (generalCutAnchorFreeStar data wf selection edgeClass).val =
    (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic
      selection d sourceState.1) wholeEdge.val
  rw [anchorRead]
  rw [generalCutPhaseReader_fixed]
  change sourceState.1 _ =
    generalCutFixedBlockPhase wf.linePathWellFormed wf.parentAcyclic
      selection d sourceState.1
        (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic
          selection wholeEdge)
  rw [named]
  rfl

theorem fixed_atom_is_deleted_site {source target : MoleculeData}
    (deletion : ODeletion source target)
    (atom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom) :
    (generalCutOutputAtomEquiv source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false atom).val = deletion.site.atom := by
  have outside := of_decide_eq_false
    (generalCutOutputAtomEquiv source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false atom).property
  by_contra different
  exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)

private theorem zeroExpansion_diagonal_of_target_regular
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (selection : Finset source.incidence.Atom)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal deletion.sourceWellFormed.linePathWellFormed
      selection d (zeroExpansion deletion state).1 := by
  intro edgeClass first second
  let segment := canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed
    edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment second.val).mp second.property
  exact deletion.targetWellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state regular
    ((deletion.sameMaximalOvSegment_map_iff _ _).mpr
      (source.incidence.sameMaximalOvSegment_trans
        (source.incidence.sameMaximalOvSegment_symm
          (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
        (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)))

/-- The actual fixed child inherits the original site's serial phase pair
on the real free-source contact support.  The source family is the one
whose literal cut/component lift is the chosen fixed-child presentation;
this is produced above, not supplied as a final alignment condition. -/
private theorem fixed_child_serial_of_free_regular
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (regular : ∀ atom,
      freeState ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (fixedAtom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentation
        fixedAtom)
    (pSource : source.incidence.Definition73AtomBranchPresentationFamily)
    (lift :
      generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false
        (generalCutOriginalBranchPresentationFamily
          deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic
          (Finset.univ.erase deletion.site.atom) pSource) fixedAtom = pFixed) :
    let expanded := zeroExpansion deletion
      (deletedWholeStateEquiv deletion d (freeState, fun _ => 0))
    let fixedState := generalCutOutputState source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic
        (Finset.univ.erase deletion.site.atom) expanded)
    pFixed.outgoingPhasePair fixedState.1 =
      pFixed.incomingPhasePair fixedState.1 := by
  intro expanded fixedState
  let S := Finset.univ.erase deletion.site.atom
  let wholeP := generalCutOriginalBranchPresentationFamily
    deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S pSource
  let whole := generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S expanded
  let originalAtom := (generalCutOutputAtomEquiv source deletion.sourceWellFormed
    S false fixedAtom).val
  have site : originalAtom = deletion.site.atom := fixed_atom_is_deleted_site deletion fixedAtom
  let pTarget := deletion.targetWellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := target_regular_of_free_regular deletion pA pTarget epsilon
    freeState regular
  have diagonal : OriginalAffectedBondDiagonal
      deletion.sourceWellFormed.linePathWellFormed S d expanded.1 :=
    zeroExpansion_diagonal_of_target_regular deletion S pTarget epsilon
      (deletedWholeStateEquiv deletion d (freeState, fun _ => 0)) targetRegular
  have siteCopies := zeroExpansion_copies_zeroClock deletion
    (deletedWholeStateEquiv deletion d (freeState, fun _ => 0))
  have sourceSerial : (pSource originalAtom).outgoingPhasePair expanded.1 =
      (pSource originalAtom).incomingPhasePair expanded.1 := by
    rw [site]
    exact (pairCopies_iff_siteCopies deletion (pSource deletion.site.atom)
      expanded.1).mpr ⟨siteCopies.1, siteCopies.2.1⟩
  have cutPairs := generalCutOriginalBranchPresentation_phasePairs
    deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S
    (pSource originalAtom) expanded.1 diagonal
  have outputPairs := generalCutOutput_phasePairs source deletion.sourceWellFormed
    S false wholeP whole fixedAtom
  calc
    pFixed.outgoingPhasePair fixedState.1 =
        (wholeP originalAtom).outgoingPhasePair whole.1 := by
          rw [← lift]
          exact outputPairs.2
    _ = (pSource originalAtom).outgoingPhasePair expanded.1 := cutPairs.2
    _ = (pSource originalAtom).incomingPhasePair expanded.1 := sourceSerial
    _ = (wholeP originalAtom).incomingPhasePair whole.1 := cutPairs.1.symm
    _ = pFixed.incomingPhasePair fixedState.1 := by
      rw [← lift]
      exact outputPairs.1.symm

private theorem fixed_child_incoming_of_free_regular
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (regular : ∀ atom,
      freeState ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (fixedAtom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentation
        fixedAtom)
    (pSource : source.incidence.Definition73AtomBranchPresentationFamily)
    (lift :
      generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false
        (generalCutOriginalBranchPresentationFamily
          deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic
          (Finset.univ.erase deletion.site.atom) pSource) fixedAtom = pFixed) :
    let expanded := zeroExpansion deletion
      (deletedWholeStateEquiv deletion d (freeState, fun _ => 0))
    let fixedState := generalCutOutputState source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic
        (Finset.univ.erase deletion.site.atom) expanded)
    pFixed.incomingPhasePair fixedState.1 =
      (pSource deletion.site.atom).incomingPhasePair expanded.1 := by
  intro expanded fixedState
  let S := Finset.univ.erase deletion.site.atom
  let wholeP := generalCutOriginalBranchPresentationFamily
    deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S pSource
  let whole := generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S expanded
  let originalAtom := (generalCutOutputAtomEquiv source deletion.sourceWellFormed
    S false fixedAtom).val
  have site : originalAtom = deletion.site.atom := fixed_atom_is_deleted_site deletion fixedAtom
  let pTarget := deletion.targetWellFormed.definition73AtomBranchPresentationFamily
  have targetRegular := target_regular_of_free_regular deletion pA pTarget epsilon
    freeState regular
  have diagonal : OriginalAffectedBondDiagonal
      deletion.sourceWellFormed.linePathWellFormed S d expanded.1 :=
    zeroExpansion_diagonal_of_target_regular deletion S pTarget epsilon
      (deletedWholeStateEquiv deletion d (freeState, fun _ => 0)) targetRegular
  have cutPairs := generalCutOriginalBranchPresentation_phasePairs
    deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S
    (pSource originalAtom) expanded.1 diagonal
  have outputPairs := generalCutOutput_phasePairs source deletion.sourceWellFormed
    S false wholeP whole fixedAtom
  calc
    pFixed.incomingPhasePair fixedState.1 =
        (wholeP originalAtom).incomingPhasePair whole.1 := by
          rw [← lift]
          exact outputPairs.1
    _ = (pSource originalAtom).incomingPhasePair expanded.1 := cutPairs.1
    _ = (pSource deletion.site.atom).incomingPhasePair expanded.1 := by rw [site]

/-- On an actual scheduled-free regular state, the two independently
defined fixed coordinates are the deleted site's original ordered incoming
pair.  The source presentation is constructed by inverse lifting the actual
mixed fixed-child presentation; no alignment, copied-value, AE slice, or
source law is given as an input.  The proof also returns precisely the
fixed-restriction and serial facts used by the one-atom state recovery. -/
theorem exists_aligned_source_and_anchor_chart_of_free_regular
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (full : source.IsFull)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (regular : ∀ atom,
      freeState ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (fixedAtom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentation
        fixedAtom)
    (fixedShape : ∀ edge : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
      edge ∈ (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        edge = pFixed.topEdgeAtSlot 0 ∨ edge = pFixed.bottomEdgeAtSlot 1) :
    let S := Finset.univ.erase deletion.site.atom
    let expanded := zeroExpansion deletion
      (deletedWholeStateEquiv deletion d (freeState, fun _ => 0))
    let fixedState := generalCutOutputState source deletion.sourceWellFormed S false
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S expanded)
    let fixed := generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
      (generalCutAnchoredParameters source deletion.sourceWellFormed S d
        (full_original_fixed source full d)
        (definition73RestrictStarPhase d
          (generalCutOutputData source deletion.sourceWellFormed S true).incidence
          freeState.1, freeState.2))
    ∃ pSource : source.incidence.Definition73AtomBranchPresentationFamily,
      generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
          (generalCutOriginalBranchPresentationFamily
            deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S pSource) fixedAtom = pFixed ∧
        fixed = definition73RestrictFixedPhase d
          (generalCutOutputData source deletion.sourceWellFormed S false).incidence
          fixedState.1 ∧
        pFixed.outgoingPhasePair fixedState.1 = pFixed.incomingPhasePair fixedState.1 ∧
        fixedPairChart d
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
          pFixed fixedShape fixed =
            (pSource deletion.site.atom).incomingPhasePair expanded.1 := by
  intro S expanded fixedState fixed
  obtain ⟨pSource, lift⟩ := exists_source_family_lifting_fixed_presentation
    source deletion.sourceWellFormed S fixedAtom pFixed
  have freeRead := free_readback_of_regular deletion pA epsilon freeState regular
  change generalCutOutputState source deletion.sourceWellFormed S true
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S expanded) = freeState at freeRead
  have fixedRead : fixed = definition73RestrictFixedPhase d
      (generalCutOutputData source deletion.sourceWellFormed S false).incidence
      fixedState.1 :=
    anchored_fixed_tuple_eq_actual_reader_of_free_readback source
      deletion.sourceWellFormed full S expanded freeState freeRead.symm
  have serial := fixed_child_serial_of_free_regular deletion pA epsilon
    freeState regular fixedAtom pFixed pSource lift
  have incoming := fixed_child_incoming_of_free_regular deletion pA epsilon
    freeState regular fixedAtom pFixed pSource lift
  refine ⟨pSource, lift, fixedRead, serial, ?_⟩
  rw [fixedRead, fixedPairChart_restrict]
  apply Prod.ext
  · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) serial).trans
      (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) incoming)
  · have secondRead := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) incoming
    exact secondRead

/-- The source presentation family is fixed once from the actual fixed-child
presentation, before the clock dimension, the free presentation family, or
the free state is selected.  Its ordered incoming pair is the two-anchor
chart throughout the genuine free contact support. -/
theorem exists_source_for_all_free_states
    {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (fixedAtom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pFixed : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentation
        fixedAtom)
    (fixedShape : ∀ edge : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
      edge ∈ (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
        edge = pFixed.topEdgeAtSlot 0 ∨ edge = pFixed.bottomEdgeAtSlot 1) :
    let S := Finset.univ.erase deletion.site.atom
    ∃ pSource : source.incidence.Definition73AtomBranchPresentationFamily,
      generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
          (generalCutOriginalBranchPresentationFamily
            deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S pSource) fixedAtom = pFixed ∧
        ∀ {d : ℕ}
          (pA : (generalCutOutputData source deletion.sourceWellFormed
            S true).incidence.Definition73AtomBranchPresentationFamily)
          (epsilon : ℝ)
          (freeState : Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData source deletion.sourceWellFormed S true).incidence),
          (∀ atom,
            freeState ∈ (pA atom).definition73RegularContactStateSet epsilon) →
          let expanded := zeroExpansion deletion
            (deletedWholeStateEquiv deletion d (freeState, fun _ => 0))
          let fixedState := generalCutOutputState source deletion.sourceWellFormed S false
            (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
              deletion.sourceWellFormed.parentAcyclic S expanded)
          let fixed := generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
            (generalCutAnchoredParameters source deletion.sourceWellFormed S d
              (full_original_fixed source full d)
              (definition73RestrictStarPhase d
                (generalCutOutputData source deletion.sourceWellFormed S true).incidence
                freeState.1, freeState.2))
          fixed = definition73RestrictFixedPhase d
              (generalCutOutputData source deletion.sourceWellFormed S false).incidence
              fixedState.1 ∧
            pFixed.outgoingPhasePair fixedState.1 = pFixed.incomingPhasePair fixedState.1 ∧
            fixedPairChart d
                (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
                pFixed fixedShape fixed =
              (pSource deletion.site.atom).incomingPhasePair expanded.1 := by
  intro S
  obtain ⟨pSource, lift⟩ := exists_source_family_lifting_fixed_presentation
    source deletion.sourceWellFormed S fixedAtom pFixed
  refine ⟨pSource, lift, ?_⟩
  intro d pA epsilon freeState regular expanded fixedState fixed
  have freeRead := free_readback_of_regular deletion pA epsilon freeState regular
  change generalCutOutputState source deletion.sourceWellFormed S true
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S expanded) = freeState at freeRead
  have fixedRead : fixed = definition73RestrictFixedPhase d
      (generalCutOutputData source deletion.sourceWellFormed S false).incidence
      fixedState.1 :=
    anchored_fixed_tuple_eq_actual_reader_of_free_readback source
      deletion.sourceWellFormed full S expanded freeState freeRead.symm
  have serial := fixed_child_serial_of_free_regular deletion pA epsilon
    freeState regular fixedAtom pFixed pSource lift
  have incoming := fixed_child_incoming_of_free_regular deletion pA epsilon
    freeState regular fixedAtom pFixed pSource lift
  refine ⟨fixedRead, serial, ?_⟩
  rw [fixedRead, fixedPairChart_restrict]
  apply Prod.ext
  · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) serial).trans
      (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) incoming)
  · have secondRead := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) incoming
    exact secondRead

end
end Boltzmann.Molecule.ReviewerP814MixedTwoAnchorReadback
