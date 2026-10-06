module

public import Boltzmann.Estimates.Section14OrientedCutRetainedTopSource
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance
public import Boltzmann.Molecule.Section14BackwardStateFixedPoint
public import Boltzmann.Estimates.Prop1217ActualNativeFreePairShapes
public import Boltzmann.Estimates.Prop1217ActualThirtyThreeANativeContactKernel
public import Boltzmann.Estimates.Prop1217ActualComponentPairShapes
public import Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity
public import Boltzmann.Molecule.Definition73BackwardPrefixRestriction
public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly
public import Boltzmann.Molecule.Definition73BackwardSpectatorReconstruction
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance

/-!
# The actual 33A head supplies its own atom-component history law

The exact free output may contain empty spectators. Its original paired
shape constructs the canonical atom-bearing component, which retains both
actual atoms and has no empty edges. The original schedule is transported
through that exact atom equivalence, rather than choosing a same-size order.
Every ordered owner and C/O kind is proved to agree. The existing backward
prefix restriction theorem then gives the component's independently defined
history law at EVERY original top input, retaining every output and signed
clock. Empty phases remain in the original history; this marginal identity
does not integrate or discard them from the complete physical test.
Consumer: the free33A native-word source in14.28/P6.1. The additional actual
consumers below recover the complete raw source and native spectator volume
without deleting any original coordinate. External remainder source composition
and whole physical estimates remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ThirtyThreeAComponentHistorySource

open Classical MeasureTheory ProbabilityTheory HardSphere
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ComponentRestrictionConstruction ComponentRestrictionRealization
open BackwardPrefixRestriction BackwardPrefixJoint BackwardPrefixSuccessor LiveLineRestriction
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private def retainedAtoms {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components) :
    source.incidence.Atom ≃ target.incidence.Atom :=
  (Equiv.subtypeUnivEquiv allAtoms).symm.trans R.atomEquiv

private theorem counts {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components) :
    source.incidence.atomCount = target.incidence.atomCount := by
  simpa only [Identity.card] using Fintype.card_congr (retainedAtoms R allAtoms)

private def inheritedSchedule {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization) :
    target.incidence.Definition73AtomLinearization where
  atomAt := (finCongr (counts R allAtoms).symm).trans
    (schedule.atomAt.trans (retainedAtoms R allAtoms))
  index_lt_of_precedes := by
    intro child parent precedes
    have original := schedule.indexOf_lt_of_precedes ((R.precedes_iff_source child parent).mp precedes)
    exact original

private def lines {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    target.incidence.Line ↪ source.incidence.Line :=
  R.lineEquiv.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private theorem originalAtom {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (index : Fin source.incidence.atomCount) :
    (R.atomEquiv.symm ((inheritedSchedule R allAtoms schedule).atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩)).val =
      schedule.atomAt index := by
  simp only [inheritedSchedule, Equiv.trans_apply, finCongr_apply, retainedAtoms,
    Equiv.symm_apply_apply, Equiv.subtypeUnivEquiv_symm_apply]
  exact congrArg schedule.atomAt (Fin.ext rfl)

private theorem owner_lines {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (atom : target.incidence.Atom)
    (original : source.incidence.Definition73AtomBranchPresentation (R.atomEquiv.symm atom).val) :
    (lines R (target.incidence.lineOfEdge (target.incidence.portEdge
        (R.targetAtomBranchPresentation original).bottomFirst)),
      lines R (target.incidence.lineOfEdge (target.incidence.portEdge
        (R.targetAtomBranchPresentation original).bottomSecond))) =
      (source.incidence.lineOfEdge (source.incidence.portEdge original.bottomFirst),
        source.incidence.lineOfEdge (source.incidence.portEdge original.bottomSecond)) := by
  have direct := R.targetAtomBranchPresentation_source_direct original
  have decoded (port : target.incidence.Port) :
      lines R (target.incidence.lineOfEdge (target.incidence.portEdge port)) =
        source.incidence.lineOfEdge (source.incidence.portEdge (R.portEquiv.symm port).val) := by
    have edge := R.portEdge_map (R.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at edge
    rw [edge, R.lineOfEdge_map]
    change (R.lineEquiv.symm (R.lineEquiv _)).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [decoded, decoded]
  have first : (R.portEquiv.symm (R.targetAtomBranchPresentation original).bottomFirst).val =
      original.bottomFirst := direct.1
  have second : (R.portEquiv.symm (R.targetAtomBranchPresentation original).bottomSecond).val =
      original.bottomSecond := direct.2.1
  rw [first, second]

/-- The SAME actual free33A head has an independently defined canonical
component backward history source at every supplied top. Its shape, noEmpty,
full atom carrier, inherited schedule and all finite alignments are derived.
The component is chosen before presentations, dimension, epsilon and Q. -/
theorem actual_free_thirtyThreeA_component_history_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    ∃ component : free.incidence.MoleculeComponent,
      let core := componentRestrictionData free freeWf {component}
      let R := canonicalComponentRestrictionRealization freeWf {component}
      core.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
      core.incidence.IsRegular ∧ core.incidence.edgeCount = 7 ∧
      (∀ edge : core.incidence.Edge, core.incidence.edgeForm edge ≠ .emptyEnd) ∧
      ∃ sameCounts : free.incidence.atomCount = core.incidence.atomCount,
      ∀ schedule : free.incidence.Definition73AtomLinearization,
      ∃ ownSchedule : core.incidence.Definition73AtomLinearization,
      ∀ (p : free.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)
        (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d free.incidence),
        let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
        let embedding : core.incidence.Line ↪ free.incidence.Line :=
          R.lineEquiv.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
        let count := free.incidence.atomCount
        ∀ Q : Definition73GrowingHistoryPrefix d core.incidence count → ℝ≥0∞,
          Measurable Q →
          (∫⁻ history, Q (historyRestrict embedding freeWf.linePathWellFormed
            R.targetWellFormed.linePathWellFormed count history)
            ∂backwardPrefixKernel schedule freeWf.linePathWellFormed p epsilon count le_rfl top) =
          ∫⁻ history, Q history
            ∂backwardPrefixKernel ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon
              count sameCounts.le (lineRestrict embedding top) := by
  intro free freeWf
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨anchor, allAtoms, coreShape⟩ := q1217_actual_pair_component_shape free freeWf freeRegular freeShape
  let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts anchor
  let core := componentRestrictionData free freeWf {component}
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have coreRegular := isRegular_of_componentRestriction R freeRegular
  have seven := ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
    free freeWf component coreShape coreRegular
  have noEmpty := (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty core.incidence
    R.targetWellFormed.linePathWellFormed R.targetWellFormed.parentAcyclic coreRegular
    R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts coreShape).mp seven
  have sameCounts := counts R allAtoms
  refine ⟨component, coreShape, coreRegular, seven, noEmpty, sameCounts, ?_⟩
  intro schedule
  let ownSchedule := inheritedSchedule R allAtoms schedule
  refine ⟨ownSchedule, ?_⟩
  intro p d epsilon top ownP embedding count Q hQ
  have owners (index : Fin count) :
      (embedding (actualBottomOwnerPair ownSchedule ownP
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩).1,
        embedding (actualBottomOwnerPair ownSchedule ownP
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩).2) =
        actualBottomOwnerPair schedule p index := by
    have original := originalAtom R allAtoms schedule index
    have named := owner_lines R (ownSchedule.atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩)
      (p (R.atomEquiv.symm (ownSchedule.atomAt
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩)).val)
    change (embedding (core.incidence.lineOfEdge (core.incidence.portEdge
      (ownP (ownSchedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩)).bottomFirst)),
      embedding (core.incidence.lineOfEdge (core.incidence.portEdge
        (ownP (ownSchedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩)).bottomSecond))) = _
    refine named.trans ?_
    rw [original]
    rfl
  have kinds (index : Fin count) :
      free.incidence.atomKind (schedule.atomAt index) =
        core.incidence.atomKind (ownSchedule.atomAt
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩) := by
    have named := R.atomKind_map (R.atomEquiv.symm (ownSchedule.atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt sameCounts.le⟩))
    rw [Equiv.apply_symm_apply, originalAtom R allAtoms schedule index] at named
    exact named.symm
  rw [← lintegral_map hQ (measurable_historyRestrict embedding freeWf.linePathWellFormed
    R.targetWellFormed.linePathWellFormed count),
    backwardPrefixKernel_map_restrict embedding schedule freeWf.linePathWellFormed p
      ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon count le_rfl sameCounts.le
      owners kinds top]

private def terminalDecode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (terminal : count = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (definition73AtomOutputHistoryMeasurableEquiv path p).symm
    (history.1, fun atom => history.2 (Fin.cast terminal.symm (schedule.indexOf atom)))

private theorem measurable_terminalDecode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (count : ℕ) (terminal : count = M.atomCount) :
    Measurable (terminalDecode (d := d) schedule path p count terminal) :=
  (definition73AtomOutputHistoryMeasurableEquiv path p).symm.measurable.comp
    (measurable_fst.prodMk (measurable_pi_lambda _ fun atom =>
      (measurable_pi_apply (Fin.cast terminal.symm (schedule.indexOf atom))).comp measurable_snd))

private theorem prefix_decode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (terminal : count = M.atomCount) (bound : count ≤ M.atomCount)
    (top : Definition73LinePhaseConfiguration d M) :
    (backwardPrefixKernel schedule path p epsilon count bound top).map
      (terminalDecode schedule path p count terminal) =
      RegularJointBackwardAssembly.backwardRegularStateKernel schedule path p epsilon top := by
  subst count
  exact (RegularJointBackwardAssembly.backwardRegularStateKernel_apply schedule path p epsilon top).symm

private theorem inverse_edge_line {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) (edge : target.incidence.Edge) :
    lines R (target.incidence.lineOfEdge edge) =
      source.incidence.lineOfEdge (R.edgeEquiv.symm edge).val := by
  have named := R.lineOfEdge_map (R.edgeEquiv.symm edge)
  rw [Equiv.apply_symm_apply] at named
  rw [named]
  change (R.lineEquiv.symm (R.lineEquiv _)).val = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem bottomRestrict_pullback {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    bottomRestrict (lines R) R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
        (definition73BottomEndPhaseRestriction state.1) =
      definition73BottomEndPhaseRestriction (R.pullbackAllEdgeRealAssociatedState state).1 := by
  funext edge
  let original := R.bottomEndEquiv.symm edge
  have decoded : (R.edgeEquiv.symm edge.val).val = original.val.val := by
    have named := R.bottomEndEquiv_edge original
    rw [Equiv.apply_symm_apply] at named
    have pulled := congrArg (fun e => (R.edgeEquiv.symm e).val) named
    rw [Equiv.symm_apply_apply] at pulled
    exact pulled
  change ((R.targetWellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm).piCongrLeft
    (fun _ => PhasePoint d)).symm (lineRestrict (lines R)
      ((R.sourceWellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm).piCongrLeft
        (fun _ => PhasePoint d) (definition73BottomEndPhaseRestriction state.1))) edge = _
  rw [Equiv.piCongrLeft_symm_apply]
  change (R.sourceWellFormed.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm.piCongrLeft
    (fun _ => PhasePoint d) (definition73BottomEndPhaseRestriction state.1))
    (lines R (target.incidence.lineOfEdge edge.val)) = _
  rw [Equiv.piCongrLeft_apply]
  simp only [eq_rec_constant]
  change state.1 (R.sourceWellFormed.linePathWellFormed.lineEnds.bottomEndOf
    (lines R (target.incidence.lineOfEdge edge.val))).val = _
  rw [inverse_edge_line, decoded,
    R.sourceWellFormed.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge]
  change state.1 original.val.val = state.1 (R.edgeEquiv.symm edge.val).val
  rw [decoded]

private theorem decoder_restrict {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount) :
    terminalDecode (inheritedSchedule R allAtoms schedule) R.targetWellFormed.linePathWellFormed
      (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
      source.incidence.atomCount (counts R allAtoms)
      (historyRestrict (lines R) R.sourceWellFormed.linePathWellFormed
        R.targetWellFormed.linePathWellFormed source.incidence.atomCount history) =
      R.pullbackAllEdgeRealAssociatedState
        (RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule
          R.sourceWellFormed.linePathWellFormed p history) := by
  let state := RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule
    R.sourceWellFormed.linePathWellFormed p history
  have readings : (definition73BottomEndPhaseRestriction state.1,
      fun atom => (p atom).kernelOutputCoordinates state) =
      (history.1, fun atom => history.2 (schedule.indexOf atom)) :=
    (definition73AtomOutputHistoryMeasurableEquiv R.sourceWellFormed.linePathWellFormed p).apply_symm_apply _
  apply (definition73AtomOutputHistoryMeasurableEquiv R.targetWellFormed.linePathWellFormed
    (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))).injective
  rw [terminalDecode, MeasurableEquiv.apply_symm_apply,
    definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · have bottomReading := congrArg Prod.fst readings
    change bottomRestrict (lines R) R.sourceWellFormed.linePathWellFormed
      R.targetWellFormed.linePathWellFormed history.1 = _
    rw [← bottomReading]
    exact bottomRestrict_pullback R state
  · funext atom
    have indices : Fin.cast (counts R allAtoms).symm
        ((inheritedSchedule R allAtoms schedule).indexOf atom) =
        schedule.indexOf (R.atomEquiv.symm atom).val := by
      apply Fin.ext
      rfl
    change history.2 (Fin.cast (counts R allAtoms).symm
      ((inheritedSchedule R allAtoms schedule).indexOf atom)) =
      (R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)).kernelOutputCoordinates
        (R.pullbackAllEdgeRealAssociatedState state)
    rw [indices]
    have outputRead := congrArg (fun pair => pair.2 (R.atomEquiv.symm atom).val) readings
    change history.2 (schedule.indexOf (R.atomEquiv.symm atom).val) =
      ((R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)).outgoingPhasePair
        (R.pullbackAllEdgeRealAssociatedState state).1,
        (R.pullbackAllEdgeRealAssociatedState state).2 atom)
    rw [(R.targetAtomBranchPresentation_phasePairs (p (R.atomEquiv.symm atom).val) state).2]
    exact outputRead.symm

private theorem component_backward_source {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d source.incidence) :
    (RegularJointBackwardAssembly.backwardRegularStateKernel schedule
      R.sourceWellFormed.linePathWellFormed p epsilon top).map R.pullbackAllEdgeRealAssociatedState =
      RegularJointBackwardAssembly.backwardRegularStateKernel (inheritedSchedule R allAtoms schedule)
        R.targetWellFormed.linePathWellFormed
        (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
        epsilon (lineRestrict (lines R) top) := by
  let ownSchedule := inheritedSchedule R allAtoms schedule
  let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
  have owners (index : Fin source.incidence.atomCount) :
      (lines R (actualBottomOwnerPair ownSchedule ownP
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩).1,
        lines R (actualBottomOwnerPair ownSchedule ownP
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩).2) =
      actualBottomOwnerPair schedule p index := by
    have named := owner_lines R (ownSchedule.atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩)
      (p (R.atomEquiv.symm (ownSchedule.atomAt
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩)).val)
    refine named.trans ?_
    rw [originalAtom R allAtoms schedule index]
    rfl
  have kinds (index : Fin source.incidence.atomCount) :
      source.incidence.atomKind (schedule.atomAt index) = target.incidence.atomKind
        (ownSchedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩) := by
    have named := R.atomKind_map (R.atomEquiv.symm (ownSchedule.atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩))
    rw [Equiv.apply_symm_apply, originalAtom R allAtoms schedule index] at named
    exact named.symm
  have sourceLaw := backwardPrefixKernel_map_restrict (lines R) schedule
    R.sourceWellFormed.linePathWellFormed p ownSchedule R.targetWellFormed.linePathWellFormed ownP
    epsilon source.incidence.atomCount le_rfl (counts R allAtoms).le owners kinds top
  let decoder := terminalDecode (d := d) ownSchedule R.targetWellFormed.linePathWellFormed ownP
    source.incidence.atomCount (counts R allAtoms)
  have hd : Measurable decoder := measurable_terminalDecode _ _ _ _ _
  have hr := measurable_historyRestrict (d := d) (lines R)
    R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed source.incidence.atomCount
  have hpull : Measurable (R.pullbackAllEdgeRealAssociatedState (d := d)) :=
    (measurable_pi_lambda _ fun edge =>
      (measurable_pi_apply (R.edgeEquiv.symm edge).val).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun atom =>
      (measurable_pi_apply (R.atomEquiv.symm atom).val).comp measurable_snd)
  calc
    _ = (backwardPrefixKernel schedule R.sourceWellFormed.linePathWellFormed p epsilon
        source.incidence.atomCount le_rfl top).map
        (R.pullbackAllEdgeRealAssociatedState ∘ RegularJointBackwardAssembly.terminalStateMeasurableEquiv
          schedule R.sourceWellFormed.linePathWellFormed p) := by
      rw [RegularJointBackwardAssembly.backwardRegularStateKernel_apply,
        Measure.map_map hpull (RegularJointBackwardAssembly.terminalStateMeasurableEquiv
          schedule R.sourceWellFormed.linePathWellFormed p).measurable]
    _ = ((backwardPrefixKernel schedule R.sourceWellFormed.linePathWellFormed p epsilon
        source.incidence.atomCount le_rfl top).map (historyRestrict (lines R)
          R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
          source.incidence.atomCount)).map decoder := by
      rw [Measure.map_map hd hr]
      congr 1
      funext history
      exact (decoder_restrict R allAtoms schedule p history).symm
    _ = (backwardPrefixKernel ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon
        source.incidence.atomCount (counts R allAtoms).le (lineRestrict (lines R) top)).map decoder := by
      rw [sourceLaw]
    _ = _ := prefix_decode ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon
      source.incidence.atomCount (counts R allAtoms) (counts R allAtoms).le (lineRestrict (lines R) top)

/-- At EVERY original full TOP, the actual free33A all-edge/time source
restricts to its OWN genuine canonical core source, with every core phase
and signed clock. No source, schedule, owner or AE-boundary premise is supplied.
This is still the core marginal; empty phases remain in the original source. -/
theorem actual_free_thirtyThreeA_component_raw_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    ∃ component : free.incidence.MoleculeComponent,
      let core := componentRestrictionData free freeWf {component}
      let R := canonicalComponentRestrictionRealization freeWf {component}
      core.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
      core.incidence.IsRegular ∧ core.incidence.edgeCount = 7 ∧
      (∀ edge : core.incidence.Edge, core.incidence.edgeForm edge ≠ .emptyEnd) ∧
      ∀ schedule : free.incidence.Definition73AtomLinearization,
      ∃ ownSchedule : core.incidence.Definition73AtomLinearization,
      ∀ (p : free.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)
        (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d free.incidence),
        (RegularJointBackwardAssembly.backwardRegularStateKernel schedule freeWf.linePathWellFormed
          p epsilon top).map R.pullbackAllEdgeRealAssociatedState =
          RegularJointBackwardAssembly.backwardRegularStateKernel ownSchedule
            R.targetWellFormed.linePathWellFormed
            (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)) epsilon
            (lineRestrict (R.lineEquiv.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) top) := by
  intro free freeWf
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨anchor, allAtoms, coreShape⟩ := q1217_actual_pair_component_shape free freeWf freeRegular freeShape
  let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts anchor
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have coreRegular := isRegular_of_componentRestriction R freeRegular
  have seven := ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
    free freeWf component coreShape coreRegular
  have noEmpty := (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty _
    R.targetWellFormed.linePathWellFormed R.targetWellFormed.parentAcyclic coreRegular
    R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts coreShape).mp seven
  refine ⟨component, coreShape, coreRegular, seven, noEmpty, ?_⟩
  intro schedule
  exact ⟨inheritedSchedule R allAtoms schedule, fun p d epsilon top =>
    component_backward_source R allAtoms schedule p epsilon top⟩


private def terminalEncode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (terminal : count = M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73GrowingHistoryPrefix d M count :=
  let history := (RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule path p).symm state
  (history.1, fun index => history.2 (Fin.cast terminal index))

private theorem measurable_terminalEncode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (count : ℕ) (terminal : count = M.atomCount) :
    Measurable (terminalEncode (d := d) schedule path p count terminal) := by
  let chart := RegularJointBackwardAssembly.terminalStateMeasurableEquiv (d := d) schedule path p
  exact (measurable_fst.comp chart.symm.measurable).prodMk
    (measurable_pi_lambda _ fun index =>
      ((measurable_pi_apply (Fin.cast terminal index)).comp measurable_snd).comp chart.symm.measurable)

private theorem prefix_encode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (terminal : count = M.atomCount) (bound : count ≤ M.atomCount)
    (top : Definition73LinePhaseConfiguration d M) :
    backwardPrefixKernel schedule path p epsilon count bound top =
      (RegularJointBackwardAssembly.backwardRegularStateKernel schedule path p epsilon top).map
        (terminalEncode schedule path p count terminal) := by
  subst count
  change backwardPrefixKernel schedule path p epsilon M.atomCount le_rfl top =
    (RegularJointBackwardAssembly.backwardRegularStateKernel schedule path p epsilon top).map
      (RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule path p).symm
  rw [RegularJointBackwardAssembly.backwardRegularStateKernel_apply]
  exact (MeasurableEquiv.map_symm_map _).symm

/-- Restore the COMPLETE original raw state from the genuine core raw state.
The inverse core chart keeps the SAME finite rank of every output pair/time;
only omitted bottom lines are restored from the supplied original full TOP.
The actual33A consumer below constructs this map before epsilon, TOP and Q. -/
def coreRawRestore {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount)
    (top : Definition73LinePhaseConfiguration d source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule
    R.sourceWellFormed.linePathWellFormed p
    (BackwardSpectatorReconstruction.historyExtend (lines R)
      R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
      source.incidence.atomCount top
      (terminalEncode ownSchedule R.targetWellFormed.linePathWellFormed
        (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
        source.incidence.atomCount sameCounts state))

private theorem measurable_coreRawRestore_joint {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d source.incidence ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence =>
        coreRawRestore R schedule ownSchedule p sameCounts pair.1 pair.2) := by
  exact (RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule
    R.sourceWellFormed.linePathWellFormed p).measurable.comp
      ((BackwardSpectatorReconstruction.measurable_historyExtend_joint (lines R)
        R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
        source.incidence.atomCount).comp (measurable_fst.prodMk
          ((measurable_terminalEncode ownSchedule R.targetWellFormed.linePathWellFormed
            (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
            source.incidence.atomCount sameCounts).comp measurable_snd)))

private theorem measurable_coreRawRestore {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount)
    (top : Definition73LinePhaseConfiguration d source.incidence) :
    Measurable (coreRawRestore R schedule ownSchedule p sameCounts top) := by
  exact (measurable_coreRawRestore_joint (d := d) R schedule ownSchedule p sameCounts).of_uncurry_left

private theorem complete_backward_source {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d source.incidence) :
    RegularJointBackwardAssembly.backwardRegularStateKernel schedule
      R.sourceWellFormed.linePathWellFormed p epsilon top =
      (RegularJointBackwardAssembly.backwardRegularStateKernel (inheritedSchedule R allAtoms schedule)
        R.targetWellFormed.linePathWellFormed
        (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)) epsilon
        (lineRestrict (lines R) top)).map
        (coreRawRestore R schedule (inheritedSchedule R allAtoms schedule) p (counts R allAtoms) top) := by
  let ownSchedule := inheritedSchedule R allAtoms schedule
  let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
  have owners (index : Fin source.incidence.atomCount) :
      (lines R (actualBottomOwnerPair ownSchedule ownP
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩).1,
        lines R (actualBottomOwnerPair ownSchedule ownP
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩).2) =
      actualBottomOwnerPair schedule p index := by
    have named := owner_lines R (ownSchedule.atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩)
      (p (R.atomEquiv.symm (ownSchedule.atomAt
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩)).val)
    refine named.trans ?_
    rw [originalAtom R allAtoms schedule index]
    rfl
  have kinds (index : Fin source.incidence.atomCount) :
      source.incidence.atomKind (schedule.atomAt index) = target.incidence.atomKind
        (ownSchedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩) := by
    have named := R.atomKind_map (R.atomEquiv.symm (ownSchedule.atomAt
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (counts R allAtoms).le⟩))
    rw [Equiv.apply_symm_apply, originalAtom R allAtoms schedule index] at named
    exact named.symm
  have fullHistory := BackwardSpectatorReconstruction.backwardPrefixKernel_eq_map_extend
    (lines R) schedule R.sourceWellFormed.linePathWellFormed p ownSchedule
    R.targetWellFormed.linePathWellFormed ownP epsilon source.incidence.atomCount
    le_rfl (counts R allAtoms).le owners kinds top
  let encode := terminalEncode (d := d) ownSchedule R.targetWellFormed.linePathWellFormed
    ownP source.incidence.atomCount (counts R allAtoms)
  let extend := BackwardSpectatorReconstruction.historyExtend (lines R)
    R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
    source.incidence.atomCount top
  let decode := RegularJointBackwardAssembly.terminalStateMeasurableEquiv (d := d) schedule
    R.sourceWellFormed.linePathWellFormed p
  have he : Measurable encode := measurable_terminalEncode _ _ _ _ _
  have hx : Measurable extend := BackwardSpectatorReconstruction.measurable_historyExtend _ _ _ _ _
  calc
    _ = (backwardPrefixKernel schedule R.sourceWellFormed.linePathWellFormed p epsilon
        source.incidence.atomCount le_rfl top).map decode :=
      RegularJointBackwardAssembly.backwardRegularStateKernel_apply _ _ _ _ _
    _ = ((backwardPrefixKernel ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon
        source.incidence.atomCount (counts R allAtoms).le (lineRestrict (lines R) top)).map extend).map
        decode := by rw [fullHistory]
    _ = (((RegularJointBackwardAssembly.backwardRegularStateKernel ownSchedule
        R.targetWellFormed.linePathWellFormed ownP epsilon (lineRestrict (lines R) top)).map encode).map
        extend).map decode := by
      rw [prefix_encode ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon
        source.incidence.atomCount (counts R allAtoms) (counts R allAtoms).le]
    _ = _ := by
      rw [Measure.map_map hx he, Measure.map_map decode.measurable (hx.comp he)]
      rfl

/-- The exact joint-measurability, EVERY-TOP complete source equality and
SAME complete Q transport consumed by the actual33A factory below. This is
a definition of its conclusion, not a source-law premise. -/
def completeRawSourceIdentity {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount) : Prop :=
  Measurable (fun pair : Definition73LinePhaseConfiguration d source.incidence ×
    Definition73AllEdgeRealAssociatedVariables d target.incidence =>
    coreRawRestore R schedule ownSchedule p sameCounts pair.1 pair.2) ∧
  ∀ (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d source.incidence),
    let ownSource := RegularJointBackwardAssembly.backwardRegularStateKernel ownSchedule
      R.targetWellFormed.linePathWellFormed
      (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)) epsilon
      (lineRestrict (lines R) top)
    let restore := coreRawRestore R schedule ownSchedule p sameCounts top
    RegularJointBackwardAssembly.backwardRegularStateKernel schedule R.sourceWellFormed.linePathWellFormed
      p epsilon top = ownSource.map restore ∧
    ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂(RegularJointBackwardAssembly.backwardRegularStateKernel schedule
        R.sourceWellFormed.linePathWellFormed p epsilon top)) =
      ∫⁻ state, Q (restore state) ∂ownSource

private theorem complete_raw_identity {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily) :
    completeRawSourceIdentity (d := d) R schedule (inheritedSchedule R allAtoms schedule)
      p (counts R allAtoms) := by
  have measurableRestore := measurable_coreRawRestore_joint (d := d) R schedule
    (inheritedSchedule R allAtoms schedule) p (counts R allAtoms)
  refine ⟨measurableRestore, ?_⟩
  intro epsilon top ownSource restore
  have sourceLaw := complete_backward_source R allAtoms schedule p epsilon top
  refine ⟨sourceLaw, ?_⟩
  intro Q hQ
  have hm := measurable_coreRawRestore (d := d) R schedule (inheritedSchedule R allAtoms schedule)
    p (counts R allAtoms) top
  exact (congrArg (fun measure : Measure (Definition73AllEdgeRealAssociatedVariables d source.incidence) =>
    ∫⁻ state, Q state ∂measure) sourceLaw).trans (lintegral_map hQ hm)

/-- At EACH original full TOP, the actual free33A COMPLETE original RAW law
is its independently-defined OWN core RAW law under the explicit restoration
of every original spectator. The SAME complete measurable Q is transported.
The component, count identity and OWN schedule precede epsilon, TOP and Q. -/
theorem actual_free_thirtyThreeA_complete_raw_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    ∃ component : free.incidence.MoleculeComponent,
      let core := componentRestrictionData free freeWf {component}
      let R := canonicalComponentRestrictionRealization freeWf {component}
      core.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
      core.incidence.IsRegular ∧ core.incidence.edgeCount = 7 ∧
      (∀ edge : core.incidence.Edge, core.incidence.edgeForm edge ≠ .emptyEnd) ∧
      ∃ sameCounts : free.incidence.atomCount = core.incidence.atomCount,
      ∀ schedule : free.incidence.Definition73AtomLinearization,
      ∃ ownSchedule : core.incidence.Definition73AtomLinearization,
      ∀ (p : free.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ),
        completeRawSourceIdentity (source := free) (target := core) (components := {component})
          (d := d) R schedule ownSchedule p sameCounts := by
  intro free freeWf
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨anchor, allAtoms, coreShape⟩ := q1217_actual_pair_component_shape free freeWf freeRegular freeShape
  let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts anchor
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have coreRegular := isRegular_of_componentRestriction R freeRegular
  have seven := ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
    free freeWf component coreShape coreRegular
  have noEmpty := (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty _
    R.targetWellFormed.linePathWellFormed R.targetWellFormed.parentAcyclic coreRegular
    R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts coreShape).mp seven
  refine ⟨component, coreShape, coreRegular, seven, noEmpty, counts R allAtoms, ?_⟩
  intro schedule
  refine ⟨inheritedSchedule R allAtoms schedule, ?_⟩
  intro p d
  exact complete_raw_identity (source := free) R allAtoms schedule p


private theorem topEnd_form {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (edge : target.incidence.TopEnd) :
    target.incidence.edgeForm edge.val =
      source.incidence.edgeForm (R.topEndEquiv.symm edge).val.val := by
  have named := R.topEndEquiv_edge (R.topEndEquiv.symm edge)
  rw [Equiv.apply_symm_apply] at named
  rw [named, R.edgeForm_map]

private theorem topLine_form {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (line : target.incidence.Line) :
    target.incidence.edgeForm (R.targetWellFormed.linePathWellFormed.lineEnds.topEndOf line).val =
      source.incidence.edgeForm
        (R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf (lines R line)).val := by
  have named := R.topEndOf_map (R.lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at named
  rw [named, topEnd_form, Equiv.symm_apply_apply]
  rfl

private theorem topLine_fixed_iff {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (line : target.incidence.Line) :
    (R.targetWellFormed.linePathWellFormed.lineEnds.topEndOf line).val ∈ target.incidence.fixedEndEdges ↔
      (R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf (lines R line)).val ∈
        source.incidence.fixedEndEdges := by
  rw [target.incidence.mem_fixedEndEdges, source.incidence.mem_fixedEndEdges, topLine_form]

private def coreComplementIndex {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    ComplementTopLine R.targetWellFormed.linePathWellFormed ≃
      {line : ComplementTopLine R.sourceWellFormed.linePathWellFormed //
        line.val ∈ Set.range (lines R)} where
  toFun line := ⟨⟨lines R line.val, fun member => line.property ((topLine_fixed_iff R line.val).mpr member)⟩,
    ⟨line.val, rfl⟩⟩
  invFun line := ⟨line.property.choose, by
    intro member
    have original := (topLine_fixed_iff R line.property.choose).mp member
    rw [line.property.choose_spec] at original
    exact line.val.property original⟩
  left_inv line := by
    apply Subtype.ext
    exact (lines R).injective (Set.mem_range_self line.val).choose_spec
  right_inv line := by
    apply Subtype.ext
    apply Subtype.ext
    exact line.property.choose_spec

/-- Literal original complementary TOP lines omitted from the atom-bearing
core. The actual33A consumer derives that each of these is empty; no phase
coordinate is removed from the original complete input. -/
abbrev SpectatorTopLine {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :=
  {line : ComplementTopLine R.sourceWellFormed.linePathWellFormed // line.val ∉ Set.range (lines R)}

private def coreComplementSplit {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    ComplementTopPhase d R.sourceWellFormed.linePathWellFormed ≃ᵐ
      ComplementTopPhase d R.targetWellFormed.linePathWellFormed × (SpectatorTopLine R → PhasePoint d) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : ComplementTopLine R.sourceWellFormed.linePathWellFormed => PhasePoint d)
    (fun line => line.val ∈ Set.range (lines R))).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine R.targetWellFormed.linePathWellFormed =>
        PhasePoint d) (coreComplementIndex R).symm)
      (MeasurableEquiv.refl (SpectatorTopLine R → PhasePoint d)))

private theorem measurePreserving_coreComplementSplit {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    MeasurePreserving (coreComplementSplit (d := d) R)
      (volume : Measure (ComplementTopPhase d R.sourceWellFormed.linePathWellFormed))
      ((volume : Measure (ComplementTopPhase d R.targetWellFormed.linePathWellFormed)).prod
        (volume : Measure (SpectatorTopLine R → PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Fintype {line : ComplementTopLine R.sourceWellFormed.linePathWellFormed //
      line.val ∈ Set.range (lines R)} := Subtype.fintype _
  letI : SigmaFinite (volume : Measure ({line : ComplementTopLine R.sourceWellFormed.linePathWellFormed //
      line.val ∈ Set.range (lines R)} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : ComplementTopLine R.sourceWellFormed.linePathWellFormed => PhasePoint d)
    (fun line => line.val ∈ Set.range (lines R))
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine R.targetWellFormed.linePathWellFormed => PhasePoint d)
    (coreComplementIndex R).symm
  exact (reindex.prod (MeasurePreserving.id (volume : Measure (SpectatorTopLine R → PhasePoint d)))).comp split

private theorem omitted_top_empty {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (line : source.incidence.Line) (omitted : line ∉ Set.range (lines R)) :
    source.incidence.edgeForm (R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf line).val =
      .emptyEnd := by
  by_contra nonempty
  obtain ⟨port, incident⟩ := (source.incidence.edge_ne_emptyEnd_iff_exists_port
    R.sourceWellFormed.linePathWellFormed _).mp nonempty
  have retained := R.edge_mem_of_atom_mem (allAtoms (source.incidence.portAtom port))
    ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, incident⟩)
  let edge : ComponentRestrictionEdge source components := ⟨_, retained⟩
  let originalLine := edge.line R.sourceWellFormed
  apply omitted
  refine ⟨R.lineEquiv originalLine, ?_⟩
  change (R.lineEquiv.symm (R.lineEquiv originalLine)).val = line
  rw [Equiv.symm_apply_apply]
  exact R.sourceWellFormed.linePathWellFormed.lineEnds.lineOfEdge_topEndOf line

private def coreFixedInput {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence) : FixedTopPhase d target.incidence :=
  fun edge => fixed ⟨(R.topEndEquiv.symm edge.val).val, by
    rw [source.incidence.mem_fixedEndEdges, ← topEnd_form]
    exact (target.incidence.mem_fixedEndEdges edge.val.val).mp edge.property⟩

private def coreAssembleTop {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence)
    (other : ComplementTopPhase d R.targetWellFormed.linePathWellFormed)
    (spectator : SpectatorTopLine R → PhasePoint d) : Definition73LinePhaseConfiguration d source.incidence :=
  (topSplit R.sourceWellFormed.linePathWellFormed).symm
    (fixed, (coreComplementSplit R).symm (other, spectator))

private theorem coreComplementSplit_core {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (original : ComplementTopPhase d R.sourceWellFormed.linePathWellFormed)
    (line : ComplementTopLine R.targetWellFormed.linePathWellFormed) :
    (coreComplementSplit R original).1 line = original (coreComplementIndex R line).val := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine R.targetWellFormed.linePathWellFormed => PhasePoint d)
    (coreComplementIndex R).symm (fun l => original l.val) line = _
  have named := MeasurableEquiv.piCongrLeft_apply_apply (coreComplementIndex R).symm
    (β := fun _ : ComplementTopLine R.targetWellFormed.linePathWellFormed => PhasePoint d)
    (fun l => original l.val) (coreComplementIndex R line)
  rw [Equiv.symm_apply_apply] at named
  exact named

private theorem coreAssembleTop_restrict {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence)
    (other : ComplementTopPhase d R.targetWellFormed.linePathWellFormed)
    (spectator : SpectatorTopLine R → PhasePoint d) :
    lineRestrict (lines R) (coreAssembleTop R fixed other spectator) =
      (topSplit R.targetWellFormed.linePathWellFormed).symm (coreFixedInput R fixed, other) := by
  apply (topSplit R.targetWellFormed.linePathWellFormed).injective
  rw [(topSplit R.targetWellFormed.linePathWellFormed).apply_symm_apply, topSplit_apply]
  have original := (topSplit R.sourceWellFormed.linePathWellFormed).apply_symm_apply
    (fixed, (coreComplementSplit R).symm (other, spectator))
  change topSplit R.sourceWellFormed.linePathWellFormed (coreAssembleTop R fixed other spectator) = _
    at original
  rw [topSplit_apply] at original
  apply Prod.ext
  · funext edge
    have named := inverse_edge_line R edge.val.val
    change coreAssembleTop R fixed other spectator
      (lines R (target.incidence.lineOfEdge edge.val.val)) = _
    rw [named]
    have edgeName := R.topEndEquiv_edge (R.topEndEquiv.symm edge.val)
    rw [Equiv.apply_symm_apply] at edgeName
    have decoded := congrArg (fun e => (R.edgeEquiv.symm e).val) edgeName
    rw [Equiv.symm_apply_apply] at decoded
    rw [decoded]
    exact congrFun (congrArg Prod.fst original)
      ⟨(R.topEndEquiv.symm edge.val).val, by
        rw [source.incidence.mem_fixedEndEdges, ← topEnd_form]
        exact (target.incidence.mem_fixedEndEdges edge.val.val).mp edge.property⟩
  · funext line
    have split := (coreComplementSplit (d := d) R).apply_symm_apply (other, spectator)
    have read := coreComplementSplit_core R ((coreComplementSplit R).symm (other, spectator)) line
    rw [split] at read
    change coreAssembleTop R fixed other spectator (lines R line.val) = other line
    exact (congrFun (congrArg Prod.snd original) (coreComplementIndex R line).val).trans read.symm

private theorem coreRawRestore_congr_omitted {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount)
    (first second : Definition73LinePhaseConfiguration d source.incidence)
    (same : ∀ line, line ∉ Set.range (lines R) → first line = second line)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    coreRawRestore R schedule ownSchedule p sameCounts first state =
      coreRawRestore R schedule ownSchedule p sameCounts second state := by
  let history := terminalEncode (d := d) ownSchedule R.targetWellFormed.linePathWellFormed
    (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
    source.incidence.atomCount sameCounts state
  have histories : BackwardSpectatorReconstruction.historyExtend (lines R)
      R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
      source.incidence.atomCount first history =
    BackwardSpectatorReconstruction.historyExtend (lines R)
      R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
      source.incidence.atomCount second history := by
    apply Prod.ext
    · change BackwardSpectatorReconstruction.bottomExtend (lines R)
        R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed first history.1 =
        BackwardSpectatorReconstruction.bottomExtend (lines R)
        R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed second history.1
      apply congrArg (definition73BottomEndToLinePhaseMeasurableEquiv
        R.sourceWellFormed.linePathWellFormed.lineEnds d).symm
      funext line
      by_cases present : line ∈ Set.range (lines R)
      · simp only [BackwardSpectatorReconstruction.lineExtend, dif_pos present]
      · simp only [BackwardSpectatorReconstruction.lineExtend, dif_neg present]
        exact same line present
    · rfl
  exact congrArg (RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule
    R.sourceWellFormed.linePathWellFormed p) histories

/-- Restore every original line and signed clock from the OWN core raw state
and the SAME original omitted phase tuple, keeping ALL original fixed TOP
coordinates. The zero placeholder fills retained TOP coordinates only;
coreRawRestore is proved pointwise independent of those placeholders. -/
def coreNativeRestore {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount)
    (fixed : FixedTopPhase d source.incidence)
    (spectator : SpectatorTopLine R → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  coreRawRestore R schedule ownSchedule p sameCounts (coreAssembleTop R fixed 0 spectator) state


private theorem coreAssembleTop_spectator {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence)
    (other : ComplementTopPhase d R.targetWellFormed.linePathWellFormed)
    (spectator : SpectatorTopLine R → PhasePoint d) (line : SpectatorTopLine R) :
    coreAssembleTop R fixed other spectator line.val.val = spectator line := by
  have original := (topSplit (d := d) R.sourceWellFormed.linePathWellFormed).apply_symm_apply
    (fixed, (coreComplementSplit R).symm (other, spectator))
  rw [topSplit_apply] at original
  have read := congrFun (congrArg Prod.snd original) line.val
  have split := (coreComplementSplit (d := d) R).apply_symm_apply (other, spectator)
  have named := congrFun (congrArg Prod.snd split) line
  exact read.trans named

private theorem coreAssembleTop_omitted {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence)
    (other : ComplementTopPhase d R.targetWellFormed.linePathWellFormed)
    (spectator : SpectatorTopLine R → PhasePoint d)
    (line : source.incidence.Line) (omitted : line ∉ Set.range (lines R)) :
    coreAssembleTop R fixed other spectator line = coreAssembleTop R fixed 0 spectator line := by
  by_cases hfixed : (R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf line).val ∈
      source.incidence.fixedEndEdges
  · have read (small : ComplementTopPhase d R.targetWellFormed.linePathWellFormed) :
        coreAssembleTop R fixed small spectator line =
        fixed ⟨R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf line, hfixed⟩ := by
      have original := (topSplit (d := d) R.sourceWellFormed.linePathWellFormed).apply_symm_apply
        (fixed, (coreComplementSplit R).symm (small, spectator))
      rw [topSplit_apply] at original
      have named := congrFun (congrArg Prod.fst original)
        ⟨R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf line, hfixed⟩
      change coreAssembleTop R fixed small spectator
        (source.incidence.lineOfEdge (R.sourceWellFormed.linePathWellFormed.lineEnds.topEndOf line).val) = _
        at named
      rw [R.sourceWellFormed.linePathWellFormed.lineEnds.lineOfEdge_topEndOf] at named
      exact named
    exact (read other).trans (read 0).symm
  · let index : SpectatorTopLine R := ⟨⟨line, hfixed⟩, omitted⟩
    exact (coreAssembleTop_spectator R fixed other spectator index).trans
      (coreAssembleTop_spectator R fixed 0 spectator index).symm

private theorem measurable_coreAssembleTop {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence) :
    Measurable (fun pair : ComplementTopPhase d R.targetWellFormed.linePathWellFormed ×
      (SpectatorTopLine R → PhasePoint d) => coreAssembleTop R fixed pair.1 pair.2) := by
  exact (topSplit (d := d) R.sourceWellFormed.linePathWellFormed).symm.measurable.comp
    (measurable_const.prodMk (coreComplementSplit (d := d) R).symm.measurable)

private theorem measurable_coreNativeRestore_joint {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount)
    (fixed : FixedTopPhase d source.incidence) :
    Measurable (fun pair : (SpectatorTopLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      coreNativeRestore R schedule ownSchedule p sameCounts fixed pair.1 pair.2) := by
  let raw : Definition73LinePhaseConfiguration d source.incidence ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence :=
    fun pair => coreRawRestore (d := d) R schedule ownSchedule p sameCounts pair.1 pair.2
  let input : (SpectatorTopLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73LinePhaseConfiguration d source.incidence ×
        Definition73AllEdgeRealAssociatedVariables d target.incidence :=
    fun pair => (coreAssembleTop (d := d) R fixed 0 pair.1, pair.2)
  have hraw : Measurable raw := measurable_coreRawRestore_joint
    (source := source) (target := target) (components := components) (d := d)
    R schedule ownSchedule p sameCounts
  have hfst : Measurable (fun pair : (SpectatorTopLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence => pair.1) := measurable_fst
  have hzero : Measurable (coreAssembleTop (d := d) R fixed 0) :=
    (measurable_coreAssembleTop (d := d) R fixed).of_uncurry_left
      (f := coreAssembleTop (d := d) R fixed) (x := 0)
  have htop := hzero.comp hfst
  have hs : Measurable (fun pair : (SpectatorTopLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence => pair.2) := measurable_snd
  have hinput : Measurable input := htop.prodMk hs
  have reader : (fun pair : (SpectatorTopLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      coreNativeRestore (d := d) R schedule ownSchedule p sameCounts fixed pair.1 pair.2) =
      raw ∘ input := rfl
  rw [reader]
  exact hraw.comp hinput

private theorem component_native_integral {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedTopPhase d source.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule R.sourceWellFormed.linePathWellFormed
      p epsilon fixed) =
    ∫⁻ spectator : SpectatorTopLine R → PhasePoint d,
      ∫⁻ state, Q (coreNativeRestore R schedule (inheritedSchedule R allAtoms schedule) p
        (counts R allAtoms) fixed spectator state)
        ∂retainedFixedTopKernel (inheritedSchedule R allAtoms schedule) R.targetWellFormed.linePathWellFormed
          (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
          epsilon (coreFixedInput R fixed) := by
  let ownSchedule := inheritedSchedule R allAtoms schedule
  let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
  let ownKernel := backwardRegularStateKernel (d := d) ownSchedule
    R.targetWellFormed.linePathWellFormed ownP epsilon
  let originalKernel := backwardRegularStateKernel (d := d) schedule
    R.sourceWellFormed.linePathWellFormed p epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) ownSchedule
    R.targetWellFormed.linePathWellFormed ownP epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (ComplementTopPhase d R.targetWellFormed.linePathWellFormed)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (SpectatorTopLine R → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let inner : ComplementTopPhase d R.sourceWellFormed.linePathWellFormed → ℝ≥0∞ :=
    fun other => ∫⁻ state, Q state ∂originalKernel ((topSplit R.sourceWellFormed.linePathWellFormed).symm
      (fixed, other))
  have hinner : Measurable inner := hQ.lintegral_kernel.comp
    ((topSplit R.sourceWellFormed.linePathWellFormed).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have inverseVolume := (measurePreserving_coreComplementSplit (d := d) R).symm
    (coreComplementSplit (d := d) R)
  calc
    _ = ∫⁻ other, inner other := lintegral_retainedFixedTopKernel _ _ _ _ _ hQ
    _ = ∫⁻ pair, inner ((coreComplementSplit R).symm pair)
        ∂(volume : Measure (ComplementTopPhase d R.targetWellFormed.linePathWellFormed)).prod
          (volume : Measure (SpectatorTopLine R → PhasePoint d)) :=
      (inverseVolume.lintegral_comp hinner).symm
    _ = ∫⁻ spectator : SpectatorTopLine R → PhasePoint d,
        ∫⁻ other : ComplementTopPhase d R.targetWellFormed.linePathWellFormed,
          inner ((coreComplementSplit R).symm (other, spectator)) :=
      lintegral_prod_symm _ (hinner.comp (coreComplementSplit R).symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro spectator
      have hm := measurable_coreNativeRestore_joint (d := d) R schedule ownSchedule p (counts R allAtoms) fixed
      have htest : Measurable (fun state => Q
          (coreNativeRestore R schedule ownSchedule p (counts R allAtoms) fixed spectator state)) :=
        hQ.comp hm.of_uncurry_left
      rw [lintegral_retainedFixedTopKernel ownSchedule R.targetWellFormed.linePathWellFormed ownP
        epsilon (coreFixedInput R fixed) htest]
      apply lintegral_congr
      intro other
      have complete := complete_backward_source R allAtoms schedule p epsilon
        (coreAssembleTop R fixed other spectator)
      have restoreMeasurable := measurable_coreRawRestore (d := d) R schedule ownSchedule p
        (counts R allAtoms) (coreAssembleTop R fixed other spectator)
      change (∫⁻ state, Q state ∂originalKernel (coreAssembleTop R fixed other spectator)) = _
      rw [complete, lintegral_map hQ restoreMeasurable, coreAssembleTop_restrict]
      apply lintegral_congr
      intro state
      exact congrArg Q (coreRawRestore_congr_omitted R schedule ownSchedule p (counts R allAtoms)
        (coreAssembleTop R fixed other spectator) (coreAssembleTop R fixed 0 spectator)
        (coreAssembleTop_omitted R fixed other spectator) state)

/-- The actual native source conclusion below: every supplied original fixed
TOP tuple uses literal original spectator volume, scalar one, and the OWN
core retained kernel at its actual inherited fixed inputs, before SAME Q. -/
def nativeRawSourceIdentity {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (ownSchedule : target.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (sameCounts : source.incidence.atomCount = target.incidence.atomCount) : Prop :=
  ∀ (epsilon : ℝ) (fixed : FixedTopPhase d source.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞),
    Measurable Q →
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule R.sourceWellFormed.linePathWellFormed p epsilon fixed) =
    ∫⁻ spectator : SpectatorTopLine R → PhasePoint d,
      ∫⁻ state, Q (coreNativeRestore R schedule ownSchedule p sameCounts fixed spectator state)
        ∂retainedFixedTopKernel ownSchedule R.targetWellFormed.linePathWellFormed
          (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
          epsilon (coreFixedInput R fixed)

/-- The SAME actual free33A preserves its COMPLETE original native input,
including its literal empty spectators. At EVERY original fixed TOP tuple,
the independently-defined OWN core retained source and scalar-one spectator
volume evaluate the SAME complete Q. No source-law or target-bound premise. -/
theorem actual_free_thirtyThreeA_native_complete_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    ∃ component : free.incidence.MoleculeComponent,
      let core := componentRestrictionData free freeWf {component}
      let R := canonicalComponentRestrictionRealization freeWf {component}
      core.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
      core.incidence.IsRegular ∧ core.incidence.edgeCount = 7 ∧
      (∀ edge : core.incidence.Edge, core.incidence.edgeForm edge ≠ .emptyEnd) ∧
      (∀ line : SpectatorTopLine R,
        free.incidence.edgeForm (freeWf.linePathWellFormed.lineEnds.topEndOf line.val.val).val = .emptyEnd) ∧
      ∃ sameCounts : free.incidence.atomCount = core.incidence.atomCount,
      ∀ schedule : free.incidence.Definition73AtomLinearization,
      ∃ ownSchedule : core.incidence.Definition73AtomLinearization,
      ∀ (p : free.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ),
        nativeRawSourceIdentity (source := free) (target := core) (components := {component})
          (d := d) R schedule ownSchedule p sameCounts := by
  intro free freeWf
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨anchor, allAtoms, coreShape⟩ := q1217_actual_pair_component_shape free freeWf freeRegular freeShape
  let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts anchor
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have coreRegular := isRegular_of_componentRestriction R freeRegular
  have seven := ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
    free freeWf component coreShape coreRegular
  have noEmpty := (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty _
    R.targetWellFormed.linePathWellFormed R.targetWellFormed.parentAcyclic coreRegular
    R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts coreShape).mp seven
  refine ⟨component, coreShape, coreRegular, seven, noEmpty,
    (fun line => omitted_top_empty R allAtoms line.val.val line.property), counts R allAtoms, ?_⟩
  intro schedule
  refine ⟨inheritedSchedule R allAtoms schedule, ?_⟩
  intro p d epsilon fixed Q hQ
  exact component_native_integral (d := d) R allAtoms schedule p epsilon fixed Q hQ


private theorem all_fixed_retained {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (edge : Definition73FixedEdge source.incidence) :
    edge.val ∈ source.edgesInMoleculeComponents components := by
  have nonempty : source.incidence.edgeForm edge.val ≠ .emptyEnd := by
    rw [(source.incidence.mem_fixedEndEdges edge.val).mp edge.property]
    decide
  obtain ⟨port, incident⟩ := (source.incidence.edge_ne_emptyEnd_iff_exists_port
    R.sourceWellFormed.linePathWellFormed edge.val).mp nonempty
  exact R.edge_mem_of_atom_mem (allAtoms (source.incidence.portAtom port))
    ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, incident⟩)

private def coreFixedEdgeEquiv {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components) :
    Definition73FixedEdge source.incidence ≃ Definition73FixedEdge target.incidence where
  toFun edge := ⟨R.edgeEquiv ⟨edge.val, all_fixed_retained R allAtoms edge⟩, by
    rw [target.incidence.mem_fixedEndEdges, R.edgeForm_map]
    exact (source.incidence.mem_fixedEndEdges edge.val).mp edge.property⟩
  invFun edge := ⟨(R.edgeEquiv.symm edge.val).val, by
    rw [source.incidence.mem_fixedEndEdges, ← R.edgeForm_map, Equiv.apply_symm_apply]
    exact (target.incidence.mem_fixedEndEdges edge.val).mp edge.property⟩
  left_inv edge := by
    apply Subtype.ext
    change (R.edgeEquiv.symm (R.edgeEquiv ⟨edge.val, all_fixed_retained R allAtoms edge⟩)).val = edge.val
    exact congrArg (fun value : ComponentRestrictionEdge source components => value.val)
      (R.edgeEquiv.symm_apply_apply _)
  right_inv edge := by
    apply Subtype.ext
    exact R.edgeEquiv.apply_symm_apply edge.val

private def coreFixedChart {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components) :
    Definition73FixedPhaseConfiguration d source.incidence ≃ᵐ
      Definition73FixedPhaseConfiguration d target.incidence :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) (coreFixedEdgeEquiv R allAtoms)

private theorem coreFixedChart_reader {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    coreFixedChart R allAtoms (definition73RestrictFixedPhase d source.incidence state.1) =
      definition73RestrictFixedPhase d target.incidence
        (R.pullbackAllEdgeRealAssociatedState state).1 := by
  funext edge
  obtain ⟨original, rfl⟩ := (coreFixedEdgeEquiv R allAtoms).surjective edge
  change MeasurableEquiv.piCongrLeft (fun _ : Definition73FixedEdge target.incidence => PhasePoint d)
    (coreFixedEdgeEquiv R allAtoms) (definition73RestrictFixedPhase d source.incidence state.1)
    (coreFixedEdgeEquiv R allAtoms original) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  change state.1 original.val = state.1
    (R.edgeEquiv.symm (R.edgeEquiv ⟨original.val, all_fixed_retained R allAtoms original⟩)).val
  rw [Equiv.symm_apply_apply]

private theorem historyRestrict_extend {M N : RawIncidence} {d : ℕ}
    (e : N.Line ↪ M.Line) (sourcePath : M.LinePathWellFormed)
    (targetPath : N.LinePathWellFormed) (count : ℕ)
    (top : Definition73LinePhaseConfiguration d M)
    (history : Definition73GrowingHistoryPrefix d N count) :
    historyRestrict e sourcePath targetPath count
      (BackwardSpectatorReconstruction.historyExtend e sourcePath targetPath count top history) =
        history := by
  apply Prod.ext
  · change (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).symm
      (lineRestrict e ((definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d)
        ((definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).symm
          (BackwardSpectatorReconstruction.lineExtend e top
            (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d history.1))))) = history.1
    rw [MeasurableEquiv.apply_symm_apply,
      BackwardSpectatorReconstruction.lineRestrict_lineExtend,
      MeasurableEquiv.symm_apply_apply]
  · rfl

private theorem terminalDecode_encode {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (count : ℕ) (same : count = M.atomCount)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    terminalDecode schedule path p count same (terminalEncode schedule path p count same state) = state := by
  subst count
  change (RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule path p)
    ((RegularJointBackwardAssembly.terminalStateMeasurableEquiv schedule path p).symm state) = state
  exact MeasurableEquiv.apply_symm_apply _ state

private theorem coreRawRestore_pullback {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    R.pullbackAllEdgeRealAssociatedState
      (coreRawRestore R schedule (inheritedSchedule R allAtoms schedule) p (counts R allAtoms) top state) = state := by
  have same := decoder_restrict R allAtoms schedule p
    (BackwardSpectatorReconstruction.historyExtend (lines R)
      R.sourceWellFormed.linePathWellFormed R.targetWellFormed.linePathWellFormed
      source.incidence.atomCount top
      (terminalEncode (inheritedSchedule R allAtoms schedule) R.targetWellFormed.linePathWellFormed
        (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val))
        source.incidence.atomCount (counts R allAtoms) state))
  rw [historyRestrict_extend, terminalDecode_encode] at same
  exact same.symm

private abbrev OmittedLine {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :=
  {line : source.incidence.Line // line ∉ Set.range (lines R)}

private def retainedLineEquiv {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    {line : source.incidence.Line // line ∈ Set.range (lines R)} ≃ target.incidence.Line :=
  (Equiv.ofInjective (lines R) (lines R).injective).symm

private def coreTopSplit {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    Definition73LinePhaseConfiguration d source.incidence ≃ᵐ
      Definition73LinePhaseConfiguration d target.incidence × (OmittedLine R → PhasePoint d) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : source.incidence.Line => PhasePoint d)
    (fun line => line ∈ Set.range (lines R))).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : target.incidence.Line => PhasePoint d)
        (retainedLineEquiv R))
      (MeasurableEquiv.refl (OmittedLine R → PhasePoint d)))

private theorem coreTopSplit_apply {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (top : Definition73LinePhaseConfiguration d source.incidence) :
    coreTopSplit R top = (lineRestrict (lines R) top, fun line => top line.val) := by
  apply Prod.ext
  · funext line
    let retained : {line : source.incidence.Line // line ∈ Set.range (lines R)} :=
      ⟨lines R line, ⟨line, rfl⟩⟩
    have named : retainedLineEquiv R retained = line :=
      (Equiv.ofInjective (lines R) (lines R).injective).symm_apply_apply line
    have reader := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : target.incidence.Line => PhasePoint d)
      (retainedLineEquiv R) (fun original => top original.val) retained
    rw [named] at reader
    exact reader
  · rfl

private theorem coreTopSplit_volume {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    MeasurePreserving (coreTopSplit (d := d) R)
      (volume : Measure (Definition73LinePhaseConfiguration d source.incidence))
      ((volume : Measure (Definition73LinePhaseConfiguration d target.incidence)).prod
        (volume : Measure (OmittedLine R → PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Fintype {line : source.incidence.Line // line ∈ Set.range (lines R)} := Subtype.fintype _
  letI : Fintype (OmittedLine R) := Subtype.fintype _
  letI : SigmaFinite (volume : Measure
      ({line : source.incidence.Line // line ∈ Set.range (lines R)} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (OmittedLine R → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : source.incidence.Line => PhasePoint d) (fun line => line ∈ Set.range (lines R))
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : target.incidence.Line => PhasePoint d) (retainedLineEquiv R)
  exact (reindex.prod (MeasurePreserving.id (volume : Measure (OmittedLine R → PhasePoint d)))).comp split

private theorem coreTopSplit_omitted {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (coreTop : Definition73LinePhaseConfiguration d target.incidence)
    (spectator : OmittedLine R → PhasePoint d)
    (line : source.incidence.Line) (omitted : line ∉ Set.range (lines R)) :
    (coreTopSplit R).symm (coreTop, spectator) line = spectator ⟨line, omitted⟩ := by
  have read := (coreTopSplit (d := d) R).apply_symm_apply (coreTop, spectator)
  rw [coreTopSplit_apply] at read
  exact congrFun (congrArg Prod.snd read) ⟨line, omitted⟩

private def allFixedRestore {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (spectator : OmittedLine R → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  coreRawRestore R schedule (inheritedSchedule R allAtoms schedule) p (counts R allAtoms)
    ((coreTopSplit R).symm (0, spectator)) state

private theorem measurable_allFixedRestore {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : (OmittedLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      allFixedRestore R allAtoms schedule p pair.1 pair.2) := by
  let assemble : Definition73LinePhaseConfiguration d target.incidence →
      (OmittedLine R → PhasePoint d) → Definition73LinePhaseConfiguration d source.incidence :=
    fun top spectator => (coreTopSplit (d := d) R).symm (top, spectator)
  have ha : Measurable (Function.uncurry assemble) := (coreTopSplit (d := d) R).symm.measurable
  let scaffold : (OmittedLine R → PhasePoint d) →
      Definition73LinePhaseConfiguration d source.incidence := assemble 0
  have hs : Measurable scaffold := ha.of_uncurry_left (f := assemble) (x := 0)
  have hf : Measurable (fun pair : (OmittedLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence => pair.1) := measurable_fst
  have ht : Measurable (fun pair : (OmittedLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence => scaffold pair.1) := hs.comp hf
  have hx : Measurable (fun pair : (OmittedLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence => pair.2) := measurable_snd
  have input := ht.prodMk hx
  let raw : Definition73LinePhaseConfiguration d source.incidence ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d source.incidence :=
    fun pair => coreRawRestore R schedule (inheritedSchedule R allAtoms schedule) p
      (counts R allAtoms) pair.1 pair.2
  have hr : Measurable raw := measurable_coreRawRestore_joint (d := d) R schedule
    (inheritedSchedule R allAtoms schedule) p (counts R allAtoms)
  have reader : (fun pair : (OmittedLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      allFixedRestore R allAtoms schedule p pair.1 pair.2) =
    raw ∘ (fun pair => (scaffold pair.1, pair.2)) := rfl
  rw [reader]
  exact hr.comp input

private theorem allFixedRestore_reader {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (spectator : OmittedLine R → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    definition73RestrictFixedPhase d source.incidence (allFixedRestore R allAtoms schedule p spectator state).1 =
      (coreFixedChart R allAtoms).symm (definition73RestrictFixedPhase d target.incidence state.1) := by
  apply (coreFixedChart R allAtoms).injective
  rw [coreFixedChart_reader, MeasurableEquiv.apply_symm_apply]
  exact congrArg (fun value => definition73RestrictFixedPhase d target.incidence value.1)
    (coreRawRestore_pullback R allAtoms schedule p _ state)


private theorem component_full_native_integral {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫⁻ spectator : OmittedLine R → PhasePoint d,
        ∫⁻ state, Q (allFixedRestore R allAtoms schedule p spectator state)
          ∂(inheritedSchedule R allAtoms schedule).definition73ScheduledRegularJointMeasure
            (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)) epsilon := by
  let ownSchedule := inheritedSchedule R allAtoms schedule
  let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
  let original := backwardRegularStateKernel (d := d) schedule R.sourceWellFormed.linePathWellFormed p epsilon
  let own := backwardRegularStateKernel (d := d) ownSchedule R.targetWellFormed.linePathWellFormed ownP epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) schedule
    R.sourceWellFormed.linePathWellFormed p epsilon
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) ownSchedule
    R.targetWellFormed.linePathWellFormed ownP epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d target.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (OmittedLine R → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let inner := fun top : Definition73LinePhaseConfiguration d source.incidence =>
    ∫⁻ state, Q state ∂original top
  have hi : Measurable inner := hQ.lintegral_kernel
  have inverseVolume := (coreTopSplit_volume (d := d) R).symm (coreTopSplit R)
  calc
    _ = ∫⁻ top, inner top := by
      rw [regularJointMeasure_eq_backwardRegularStateKernel_comp schedule
        R.sourceWellFormed.linePathWellFormed p hd positive]
      exact Measure.lintegral_bind original.aemeasurable hQ.aemeasurable
    _ = ∫⁻ pair, inner ((coreTopSplit R).symm pair)
        ∂(volume : Measure (Definition73LinePhaseConfiguration d target.incidence)).prod
          (volume : Measure (OmittedLine R → PhasePoint d)) :=
      (inverseVolume.lintegral_comp hi).symm
    _ = ∫⁻ spectator : OmittedLine R → PhasePoint d,
        ∫⁻ top : Definition73LinePhaseConfiguration d target.incidence,
          inner ((coreTopSplit R).symm (top, spectator)) :=
      lintegral_prod_symm _ (hi.comp (coreTopSplit R).symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro spectator
      have hm : Measurable (allFixedRestore (d := d) R allAtoms schedule p spectator) :=
        (measurable_allFixedRestore (d := d) R allAtoms schedule p).of_uncurry_left
          (f := allFixedRestore R allAtoms schedule p) (x := spectator)
      have htest : Measurable (fun state => Q (allFixedRestore R allAtoms schedule p spectator state)) := hQ.comp hm
      rw [regularJointMeasure_eq_backwardRegularStateKernel_comp ownSchedule
        R.targetWellFormed.linePathWellFormed ownP hd positive]
      rw [Measure.lintegral_bind own.aemeasurable htest.aemeasurable]
      apply lintegral_congr
      intro top
      have complete := complete_backward_source (d := d) R allAtoms schedule p epsilon
        ((coreTopSplit R).symm (top, spectator))
      have hr := measurable_coreRawRestore (d := d) R schedule ownSchedule p (counts R allAtoms)
        ((coreTopSplit R).symm (top, spectator))
      change (∫⁻ state, Q state ∂original ((coreTopSplit R).symm (top, spectator))) = _
      rw [complete, lintegral_map hQ hr]
      have split := (coreTopSplit (d := d) R).apply_symm_apply (top, spectator)
      rw [coreTopSplit_apply] at split
      have coreRead : lineRestrict (lines R) ((coreTopSplit R).symm (top, spectator)) = top :=
        congrArg Prod.fst split
      rw [coreRead]
      apply lintegral_congr
      intro state
      exact congrArg Q (coreRawRestore_congr_omitted R schedule ownSchedule p (counts R allAtoms)
        ((coreTopSplit R).symm (top, spectator)) ((coreTopSplit R).symm (0, spectator))
        (fun line omitted => (coreTopSplit_omitted R top spectator line omitted).trans
          (coreTopSplit_omitted R 0 spectator line omitted).symm) state)

private instance omittedPhase_sigmaFinite {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) :
    SigmaFinite (volume : Measure (OmittedLine R → PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private def wholeAllFixedKernel {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (core : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence)) :
    Kernel (Definition73FixedPhaseConfiguration d source.incidence)
      (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
  ((Kernel.const (Definition73FixedPhaseConfiguration d source.incidence)
      (volume : Measure (OmittedLine R → PhasePoint d))) ⊗ₖ
    core.comap (fun pair : Definition73FixedPhaseConfiguration d source.incidence ×
      (OmittedLine R → PhasePoint d) => coreFixedChart R allAtoms pair.1)
      ((coreFixedChart R allAtoms).measurable.comp measurable_fst)).map
    (fun pair => allFixedRestore R allAtoms schedule p pair.1 pair.2)

private theorem wholeAllFixedKernel_sfinite {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (core : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence)) [IsSFiniteKernel core] :
    IsSFiniteKernel (wholeAllFixedKernel R allAtoms schedule p core) := by
  unfold wholeAllFixedKernel
  infer_instance

private theorem wholeAllFixedKernel_lintegral {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (core : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence)) [IsSFiniteKernel core]
    (fixed : Definition73FixedPhaseConfiguration d source.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂wholeAllFixedKernel R allAtoms schedule p core fixed) =
      ∫⁻ spectator : OmittedLine R → PhasePoint d,
        ∫⁻ state, Q (allFixedRestore R allAtoms schedule p spectator state)
          ∂core (coreFixedChart R allAtoms fixed) := by
  rw [wholeAllFixedKernel, Kernel.lintegral_map _
    (measurable_allFixedRestore R allAtoms schedule p) fixed hQ]
  exact Kernel.lintegral_compProd _ _ fixed
    (hQ.comp (measurable_allFixedRestore R allAtoms schedule p))

private theorem wholeAllFixedKernel_source {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (core : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence)) [IsSFiniteKernel core]
    (law : ∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞, Measurable T →
      (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
        ∂(inheritedSchedule R allAtoms schedule).definition73ScheduledRegularJointMeasure
          (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)) epsilon) =
        ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂core fixed ∂volume)
    (T : Definition73FixedPhaseConfiguration d source.incidence ×
      Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞) (hT : Measurable T) :
    (∫⁻ state, T (definition73RestrictFixedPhase d source.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫⁻ fixed, ∫⁻ state, T (fixed, state)
        ∂wholeAllFixedKernel R allAtoms schedule p core fixed ∂volume := by
  let chart := coreFixedChart (d := d) R allAtoms
  let Q := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
    T (definition73RestrictFixedPhase d source.incidence state.1, state)
  have hQ : Measurable Q := hT.comp
    (((measurable_definition73RestrictFixedPhase d source.incidence).comp measurable_fst).prodMk measurable_id)
  have hm : Measurable (fun pair : (OmittedLine R → PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      allFixedRestore R allAtoms schedule p pair.1 pair.2) :=
    measurable_allFixedRestore (d := d) R allAtoms schedule p
  let test := fun input : (Definition73FixedPhaseConfiguration d target.incidence ×
      (OmittedLine R → PhasePoint d)) × Definition73AllEdgeRealAssociatedVariables d target.incidence =>
    T (chart.symm input.1.1, allFixedRestore R allAtoms schedule p input.1.2 input.2)
  let restoreInput : (Definition73FixedPhaseConfiguration d target.incidence ×
      (OmittedLine R → PhasePoint d)) × Definition73AllEdgeRealAssociatedVariables d target.incidence →
      (OmittedLine R → PhasePoint d) × Definition73AllEdgeRealAssociatedVariables d target.incidence :=
    fun input => (input.1.2, input.2)
  have hri : Measurable restoreInput := measurable_fst.snd.prodMk measurable_snd
  let boundaryInput : (Definition73FixedPhaseConfiguration d target.incidence ×
      (OmittedLine R → PhasePoint d)) × Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73FixedPhaseConfiguration d source.incidence := fun input => chart.symm input.1.1
  have hbi : Measurable boundaryInput := chart.symm.measurable.comp measurable_fst.fst
  have hrv : Measurable (fun input => allFixedRestore R allAtoms schedule p
      (restoreInput input).1 (restoreInput input).2) := hm.comp hri
  have hmap := hbi.prodMk hrv
  have ht : Measurable test := hT.comp hmap
  let inner := fun pair : Definition73FixedPhaseConfiguration d target.incidence ×
      (OmittedLine R → PhasePoint d) => ∫⁻ state, test (pair, state) ∂core pair.1
  have hi : Measurable inner := ht.lintegral_kernel_prod_right'
    (κ := core.comap Prod.fst measurable_fst)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have preserving := volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge target.incidence => PhasePoint d) (coreFixedEdgeEquiv R allAtoms)
  have boundaryMeas : Measurable (fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
      ∫⁻ spectator : OmittedLine R → PhasePoint d, inner (fixed, spectator)) := hi.lintegral_prod_right'
  calc
    _ = ∫⁻ spectator : OmittedLine R → PhasePoint d,
        ∫⁻ state, Q (allFixedRestore R allAtoms schedule p spectator state)
          ∂(inheritedSchedule R allAtoms schedule).definition73ScheduledRegularJointMeasure
            (fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)) epsilon :=
      component_full_native_integral R allAtoms schedule p hd positive Q hQ
    _ = ∫⁻ spectator : OmittedLine R → PhasePoint d,
        ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence, inner (fixed, spectator) := by
      apply lintegral_congr
      intro spectator
      have hs : Measurable (allFixedRestore (d := d) R allAtoms schedule p spectator) :=
        hm.of_uncurry_left (f := allFixedRestore R allAtoms schedule p) (x := spectator)
      have hsection : Measurable (fun pair : Definition73FixedPhaseConfiguration d target.incidence ×
          Definition73AllEdgeRealAssociatedVariables d target.incidence =>
          T (chart.symm pair.1, allFixedRestore R allAtoms schedule p spectator pair.2)) :=
        hT.comp ((chart.symm.measurable.comp measurable_fst).prodMk (hs.comp measurable_snd))
      have each := law _ hsection
      refine Eq.trans ?_ each
      apply lintegral_congr
      intro state
      exact congrArg (fun fixed => T (fixed, allFixedRestore R allAtoms schedule p spectator state))
        (allFixedRestore_reader R allAtoms schedule p spectator state)
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
        ∫⁻ spectator : OmittedLine R → PhasePoint d, inner (fixed, spectator) :=
      (lintegral_lintegral_swap (f := fun fixed spectator => inner (fixed, spectator)) hi.aemeasurable).symm
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d source.incidence,
        ∫⁻ spectator : OmittedLine R → PhasePoint d, inner (chart fixed, spectator) :=
      (preserving.lintegral_comp boundaryMeas).symm
    _ = _ := by
      apply lintegral_congr
      intro fixed
      have hsection : Measurable (fun state => T (fixed, state)) :=
        hT.comp (measurable_const.prodMk measurable_id)
      rw [wholeAllFixedKernel_lintegral R allAtoms schedule p core fixed hsection]
      apply lintegral_congr
      intro spectator
      apply lintegral_congr
      intro state
      change T (chart.symm (chart fixed), _) = _
      rw [MeasurableEquiv.symm_apply_apply]

private theorem allFixedRestore_contact {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (spectator : OmittedLine R → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (contacts : ∀ atom : target.incidence.Atom, state ∈
      (R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)).definition73RegularContactStateSet epsilon) :
    ∀ atom : source.incidence.Atom,
      allFixedRestore R allAtoms schedule p spectator state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  intro atom
  let retained : ComponentRestrictionAtom source components := ⟨atom, allAtoms atom⟩
  let ownAtom := R.atomEquiv retained
  have name : (R.atomEquiv.symm ownAtom).val = atom :=
    congrArg Subtype.val (R.atomEquiv.symm_apply_apply retained)
  have each := R.definition73RegularContactStateSet_pullback_iff
    (R.targetAtomBranchPresentation (p (R.atomEquiv.symm ownAtom).val))
    (p (R.atomEquiv.symm ownAtom).val)
    (allFixedRestore R allAtoms schedule p spectator state) epsilon
  have recover := coreRawRestore_pullback R allAtoms schedule p
    ((coreTopSplit R).symm (0, spectator)) state
  change R.pullbackAllEdgeRealAssociatedState (allFixedRestore R allAtoms schedule p spectator state) = state at recover
  rw [recover] at each
  exact name ▸ each.mp (contacts ownAtom)

private theorem wholeAllFixedKernel_ae_readback {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (allAtoms : ∀ a, a ∈ source.atomsInMoleculeComponents components)
    (schedule : source.incidence.Definition73AtomLinearization)
    (p : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (core : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
      (Definition73AllEdgeRealAssociatedVariables d target.incidence)) [IsSFiniteKernel core]
    (readback : ∀ fixed, ∀ᵐ state ∂core fixed,
      definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
      ∀ atom : target.incidence.Atom, state ∈
        (R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)).definition73RegularContactStateSet epsilon)
    (fixed : Definition73FixedPhaseConfiguration d source.incidence) :
    ∀ᵐ state ∂wholeAllFixedKernel R allAtoms schedule p core fixed,
      definition73RestrictFixedPhase d source.incidence state.1 = fixed ∧
      ∀ atom : source.incidence.Atom, state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  have hcontact : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      ∀ atom : source.incidence.Atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon
  have hset : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
      definition73RestrictFixedPhase d source.incidence state.1 = fixed ∧
      ∀ atom : source.incidence.Atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} :=
    (measurableSet_eq_fun ((measurable_definition73RestrictFixedPhase d source.incidence).comp measurable_fst)
      measurable_const).inter hcontact
  rw [wholeAllFixedKernel, Kernel.map_apply _ (measurable_allFixedRestore R allAtoms schedule p)]
  apply (ae_map_iff (measurable_allFixedRestore R allAtoms schedule p).aemeasurable hset).mpr
  apply Kernel.ae_compProd_of_ae_ae (hset.preimage (measurable_allFixedRestore R allAtoms schedule p))
  apply Filter.Eventually.of_forall
  intro spectator
  change ∀ᵐ state ∂core (coreFixedChart R allAtoms fixed), _
  filter_upwards [readback (coreFixedChart R allAtoms fixed)] with state hstate
  constructor
  · rw [allFixedRestore_reader, hstate.1, MeasurableEquiv.symm_apply_apply]
  · exact allFixedRestore_contact R allAtoms schedule p epsilon spectator state hstate.2

/-- The complete actual FREE33A has its OWN native ALL-fixed source, including
mixed BOTTOM inputs and every original empty spectator. The full SAME joint
law and EACH-fiber exact original fixed/contact readback are constructed
before any test. This is not arbitrary parent EACH-root cut composition. -/
theorem actual_free_thirtyThreeA_allFixed_complete_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let _freeWf := generalCutOutputData_wellFormed data wf A true
    ∀ (schedule : free.incidence.Definition73AtomLinearization)
      (p : free.incidence.Definition73AtomBranchPresentationFamily)
      (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d free.incidence)
      (Definition73AllEdgeRealAssociatedVariables d free.incidence),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d free.incidence ×
        Definition73AllEdgeRealAssociatedVariables d free.incidence → ℝ≥0∞, Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d free.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
      ∀ fixed, ∀ᵐ state ∂K fixed,
        definition73RestrictFixedPhase d free.incidence state.1 = fixed ∧
        ∀ atom : free.incidence.Atom, state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  intro free freeWf schedule p d hd epsilon positive
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨anchor, allAtoms, coreShape⟩ := q1217_actual_pair_component_shape free freeWf freeRegular freeShape
  let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts anchor
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have coreRegular := isRegular_of_componentRestriction R freeRegular
  let ownSchedule := inheritedSchedule R allAtoms schedule
  let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
  obtain ⟨core, finite, law, readback⟩ := q1217_actual_component_thirtyThreeA_native_contact_kernel
    free freeWf component coreShape coreRegular d hd epsilon positive ownP ownSchedule
  letI : IsSFiniteKernel core := finite
  refine ⟨wholeAllFixedKernel R allAtoms schedule p core,
    wholeAllFixedKernel_sfinite R allAtoms schedule p core, ?_, ?_⟩
  · intro T hT
    exact wholeAllFixedKernel_source R allAtoms schedule p hd positive core law T hT
  · intro fixed
    exact wholeAllFixedKernel_ae_readback R allAtoms schedule p epsilon core readback fixed


open RetainedFixedBottomDisintegration GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule

private theorem backward_source_eq_of_literal_choices {M : RawIncidence} {d : ℕ}
    (firstSchedule secondSchedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d M) :
    backwardRegularStateKernel firstSchedule path first epsilon top =
      backwardRegularStateKernel secondSchedule path second epsilon top := by
  have contact (state : Definition73AllEdgeRealAssociatedVariables d M) (atom : M.Atom) :
      state ∈ (first atom).definition73RegularContactStateSet epsilon ↔
        state ∈ (second atom).definition73RegularContactStateSet epsilon := by
    rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      path (first atom) (second atom)]
  by_cases extension : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      BackwardRawTopReadback.originalTopReader path state = top ∧
        ∀ atom, state ∈ (first atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, tops, contacts⟩ := extension
    have firstLaw := Section14BackwardFixedPoint.backwardRegularStateKernel_at_contact_state
      firstSchedule path first positive state contacts
    have secondLaw := Section14BackwardFixedPoint.backwardRegularStateKernel_at_contact_state
      secondSchedule path second positive state (fun atom => (contact state atom).mp (contacts atom))
    rw [tops] at firstLaw secondLaw
    exact firstLaw.trans secondLaw.symm
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        BackwardRawTopReadback.originalTopReader path state = top ∧
          ∀ atom, state ∈ (second atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, tops, contacts⟩
      exact extension ⟨state, tops, fun atom => (contact state atom).mpr (contacts atom)⟩
    rw [Section14BackwardFixedPoint.backwardRegularStateKernel_eq_zero_of_no_contact
      firstSchedule path first positive top extension,
      Section14BackwardFixedPoint.backwardRegularStateKernel_eq_zero_of_no_contact
        secondSchedule path second positive top absent]

private theorem retained_top_source_eq_of_literal_choices {M : RawIncidence} {d : ℕ}
    (firstSchedule secondSchedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (top : FixedTopPhase d M) :
    retainedFixedTopKernel firstSchedule path first epsilon top =
      retainedFixedTopKernel secondSchedule path second epsilon top := by
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_retainedFixedTopKernel firstSchedule path first epsilon top hQ,
    lintegral_retainedFixedTopKernel secondSchedule path second epsilon top hQ]
  exact lintegral_congr fun other => by
    rw [backward_source_eq_of_literal_choices firstSchedule secondSchedule path first second
      positive ((topSplit path).symm (top, other))]

private def coreFixedFromTop {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence) :
    Definition73FixedPhaseConfiguration d target.incidence :=
  fun edge => if isTop : target.incidence.IsTopEnd edge.val then
    coreFixedInput R fixed ⟨⟨edge.val, isTop⟩, edge.property⟩ else 0

private theorem coreFixedFromTop_top {source target : MoleculeData} {d : ℕ}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (fixed : FixedTopPhase d source.incidence) :
    (fun edge : FixedTopEdge target.incidence =>
      coreFixedFromTop R fixed ⟨edge.1.1, edge.2⟩) = coreFixedInput R fixed := by
  funext edge
  simp only [coreFixedFromTop, dif_pos edge.val.property]

/-- The actual FREE33A constructs its literal core geometry before analytics.
In its actual F-bottom/G-top branch, the SAME bounded native core kernel
reconstructs EACH original FREE retained-TOP source with full Q, scalar-one
spectator volume and genuine F-bottom phase volume. No external parent
mixed-bottom source or bound on those outer volumes is claimed. -/
theorem actual_free_thirtyThreeA_oriented_complete_gain_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    ∃ component : free.incidence.MoleculeComponent,
      let core := componentRestrictionData free freeWf {component}
      let R := canonicalComponentRestrictionRealization freeWf {component}
      let coreWf := R.targetWellFormed
      core.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧
      core.incidence.IsRegular ∧ core.incidence.edgeCount = 7 ∧
      (∀ edge : core.incidence.Edge, core.incidence.edgeForm edge ≠ .emptyEnd) ∧
      (∀ line : SpectatorTopLine R,
        free.incidence.edgeForm (freeWf.linePathWellFormed.lineEnds.topEndOf line.val.val).val = .emptyEnd) ∧
      ∃ sameCounts : free.incidence.atomCount = core.incidence.atomCount,
      ∃ (F G : core.incidence.Atom)
        (firstSide secondSide : Side) (firstPort secondPort : core.incidence.Port)
        (anchored : core.incidence.Definition73AtomBranchPresentationFamily),
        F ≠ G ∧ (∀ atom : core.incidence.Atom, atom = F ∨ atom = G) ∧
        core.incidence.portAtom firstPort = F ∧ core.incidence.portAtom secondPort = G ∧
        core.incidence.portSide firstPort = firstSide ∧ core.incidence.portSide secondPort = secondSide ∧
        core.incidence.portEdge firstPort ≠ core.incidence.portEdge secondPort ∧
        (∀ edge : core.incidence.Edge, edge ∈ core.incidence.fixedEndEdges ↔
          edge = core.incidence.portEdge firstPort ∨ edge = core.incidence.portEdge secondPort) ∧
        (firstSide = .bottom → secondSide = .top →
          ∃ fixed_shape : ∀ edge : core.incidence.Edge,
            edge ∈ core.incidence.fixedEndEdges ↔
              edge = (anchored F).bottomEdgeAtSlot 0 ∨ edge = (anchored G).topEdgeAtSlot 1,
          ∀ sourceSchedule : free.incidence.Definition73AtomLinearization,
          ∃ ownSchedule : core.incidence.Definition73AtomLinearization,
          ∀ (p : free.incidence.Definition73AtomBranchPresentationFamily)
            (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      coreWf.linePathWellFormed coreWf.parentAcyclic {F} anchored
    let freePresentations := generalCutOutputBranchPresentationFamily
      core coreWf {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      core coreWf {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule core coreWf {F} true
      (originalRankWholeCutSchedule core coreWf {F} ownSchedule)
    let fixedSchedule := generalCutOutputSchedule core coreWf {F} false
      (originalRankWholeCutSchedule core coreWf {F} ownSchedule)
    let firstFixed : Definition73FixedEdge core.incidence :=
      ⟨(anchored F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d core.incidence)
        (Definition73AllEdgeRealAssociatedVariables d core.incidence),
      IsSFiniteKernel K ∧
      (∀ (fixed : FixedTopPhase d free.incidence)
          (Q : Definition73AllEdgeRealAssociatedVariables d free.incidence → ℝ≥0∞),
        Measurable Q →
        let boundaryChart := OrientedOriginalFixedPairVolume.fixedPairChart
          core coreWf F G anchored 1 fixed_shape d
        let secondFixed : Definition73FixedEdge core.incidence :=
          ⟨(anchored G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
        (∫⁻ state, Q state ∂retainedFixedTopKernel sourceSchedule
          freeWf.linePathWellFormed p epsilon fixed) =
          ∫⁻ spectator : SpectatorTopLine R → PhasePoint d,
            ∫⁻ bottom : PhasePoint d, ∫⁻ state,
              Q (coreNativeRestore R sourceSchedule ownSchedule p sameCounts fixed spectator state)
              ∂K (boundaryChart.symm (bottom, coreFixedFromTop R fixed secondFixed))
              ∂volume ∂volume) ∧
      (∀ T : Definition73FixedPhaseConfiguration d core.incidence ×
          Definition73AllEdgeRealAssociatedVariables d core.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d core.incidence state.1, state)
          ∂ownSchedule.definition73ScheduledRegularJointMeasure anchored epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
      (∀ Q : Definition73AllEdgeRealAssociatedVariables d core.incidence → ℝ≥0∞,
        Measurable Q → ∀ originalFixed,
        (∫⁻ state, Q state ∂K originalFixed) =
          ∫⁻ freeState,
            let parameters := generalCutOutputFixedParameters core coreWf {F} d false
              (generalCutFixedPhaseFromFree core coreWf {F} d originalFixed
                (definition73RestrictStarPhase d
                  (generalCutOutputData core coreWf {F} true).incidence freeState.1))
            let fixedTop : FixedTopPhase d
                (generalCutOutputData core coreWf {F} false).incidence :=
              fun edge => parameters ⟨edge.1.1, edge.2⟩
            ∫⁻ fixedState,
              Q (recoverOriginalCutPair core coreWf {F} d (freeState, fixedState))
              ∂retainedFixedTopKernel fixedSchedule
                (generalCutOutputData_wellFormed core coreWf {F} false).linePathWellFormed
                fixedPresentations epsilon fixedTop
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
              (fun _ => originalFixed firstFixed)) ∧
      (∀ originalFixed : Definition73FixedPhaseConfiguration d core.incidence,
        ∀ Q : Definition73AllEdgeRealAssociatedVariables d core.incidence → ℝ≥0∞,
          Measurable Q →
          let originalTop : FixedTopPhase d core.incidence :=
            fun edge => originalFixed ⟨edge.1.1, edge.2⟩
          let boundaryChart := OrientedOriginalFixedPairVolume.fixedPairChart
            core coreWf F G anchored 1 fixed_shape d
          let secondFixed : Definition73FixedEdge core.incidence :=
            ⟨(anchored G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
          (∫⁻ state, Q state ∂retainedFixedTopKernel ownSchedule
            coreWf.linePathWellFormed anchored epsilon originalTop) =
            ∫⁻ bottom : PhasePoint d, ∫⁻ state, Q state
              ∂K (boundaryChart.symm (bottom, originalFixed secondFixed)) ∂volume) ∧
      (∀ (tau : PositiveLayerWidth)
          (Q : Definition73AllEdgeRealAssociatedVariables d core.incidence → ℝ), Measurable Q →
        ∀ (B R : ℝ), 0 ≤ R → (∀ state, |Q state| ≤ B) →
          (∀ state, Q state ≠ 0 →
            (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain core.layers tau) →
          let factor := definition73AssociatedEpsilonFactor d core.incidence epsilon
          let coefficient := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
            (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
            ENNReal.ofReal (tau.1 : ℝ)
          ∀ fixed, Integrable Q (K fixed) ∧
            ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed) ≤ coefficient ∧
            |factor * ∫ state, Q state ∂K fixed| ≤ coefficient.toReal) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d core.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
          ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d core.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              (∀ edge : core.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain core.layers tau) →
            (core.layers.atomLayer F ≠ core.layers.atomLayer G ∨
              ∀ state, Q state ≠ 0 →
                (epsilon ^ (1 - upsilon) ≤
                  max ‖(state.1 ((anchored F).bottomEdgeAtSlot 0)).1 -
                      (state.1 ((anchored G).topEdgeAtSlot 1)).1‖
                    ‖(state.1 ((anchored F).bottomEdgeAtSlot 0)).2 -
                      (state.1 ((anchored G).topEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let output := fun fixed => definition73AssociatedEpsilonFactor d core.incidence epsilon *
              ∫ state, Q state ∂K fixed
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d core.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound) := by
  intro free freeWf
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨anchor, allAtoms, coreShape⟩ := q1217_actual_pair_component_shape free freeWf freeRegular freeShape
  let component := free.incidence.moleculeComponentOfAtom freeWf.atomsHaveTwoBottomPorts anchor
  let core := componentRestrictionData free freeWf {component}
  let R := canonicalComponentRestrictionRealization freeWf {component}
  let coreWf := R.targetWellFormed
  have coreRegular := isRegular_of_componentRestriction R freeRegular
  have seven := ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
    free freeWf component coreShape coreRegular
  have noEmpty := (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty _
    coreWf.linePathWellFormed coreWf.parentAcyclic coreRegular
    coreWf.atomsHaveTwoTopPorts coreWf.atomsHaveTwoBottomPorts coreShape).mp seven
  obtain ⟨F, G, different, exhaustive, bond, firstSide, secondSide, firstPort, secondPort,
    anchored, firstSlot, secondSlot, parent, bondShape, firstAtom, secondAtom,
    firstSideRead, secondSideRead, firstFixed, secondFixed, firstRead, secondRead,
    fixedDifferent, fixedShape, firstBond, secondBond⟩ :=
    OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports
      core.incidence coreWf.linePathWellFormed coreWf.parentAcyclic
      coreWf.atomsHaveTwoTopPorts coreWf.atomsHaveTwoBottomPorts coreRegular coreShape
  have firstEdge :
      (if firstSide = .bottom then (anchored F).bottomEdgeAtSlot 0 else (anchored F).topEdgeAtSlot 0) =
        core.incidence.portEdge firstPort := by
    cases firstSide <;> exact congrArg core.incidence.portEdge firstRead
  have secondEdge :
      (if secondSide = .bottom then (anchored G).bottomEdgeAtSlot 1 else (anchored G).topEdgeAtSlot 1) =
        core.incidence.portEdge secondPort := by
    cases secondSide <;> exact congrArg core.incidence.portEdge secondRead
  have literalFixed : ∀ edge : core.incidence.Edge,
      edge ∈ core.incidence.fixedEndEdges ↔
        edge = core.incidence.portEdge firstPort ∨ edge = core.incidence.portEdge secondPort := by
    intro edge
    simpa only [firstEdge, secondEdge] using fixedShape edge
  let sameCounts := counts R allAtoms
  refine ⟨component, coreShape, coreRegular, seven, noEmpty,
    (fun line => omitted_top_empty R allAtoms line.val.val line.property), sameCounts,
    F, G, firstSide, secondSide, firstPort, secondPort, anchored,
    different, exhaustive, firstAtom, secondAtom, firstSideRead, secondSideRead,
    fixedDifferent, literalFixed, ?_⟩
  intro firstBottom secondTop
  have orientedFixed : ∀ edge : core.incidence.Edge,
      edge ∈ core.incidence.fixedEndEdges ↔
        edge = (anchored F).bottomEdgeAtSlot 0 ∨ edge = (anchored G).topEdgeAtSlot 1 := by
    simpa only [firstBottom, secondTop, ite_true, show Side.top ≠ Side.bottom from by decide,
      ite_false] using fixedShape
  have firstSlotOne : firstSlot = 1 := by
    fin_cases firstSlot
    · have fixed : core.incidence.edgeForm ((anchored F).bottomEdgeAtSlot 0) = .nonemptyEnd .fixed :=
        (core.incidence.mem_fixedEndEdges _).mp ((orientedFixed _).mpr (Or.inl rfl))
      have form : core.incidence.edgeForm ((anchored F).bottomEdgeAtSlot 0) = .bond :=
        (congrArg core.incidence.edgeForm firstBond).trans parent.1
      exact False.elim (EdgeForm.noConfusion (fixed.symm.trans form))
    · rfl
  have secondSlotZero : secondSlot = 0 := by
    fin_cases secondSlot
    · rfl
    · have fixed : core.incidence.edgeForm ((anchored G).topEdgeAtSlot 1) = .nonemptyEnd .fixed :=
        (core.incidence.mem_fixedEndEdges _).mp ((orientedFixed _).mpr (Or.inr rfl))
      have form : core.incidence.edgeForm ((anchored G).topEdgeAtSlot 1) = .bond :=
        (congrArg core.incidence.edgeForm secondBond).trans parent.1
      exact False.elim (EdgeForm.noConfusion (fixed.symm.trans form))
  have firstBondOne : (anchored F).bottomEdgeAtSlot 1 = bond := by
    simpa only [firstSlotOne] using firstBond
  have secondBondZero : (anchored G).topEdgeAtSlot 0 = bond := by
    simpa only [secondSlotZero] using secondBond
  refine ⟨orientedFixed, ?_⟩
  intro sourceSchedule
  let ownSchedule := inheritedSchedule R allAtoms sourceSchedule
  refine ⟨ownSchedule, ?_⟩
  intro p d hd2 epsilon positive wholePresentations freePresentations fixedPresentations
    freeSchedule fixedSchedule firstFixed
  obtain ⟨K, finite, joint, formula, eachTop, normal, good⟩ :=
    section14_oriented_cut_thirtyThree_retained_top_gain_source core coreWf F G different
      exhaustive anchored bond parent.1 (fun edge form => (bondShape edge).mp form)
      firstBondOne secondBondZero orientedFixed noEmpty ownSchedule hd2 positive
  refine ⟨K, finite, ?_, joint, formula, eachTop, normal, good⟩
  intro fixed Q hQ boundaryChart secondFixed
  have complete := component_native_integral (d := d) R allAtoms sourceSchedule p epsilon fixed Q hQ
  refine complete.trans ?_
  apply lintegral_congr
  intro spectator
  let ownP := fun atom => R.targetAtomBranchPresentation (p (R.atomEquiv.symm atom).val)
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d core.incidence =>
    Q (coreNativeRestore R sourceSchedule ownSchedule p sameCounts fixed spectator state)
  have hrestore := measurable_coreNativeRestore_joint (d := d) R sourceSchedule ownSchedule
    p sameCounts fixed
  have htest : Measurable test := hQ.comp hrestore.of_uncurry_left
  have same := retained_top_source_eq_of_literal_choices ownSchedule ownSchedule
    coreWf.linePathWellFormed ownP anchored positive (coreFixedInput R fixed)
  change (∫⁻ state, test state ∂retainedFixedTopKernel ownSchedule coreWf.linePathWellFormed
    ownP epsilon (coreFixedInput R fixed)) = _
  rw [same]
  have source := eachTop (coreFixedFromTop R fixed) test htest
  dsimp only at source
  rw [coreFixedFromTop_top R fixed] at source
  exact source

end
end Boltzmann.Molecule.Section14ThirtyThreeAComponentHistorySource
