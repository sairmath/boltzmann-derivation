module

public import Boltzmann.Molecule.Definition73BackwardPrefixRestriction
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly
public import Boltzmann.Molecule.Definition73MoleculeIsoRegularEvent

/-!
# Every-top backward raw-source covariance under the literal incidence isomorphism

The existing independent backward-prefix restriction theorem is specialized to
the inverse of the actual line equivalence. The complete terminal decoder then
commutes pointwise with the actual all-edge/real-clock isomorphism. Only literal
schedule ranks and ordered presentation transport are premises; neither a kernel
identity nor an integrated source law is assumed. Every supplied top tuple,
arbitrary real epsilon, dimension zero and all empty/spectator coordinates remain.
This is the backward-kernel step, not retained-top integration or general Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardIsoSource

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixRestriction BackwardPrefixJoint BackwardPrefixSuccessor
open RegularJointBackwardAssembly LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

private theorem lineRestrict_eq (iso : RawIncidenceIso M N)
    (top : Definition73LinePhaseConfiguration d M) :
    lineRestrict iso.lineEquiv.symm.toEmbedding top =
      MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv top := by
  funext line
  obtain ⟨old, rfl⟩ := iso.lineEquiv.surjective line
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  change top (iso.lineEquiv.symm (iso.lineEquiv old)) = top old
  rw [Equiv.symm_apply_apply]

private theorem bottomRestrict_eq (iso : RawIncidenceIso M N)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    bottomRestrict iso.lineEquiv.symm.toEmbedding sourcePath targetPath bottom =
      iso.definition73BottomPhaseMeasurableEquiv d bottom := by
  funext edge
  obtain ⟨old, rfl⟩ := iso.bottomEndEquiv.surjective edge
  change (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d bottom)
      (iso.lineEquiv.symm (N.lineOfEdge (iso.edgeEquiv old.1))) =
    (MeasurableEquiv.piCongrLeft (fun _ : N.BottomEnd => PhasePoint d)
      iso.bottomEndEquiv bottom) (iso.bottomEndEquiv old)
  rw [iso.lineOfEdge_map, Equiv.symm_apply_apply]
  change (MeasurableEquiv.piCongrLeft (fun _ : M.Line => PhasePoint d)
      sourcePath.lineEnds.lineEquivBottomEnd.symm bottom)
      (sourcePath.lineEnds.lineEquivBottomEnd.symm old) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply,
    MeasurableEquiv.piCongrLeft_apply_apply]

private theorem atomAt_aligned (iso : RawIncidenceIso M N)
    (sourceSchedule : M.Definition73AtomLinearization)
    (targetSchedule : N.Definition73AtomLinearization)
    (rankAlign : ∀ atom : M.Atom,
      (targetSchedule.indexOf (iso.atomEquiv atom)).val =
        (sourceSchedule.indexOf atom).val)
    (sourceIndex : Fin M.atomCount) (targetIndex : Fin N.atomCount)
    (same : sourceIndex.val = targetIndex.val) :
    targetSchedule.atomAt targetIndex = iso.atomEquiv (sourceSchedule.atomAt sourceIndex) := by
  have indices : targetSchedule.indexOf
      (iso.atomEquiv (sourceSchedule.atomAt sourceIndex)) = targetIndex := by
    apply Fin.ext
    rw [rankAlign, sourceSchedule.indexOf_atomAt]
    exact same
  rw [← indices, targetSchedule.atomAt_indexOf]

/-- A terminal decoder with a common prefix length, so neither molecule's
atom count is silently identified with the other's dependent carrier. -/
private def terminalDecode
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (terminal : count = M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (definition73AtomOutputHistoryMeasurableEquiv path presentations).symm
    (history.1, fun atom => history.2 (Fin.cast terminal.symm (schedule.indexOf atom)))

private theorem measurable_terminalDecode
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (terminal : count = M.atomCount) :
    Measurable (terminalDecode (d := d) schedule path presentations count terminal) :=
  (definition73AtomOutputHistoryMeasurableEquiv path presentations).symm.measurable.comp
    (measurable_fst.prodMk (measurable_pi_lambda _ fun atom =>
      (measurable_pi_apply (Fin.cast terminal.symm (schedule.indexOf atom))).comp measurable_snd))

private theorem prefix_map_terminalDecode
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (terminal : count = M.atomCount) (bound : count ≤ M.atomCount)
    (top : Definition73LinePhaseConfiguration d M) :
    (backwardPrefixKernel schedule path presentations epsilon count bound top).map
        (terminalDecode schedule path presentations count terminal) =
      backwardRegularStateKernel schedule path presentations epsilon top := by
  subst count
  exact (backwardRegularStateKernel_apply schedule path presentations epsilon top).symm

private theorem terminalDecode_restrict (iso : RawIncidenceIso M N)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (rankAlign : ∀ atom : M.Atom,
      (targetSchedule.indexOf (iso.atomEquiv atom)).val =
        (sourceSchedule.indexOf atom).val)
    (presentationAlign : ∀ atom : M.Atom,
      targetPresentations (iso.atomEquiv atom) =
        iso.definition73TransportAtomBranchPresentation (sourcePresentations atom))
    (counts : M.atomCount = N.atomCount)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    terminalDecode targetSchedule targetPath targetPresentations M.atomCount counts
        (historyRestrict iso.lineEquiv.symm.toEmbedding sourcePath targetPath M.atomCount history) =
      iso.definition73RealStateMeasurableEquiv d
        (terminalStateMeasurableEquiv sourceSchedule sourcePath sourcePresentations history) := by
  let state := terminalStateMeasurableEquiv sourceSchedule sourcePath sourcePresentations history
  have readings :
      (definition73BottomEndPhaseRestriction state.1,
        fun atom => (sourcePresentations atom).kernelOutputCoordinates state) =
      (history.1, fun atom => history.2 (sourceSchedule.indexOf atom)) := by
    exact (definition73AtomOutputHistoryMeasurableEquiv sourcePath sourcePresentations).apply_symm_apply
      (history.1, fun atom => history.2 (sourceSchedule.indexOf atom))
  apply (definition73AtomOutputHistoryMeasurableEquiv targetPath targetPresentations).injective
  change (definition73AtomOutputHistoryMeasurableEquiv targetPath targetPresentations)
      ((definition73AtomOutputHistoryMeasurableEquiv targetPath targetPresentations).symm
        (bottomRestrict iso.lineEquiv.symm.toEmbedding sourcePath targetPath history.1,
          fun atom => history.2 (Fin.cast counts.symm (targetSchedule.indexOf atom)))) =
    (definition73AtomOutputHistoryMeasurableEquiv targetPath targetPresentations)
      (iso.definition73RealStateMeasurableEquiv d state)
  rw [MeasurableEquiv.apply_symm_apply,
    definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · change bottomRestrict iso.lineEquiv.symm.toEmbedding sourcePath targetPath history.1 =
      definition73BottomEndPhaseRestriction (iso.definition73RealStateMeasurableEquiv d state).1
    have bottomReading : definition73BottomEndPhaseRestriction state.1 = history.1 :=
      congrArg Prod.fst readings
    rw [iso.definition73BottomPhaseRestriction_realStateMeasurableEquiv, bottomReading]
    exact bottomRestrict_eq iso sourcePath targetPath history.1
  · funext atom
    obtain ⟨old, rfl⟩ := iso.atomEquiv.surjective atom
    change history.2 (Fin.cast counts.symm (targetSchedule.indexOf (iso.atomEquiv old))) =
      (targetPresentations (iso.atomEquiv old)).kernelOutputCoordinates
        (iso.definition73RealStateMeasurableEquiv d state)
    have indices : Fin.cast counts.symm (targetSchedule.indexOf (iso.atomEquiv old)) =
        sourceSchedule.indexOf old := by
      apply Fin.ext
      exact rankAlign old
    rw [indices, presentationAlign]
    have outputRead := congrArg (fun pair => pair.2 old) readings
    change history.2 (sourceSchedule.indexOf old) =
      ((iso.definition73TransportAtomBranchPresentation (sourcePresentations old)).outgoingPhasePair
        (iso.definition73RealStateMeasurableEquiv d state).1,
        (iso.definition73RealStateMeasurableEquiv d state).2 (iso.atomEquiv old))
    rw [(iso.definition73TransportAtomBranchPresentation_phasePairs
      (sourcePresentations old) state).2, iso.definition73RealStateMeasurableEquiv_time]
    exact outputRead.symm

/-- The two actual independent backward raw kernels agree at EVERY supplied
top tuple under literal schedule and ordered-presentation transport. All edge
phases and signed atom clocks, including fixed and empty ends, remain in the map.
No source identity, positivity, AE boundary restriction or mass condition occurs. -/
theorem backwardRegularStateKernel_map_iso (iso : RawIncidenceIso M N)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (rankAlign : ∀ atom : M.Atom,
      (targetSchedule.indexOf (iso.atomEquiv atom)).val =
        (sourceSchedule.indexOf atom).val)
    (presentationAlign : ∀ atom : M.Atom,
      targetPresentations (iso.atomEquiv atom) =
        iso.definition73TransportAtomBranchPresentation (sourcePresentations atom))
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    (backwardRegularStateKernel sourceSchedule sourcePath sourcePresentations epsilon top).map
        (iso.definition73RealStateMeasurableEquiv d) =
      backwardRegularStateKernel targetSchedule targetPath targetPresentations epsilon
        (MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv top) := by
  have counts : M.atomCount = N.atomCount := by
    simpa only [Identity.card] using Fintype.card_congr iso.atomEquiv
  let embedding := iso.lineEquiv.symm.toEmbedding
  have atoms (index : Fin M.atomCount) :
      targetSchedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt counts.le⟩ =
        iso.atomEquiv (sourceSchedule.atomAt index) :=
    atomAt_aligned iso sourceSchedule targetSchedule rankAlign index _ rfl
  have owners (index : Fin M.atomCount) :
      (embedding (actualBottomOwnerPair targetSchedule targetPresentations
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt counts.le⟩).1,
        embedding (actualBottomOwnerPair targetSchedule targetPresentations
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt counts.le⟩).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations index := by
    dsimp only [actualBottomOwnerPair]
    rw [atoms index, presentationAlign]
    simp only [
      RawIncidenceIso.definition73TransportAtomBranchPresentation,
      embedding, Equiv.toEmbedding_apply, iso.portEdge_map,
      iso.lineOfEdge_map, Equiv.symm_apply_apply]
  have kinds (index : Fin M.atomCount) :
      M.atomKind (sourceSchedule.atomAt index) =
        N.atomKind (targetSchedule.atomAt
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt counts.le⟩) := by
    rw [atoms, iso.atomKind_map]
  have prefixMap := backwardPrefixKernel_map_restrict embedding
    sourceSchedule sourcePath sourcePresentations targetSchedule targetPath targetPresentations
    epsilon M.atomCount le_rfl counts.le owners kinds top
  let decoder := terminalDecode (d := d) targetSchedule targetPath targetPresentations M.atomCount counts
  have hdecoder : Measurable decoder :=
    measurable_terminalDecode targetSchedule targetPath targetPresentations M.atomCount counts
  have hrestrict := measurable_historyRestrict (d := d) embedding sourcePath targetPath M.atomCount
  calc
    _ = (backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        M.atomCount le_rfl top).map
          (iso.definition73RealStateMeasurableEquiv d ∘
            terminalStateMeasurableEquiv sourceSchedule sourcePath sourcePresentations) := by
      rw [backwardRegularStateKernel_apply, Measure.map_map
        (iso.definition73RealStateMeasurableEquiv d).measurable
        (terminalStateMeasurableEquiv sourceSchedule sourcePath sourcePresentations).measurable]
    _ = ((backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        M.atomCount le_rfl top).map
          (historyRestrict embedding sourcePath targetPath M.atomCount)).map decoder := by
      rw [Measure.map_map hdecoder hrestrict]
      congr 1
      funext history
      exact (terminalDecode_restrict iso sourceSchedule sourcePath sourcePresentations
        targetSchedule targetPath targetPresentations rankAlign presentationAlign counts history).symm
    _ = (backwardPrefixKernel targetSchedule targetPath targetPresentations epsilon
        M.atomCount counts.le (lineRestrict embedding top)).map decoder := by rw [prefixMap]
    _ = backwardRegularStateKernel targetSchedule targetPath targetPresentations epsilon
        (lineRestrict embedding top) :=
      prefix_map_terminalDecode targetSchedule targetPath targetPresentations epsilon
        M.atomCount counts counts.le (lineRestrict embedding top)
    _ = _ := congrArg
      (backwardRegularStateKernel targetSchedule targetPath targetPresentations epsilon)
      (lineRestrict_eq iso top)

end

end Boltzmann.Molecule.BackwardIsoSource
