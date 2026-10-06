module

public import Boltzmann.HardSphere.Section5ActualSourcePieceBottom
public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.Molecule.Section5ActualLayerReplayAE

/-!
# Actual source-piece reduction supports on their prescribed AllO replays

Actual whole reductions supply genuine piece reductions at the true layer
start. The piece's ordinary initial-volume AllO support theorem is pulled
back through the complete original particle inclusion and every physical
collision-word branch at that fixed start. One original-initial conull set
therefore precedes all whole reductions. Every original C/O atom time is
retained. This proves the whole-to-piece support direction only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceSupport
open Classical Boltzmann.Molecule MeasureTheory MeasureTheory.Measure Set
open scoped NNReal
noncomputable section

private theorem configuration_restrict_quasiMeasurePreserving
    {d N K : ℕ} (embedding : Fin K ↪ Fin N) :
    QuasiMeasurePreserving (fun phases : Configuration d N => fun i => phases (embedding i))
      volume volume := by
  classical
  let p : Fin N → Prop := fun i => i ∈ Set.range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) p
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => (volume : Measure (PhasePoint d))) p
  letI : Fintype (Set.range embedding) := Subtype.fintype p
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft (fun _ : Fin K => PhasePoint d) index.symm
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin K => PhasePoint d) index.symm
  have projected := quasiMeasurePreserving_fst.comp splitPreserving.quasiMeasurePreserving
  have result := renamePreserving.quasiMeasurePreserving.comp projected
  convert result using 1 <;> try rfl
  funext phases particle
  have read := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin K => PhasePoint d) index.symm ((split phases).1) (index particle)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

private theorem ae_actual_physical_query
    {d : ℕ} (data : MoleculeData) (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau query : ℝ≥0) (bounded : query ≤ associatedTransportTime data tau)
    (property : Configuration d data.incidence.lineCount → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 = initial → property (gamma query) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have each (labels : NormalizedLineLabeling data.incidence) :
      ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
        ∀ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
          definition73PhysicalLineClockMeasurableEquiv labels origin initial ∈
              (definition73ActualCollisionWordBranch positive word).source →
            property ((definition73PhysicalLineClockMeasurableEquiv labels
              ((query : ℝ) + origin)).symm
                (definition73ActualCollisionWordBranch positive word
                  (definition73PhysicalLineClockMeasurableEquiv labels origin initial))) := by
    have outputGood :=
      (measurePreserving_definition73PhysicalLineClockMeasurableEquiv_symm
        (d := d) labels ((query : ℝ) + origin)).quasiMeasurePreserving.ae almost
    have words := ae_definition73ActualCollisionWordBranch_all_preserve hd positive _ outputGood
    exact (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
      (d := d) labels origin).quasiMeasurePreserving.ae words
  filter_upwards [ae_all_iff.mpr each] with initial good
  intro gamma r initialEq
  obtain ⟨word, _length, source, output⟩ :=
    r.absoluteClock_physicalQuery_boundedCollisionWord query ⟨zero_le, bounded⟩
  rw [initialEq] at source output
  have result := good r.lineParticleEquiv word source
  change property ((definition73PhysicalLineClockMeasurableEquiv r.lineParticleEquiv
    ((query : ℝ) + r.realClockOrigin)).symm (definition73ActualCollisionWordBranch r.epsilon_pos word
      (definition73PhysicalLineClockMeasurableEquiv r.lineParticleEquiv r.realClockOrigin initial))) at result
  rw [← output, MeasurableEquiv.symm_apply_apply] at result
  exact result


variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every original source piece's actual prescribed AllO replay has its
OWN original mixed reduction on the same full source-piece particle set,
starting at the original whole history's fixed physical layer start.
The original mixed atom clocks are preserved exactly; fixed consumed ends
and exceptional terminal pieces are permitted. -/
theorem ae_actualReduction_sourcePieceAllO_support
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {target : MoleculeData}
    (deletion : AllODeletion (sequence.pieces piece).1.data target)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        let pieceInitial := fun particle => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle)))
        ∃ actual : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (fun time particle =>
            (alexanderModifiedDynamicsRegularRealization hd positive
              (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling pieceLabels))).trajectory
              (deletion.definition73PhysicalConfigurationMeasurableEquiv d pieceInitial)
              time (finCongr deletion.lineCount_eq particle)) tau.1,
          actual.lineParticleEquiv = pieceLabels ∧
          actual.absoluteClockAtomTimes =
            fun atom => r.absoluteClockAtomTimes (equation588CandidateRawAtom piece atom) := by
  let source := equation588CandidateMoleculeData sequence
  let data := (sequence.pieces piece).1.data
  let wf := (sequence.pieces piece).1.wellFormed
  let presentations := wf.definition73AtomBranchPresentationFamily
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  have lowest : 1 ≤ data.layers.bounds.ellLo := by
    change 1 ≤ (sequence.pieces piece).1.data.layers.bounds.ellLo
    rw [(sequence.piece_singleLayer piece).1]
    exact (Finset.mem_Icc.mp piece.2).1
  let inclusion : Fin data.incidence.lineCount ↪ Fin source.incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece (pieceLabels.symm particle)), by
      intro first second equal
      exact pieceLabels.symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal))⟩
  let property := fun phases : Configuration d data.incidence.lineCount =>
    ∀ timeSet : Set (Definition73RealAtomTimes data.incidence),
      phases ∈ definition73PhysicalLabeledReductionTimeSet data epsilon tau pieceLabels timeSet ↔
      ∃ actual : AssociatedTopologicalReduction data epsilon
        (fun time particle =>
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning (deletion.transportNormalizedLineLabeling pieceLabels))).trajectory
            (deletion.definition73PhysicalConfigurationMeasurableEquiv d phases)
            time (finCongr deletion.lineCount_eq particle)) tau.1,
        actual.lineParticleEquiv = pieceLabels ∧ actual.absoluteClockAtomTimes ∈ timeSet
  have pieceGood : ∀ᵐ phases ∂volume, property phases :=
    deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd lowest pieceLabels presentations tau positive schedule
  have projected : ∀ᵐ phases : Configuration d source.incidence.lineCount ∂volume,
      property (fun particle => phases (inclusion particle)) :=
    (configuration_restrict_quasiMeasurePreserving inclusion).ae pieceGood
  let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have startBound : start ≤ associatedTransportTime source tau.1 := by
    have positiveEll := (Finset.mem_Icc.mp ell.2).1
    have indexBound : piece.1 - 1 ≤ ell.1 := (Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2
    change _ ≤ ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1
    rw [Nat.sub_add_cancel positiveEll]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast indexBound) zero_le
  filter_upwards
    [Section5SourcePieceState.ae_actualReduction_sourcePiece_physicalSupport sequence piece pieceLabels hd positive tau,
     ae_actual_physical_query source (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1 start startBound
       (fun phases => property (fun particle => phases (inclusion particle))) projected]
    with initial physical replay
  intro gamma r initialized named
  dsimp only
  obtain ⟨pieceGamma, actual, actualInitial, actualNamed, actualTimes⟩ := physical gamma r initialized
  have comparison := replay gamma r initialized
  dsimp only [property] at comparison
  apply (comparison {times | times = fun atom => r.absoluteClockAtomTimes
    (equation588CandidateRawAtom piece atom)}).mp
  refine ⟨pieceGamma, actual, ?_, actualNamed, actualTimes⟩
  simpa only [named, inclusion, Function.Embedding.coeFn_mk, start] using actualInitial

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceSupport
