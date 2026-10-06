module

public import Boltzmann.HardSphere.Section5GeometricSourceStages

/-!
# Common original-initial conull sets for genuine geometric stages

Every actual prefix after the original T1 pulls back conull predicates.
The complete original particle embedding then supplies all prescribed
piece-input properties on one original-initial conull set. In particular
all actual mixed reductions at these inputs have the proved regular
contacts, strict time domain and injective original atom clocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSourceStagesAE
open Classical Boltzmann.Molecule MeasureTheory MeasureTheory.Measure
open Section5GeometricSourceStages Section5GeometricFlowInjection
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

private instance phase_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private theorem ae_foldl_preserves
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (flows : List (X → X))
    (each : ∀ flow ∈ flows, ∀ property : X → Prop,
      (∀ᵐ x ∂mu, property x) → ∀ᵐ x ∂mu, property (flow x))
    (property : X → Prop) (almost : ∀ᵐ x ∂mu, property x) :
    ∀ᵐ x ∂mu, property (flows.foldl (fun state flow => flow state) x) := by
  induction flows with
  | nil => exact almost
  | cons flow flows ih =>
    have rest := ih (fun f member => each f (List.mem_cons_of_mem flow member))
    exact each flow (List.mem_cons_self) _ rest


variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceAtIndex (index : Fin ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Every actual ordered prefix pulls a conull predicate back to the
original full initial volume. The original T1, genuine geometric selections,
and all untouched coordinates are retained. -/
theorem ae_stage_preserves
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count ≤ ell.1)
    (property : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ initial ∂volume,
      property (stage sequence deleted labels pieceLabels hd positive tau count bounded initial) := by
  let flows := List.ofFn (fun index : Fin count =>
    pieceFlow sequence (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
      (deleted (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) labels
      (pieceLabels (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) hd positive tau)
  have each : ∀ flow ∈ flows,
      ∀ p : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → Prop,
      (∀ᵐ phases ∂volume, p phases) → ∀ᵐ phases ∂volume, p (flow phases) := by
    intro flow member p good
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact ae_injectedFlow_preserves _ _ hd positive tau tau.1
      (pieceEmbedding sequence _ labels _) p good
  have evolved := ae_foldl_preserves volume flows each property almost
  have shearPreserving : MeasurePreserving (equation593InitialShearMeasurableEquiv (d := d) labels (tau.1 : ℝ))
      volume volume := by
    exact volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593InitialShearDuration _ (tau.1 : ℝ) (labels.symm particle))
  exact shearPreserving.quasiMeasurePreserving.ae evolved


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


/-- ONE original-initial conull set supplies every prescribed conull
condition on every complete original source-piece input to the ordered
prefix. All piece labelings are retained explicitly. -/
theorem ae_inputs
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (properties : ∀ piece, Configuration d (sequence.pieces piece).1.data.incidence.lineCount → Prop)
    (almost : ∀ piece, ∀ᵐ phases ∂volume, properties piece phases) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        properties piece (fun particle =>
          stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) := by
  apply ae_all_iff.mpr
  intro piece
  let embedding : Fin (sequence.pieces piece).1.data.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
      ((pieceLabels piece).symm particle)), by
      intro first second equal
      exact (pieceLabels piece).symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal))⟩
  have projected := (configuration_restrict_quasiMeasurePreserving embedding).ae (almost piece)
  exact ae_stage_preserves sequence deleted labels pieceLabels hd positive tau
    (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2)
    (fun phases => properties piece (fun particle => phases (embedding particle))) projected

/-- On ONE original-initial conull set, ALL original mixed reductions
starting at ANY actual source-piece prefix input have regular contacts,
the complete strict time domain, and injective original atom clocks.
No global reduction, piece-support conclusion, or regularity premise is
used to obtain this common conull set. -/
theorem ae_actualReduction_genericity
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    (presentations : ∀ piece, (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (piece : PositiveCumulantLayerIndex ell.1)
        (gamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
        (r : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon gamma tau.1),
        gamma 0 = (fun particle =>
          stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) →
        (∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
          (presentations piece atom).definition73RegularContactStateSet epsilon) ∧
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau ∧
        Function.Injective r.absoluteClockAtomTimes := by
  apply ae_inputs sequence deleted labels pieceLabels hd positive tau
    (fun piece phases => ∀ (gamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
      (r : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon gamma tau.1),
      gamma 0 = phases →
        (∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
          (presentations piece atom).definition73RegularContactStateSet epsilon) ∧
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau ∧
        Function.Injective r.absoluteClockAtomTimes)
  intro piece
  let wf := (sequence.pieces piece).1.wellFormed
  exact wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed (presentations piece) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau

/-- On one ORIGINAL initial conull set all genuine ordered source flows
satisfy the complete geometric collision iff at every query, along with
admissibility and regularity. The layer width is fixed before this set,
since the actual prefix inputs themselves depend on that width. -/
theorem ae_geometric_collision_iff
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        let input := fun particle =>
          stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
        let gamma := geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau input
        AdmissibleTrajectory epsilon gamma ∧
          (∀ query : ℝ≥0, RegularTrajectoryOn epsilon gamma query) ∧
          ∀ (query : ℝ≥0) (pair : DistinctParticlePair (sequence.pieces piece).1.data.incidence.lineCount),
            ParticlePairCollisionAt epsilon gamma query pair ↔
              ParticlePairPrecollisionalAt epsilon gamma query pair ∧
                ∃ completed,
                  Definition317GeometricPrefix (epsilon := epsilon) tau.1
                    ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                    (finiteLabelHistoryEquiv (finCongr (deleted piece).deletion.lineCount_eq) query
                      (restrictTrajectory gamma query)) completed ∧
                  MoleculePrescribedGate (deleted piece).target
                    ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)) completed
                    (distinctLabelPairCongr (finCongr (deleted piece).deletion.lineCount_eq) pair) := by
  apply ae_inputs sequence deleted labels pieceLabels hd positive tau
    (fun piece phases =>
      let gamma := geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau phases
      AdmissibleTrajectory epsilon gamma ∧
        (∀ query : ℝ≥0, RegularTrajectoryOn epsilon gamma query) ∧
        ∀ (query : ℝ≥0) (pair : DistinctParticlePair (sequence.pieces piece).1.data.incidence.lineCount),
          ParticlePairCollisionAt epsilon gamma query pair ↔
            ParticlePairPrecollisionalAt epsilon gamma query pair ∧
              ∃ completed,
                Definition317GeometricPrefix (epsilon := epsilon) tau.1
                  ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                  (finiteLabelHistoryEquiv (finCongr (deleted piece).deletion.lineCount_eq) query
                    (restrictTrajectory gamma query)) completed ∧
                MoleculePrescribedGate (deleted piece).target
                  ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)) completed
                  (distinctLabelPairCongr (finCongr (deleted piece).deletion.lineCount_eq) pair))
  intro piece
  filter_upwards [Definition317ActualGeometricDynamics.ae_geometricTrajectory_collision_iff
    (deleted piece) (pieceLabels piece) hd positive] with phases good
  dsimp only
  rw [geometricAllOTrajectory_eq]
  exact good tau

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSourceStagesAE
