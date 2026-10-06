module

public import Boltzmann.HardSphere.Section5StructuralPieceAllOReplay
public import Boltzmann.Molecule.Section5ActualLayerReplayAE

/-!
# Source-piece AllO flow correspondence at actual original trajectory queries

The local conull set is pulled back through the genuine particle inclusion
and then through every original finite collision-word branch to one original
initial-volume conull set. No fixed-root conull assertion is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceAllOReplayAE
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

private theorem allO_occurs_iff {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    ∀ (sourceLayer : AtomLayer source.layers.bounds) (targetLayer : AtomLayer target.layers.bounds),
      sourceLayer.1 = targetLayer.1 → ∀ line : source.incidence.Line,
      target.layers.LineOccursAt (deletion.lineEquiv line) targetLayer ↔
        source.layers.LineOccursAt line sourceLayer := by
  induction deletion with
  | done =>
      intro sourceLayer targetLayer same line
      have equal : sourceLayer = targetLayer := Subtype.ext same
      rw [equal]
      rfl
  | step first rest ih =>
      intro sourceLayer targetLayer same line
      let middleLayer := AtomLayer.cast first.bounds_eq sourceLayer
      change _ ↔ _
      rw [show (AllODeletion.step first rest).lineEquiv line =
        rest.lineEquiv (first.lineEquiv line) from rfl,
        ih middleLayer targetLayer (by simpa only [middleLayer, AtomLayer.val_cast] using same)]
      unfold LayerData.LineOccursAt
      rw [first.startLayer_map, first.finishLayer_map]
      have casts {a b : LayerBounds} (equal : a = b) (start layer : AtomLayer a)
          (finish : FinishLayer a) :
          ((AtomLayer.cast equal start).1 ≤ (AtomLayer.cast equal layer).1 ∧
            (FinishLayer.cast equal finish).Contains (AtomLayer.cast equal layer)) ↔
          (start.1 ≤ layer.1 ∧ finish.Contains layer) := by
        cases equal
        rfl
      exact casts first.bounds_eq _ _ _

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- On one original full-initial conull set, the actual global AllO native
layer flow and the original source piece's AllO flow agree when started at
any supplied bounded query of every actual original reduction. The exact
particle map and its original-line naming are constructed before AE. -/
theorem ae_actualReduction_query_nativeAllOLayer_eq_sourcePieceAllO
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    {globalTarget pieceTarget : MoleculeData}
    (globalDeletion : AllODeletion (equation588CandidateMoleculeData sequence) globalTarget)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (layer : AtomLayer globalTarget.layers.bounds) (same : piece.1 = layer.1)
    (originalLabels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (cutLabels : NormalizedLineLabeling
      (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence)
    (pieceLabels : NormalizedLineLabeling pieceTarget.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau query : ℝ≥0)
    (bounded : query ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau) :
    ∃ particles : Fin (globalTarget.layerCutMoleculeData globalDeletion.target_wellFormed layer).incidence.lineCount ≃
        Fin pieceTarget.incidence.lineCount,
      (∀ (line : (sequence.pieces piece).1.data.incidence.Line)
        (occurrence : globalTarget.ExactLayerLine layer),
        occurrence.1 = globalDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece line) →
        particles (cutLabels (globalTarget.layerCutLineEquivIdentity layer occurrence)) =
          pieceLabels (pieceDeletion.lineEquiv line)) ∧
      ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
        ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
          (_r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau),
          gamma 0 = initial → ∀ time : ℝ≥0, ∀ particle,
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning cutLabels)).trajectory
            (fun p => gamma query (originalLabels (globalDeletion.lineEquiv.symm
              ((globalTarget.layerCutLineEquivIdentity layer).symm (cutLabels.symm p)).1)))
            time particle =
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning pieceLabels)).trajectory
            (fun p => gamma query (originalLabels (equation588PieceLineToCandidateRaw sequence piece
              (pieceDeletion.lineEquiv.symm (pieceLabels.symm p))))) time (particles particle) := by
  obtain ⟨particles, naming, localAE⟩ :=
    Section5PieceAllOReplay.ae_nativeAllOLayer_selectedReplay_eq_sourcePieceAllO
      sequence piece globalDeletion pieceDeletion layer same cutLabels pieceLabels hd positive
  let embedding : Fin pieceTarget.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => originalLabels (equation588PieceLineToCandidateRaw sequence piece
      (pieceDeletion.lineEquiv.symm (pieceLabels.symm particle))),
      originalLabels.injective.comp ((equation588PieceLineToCandidateRaw_injective sequence piece).comp
        (pieceDeletion.lineEquiv.symm.injective.comp pieceLabels.symm.injective))⟩
  let cutReader := fun particle => originalLabels (globalDeletion.lineEquiv.symm
    ((globalTarget.layerCutLineEquivIdentity layer).symm (cutLabels.symm particle)).1)
  have chart (particle) : embedding (particles particle) = cutReader particle := by
    let original := pieceDeletion.lineEquiv.symm (pieceLabels.symm (particles particle))
    have occurs : globalDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece original) ∈
        globalTarget.layers.linesOccurringAt layer := by
      apply (globalTarget.layers.mem_linesOccurringAt _ _).mpr
      apply (allO_occurs_iff globalDeletion (equation588CandidatePieceLayer piece) layer same _).mpr
      exact equation588PieceLineToCandidateRaw_lineOccursAt sequence piece original
    let occurrence : globalTarget.ExactLayerLine layer := ⟨_, occurs⟩
    have name := naming original occurrence rfl
    have labelName : cutLabels (globalTarget.layerCutLineEquivIdentity layer occurrence) = particle := by
      apply particles.injective
      simpa only [original, Equiv.apply_symm_apply] using name
    have reader : (globalTarget.layerCutLineEquivIdentity layer).symm (cutLabels.symm particle) = occurrence := by
      rw [← labelName, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change originalLabels (equation588PieceLineToCandidateRaw sequence piece original) =
      originalLabels (globalDeletion.lineEquiv.symm
        ((globalTarget.layerCutLineEquivIdentity layer).symm (cutLabels.symm particle)).1)
    rw [reader]
    change originalLabels (equation588PieceLineToCandidateRaw sequence piece original) =
      originalLabels (globalDeletion.lineEquiv.symm
        (globalDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece original)))
    rw [Equiv.symm_apply_apply]
  let property := fun phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount =>
    ∀ time : ℝ≥0, ∀ particle,
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning cutLabels)).trajectory (fun p => phases (cutReader p)) time particle =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning pieceLabels)).trajectory (fun p => phases (embedding p)) time (particles particle)
  have almost : ∀ᵐ phases ∂volume, property phases := by
    filter_upwards [(configuration_restrict_quasiMeasurePreserving embedding).ae localAE] with phases good
    intro time particle
    have initialName : (fun p => phases (embedding (particles p))) = (fun p => phases (cutReader p)) := by
      funext p
      rw [chart]
    have result := good time particle
    rw [initialName] at result
    exact result
  exact ⟨particles, naming, ae_actual_physical_query (equation588CandidateMoleculeData sequence)
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau query bounded property almost⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5PieceAllOReplayAE
