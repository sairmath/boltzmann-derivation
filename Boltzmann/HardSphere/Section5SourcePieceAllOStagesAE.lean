module

public import Boltzmann.HardSphere.Section5SourcePieceAllOStages
public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity

/-!
# Original-volume conull pullback through actual source-piece prefixes

Actual finite physical collision words preserve volume on their genuine
source domains. Their countable cover pulls arbitrary conull predicates
through a selected replay, including an untouched complementary particle
configuration. This is applied to the full ordered source-piece updates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceStages
open Classical Boltzmann.Molecule MeasureTheory MeasureTheory.Measure Set
open scoped NNReal
noncomputable section

private instance phase_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private theorem ae_replay_prod_preserves
    {R : Type*} [MeasureSpace R] [SFinite (volume : Measure R)]
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (property : Configuration d data.incidence.lineCount × R → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ phases : Configuration d data.incidence.lineCount × R ∂volume,
      property ((alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory phases.1 query, phases.2) := by
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) labels)
  have each (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
      ∀ᵐ phases : Configuration d data.incidence.lineCount × R ∂volume,
        phases.1 ∈ (definition73PhysicalCollisionWordBranch positive labels 0 (query : ℝ) word).source →
          property (definition73PhysicalCollisionWordBranch positive labels 0 (query : ℝ) word phases.1,
            phases.2) := by
    let branch := definition73PhysicalCollisionWordBranch (d := d) positive labels 0 (query : ℝ) word
    have branchPreserving := (measurePreserving_definition73PhysicalCollisionWordBranch_restrict
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive labels 0 (query : ℝ) word).quasiMeasurePreserving
    have whole := MeasureTheory.QuasiMeasurePreserving.prodMap
      (branchPreserving.mono_right absolutelyContinuous_restrict)
      (QuasiMeasurePreserving.id (volume : Measure R))
    have pulled := whole.ae almost
    rw [restrict_prod_eq_prod_univ] at pulled
    have sourceMeasurable := (definition73PhysicalCollisionWordBranch_measurableData
      (d := d) positive labels 0 (query : ℝ) word).2.2.1
    have conditional := (ae_restrict_iff' (sourceMeasurable.prod MeasurableSet.univ)).mp pulled
    filter_upwards [conditional] with phases good
    exact fun admitted => good ⟨admitted, mem_univ _⟩
  have outside : ∀ᵐ phases : Configuration d data.incidence.lineCount × R ∂volume,
      phases.1 ∉ realization.exceptional :=
    quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null)
  filter_upwards [ae_all_iff.mpr each, outside] with phases words regular
  let certificate := realization.certificate phases.1 regular
  obtain ⟨word, _length, admitted, output⟩ :=
    certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn labels query
      (certificate.regularTrajectoryOn_of_notMem_exceptional regular query)
  have good := words word admitted
  change property (realization.trajectory phases.1 query, phases.2)
  rw [ModifiedDynamicsRegularRealization.trajectory,
    realization.extendTrajectory_eq_certificate _ regular, ← output]
  exact good

private theorem ae_injected_replay_preserves
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (update : Configuration d N → Configuration d N)
    (updated : ∀ phases particle, update phases (embedding particle) =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory
        (fun p => phases (embedding p)) query particle)
    (unchanged : ∀ phases particle, particle ∉ range embedding → update phases particle = phases particle)
    (property : Configuration d N → Prop) (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ phases ∂volume, property (update phases) := by
  let selected : Fin N → Prop := fun particle => particle ∈ range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) selected
  letI : Fintype (range embedding) := Subtype.fintype selected
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  letI : Fintype {p : Fin N // ¬selected p} := Subtype.fintype (fun p => ¬selected p)
  letI : MeasureSpace ({p : Fin N // ¬selected p} → PhasePoint d) := MeasureSpace.pi
  letI : MeasureSpace (Configuration d data.incidence.lineCount × ({p : Fin N // ¬selected p} → PhasePoint d)) :=
    Measure.prod.measureSpace
  let chart := split.trans (rename.prodCongr (MeasurableEquiv.refl ({p : Fin N // ¬selected p} → PhasePoint d)))
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => (volume : Measure (PhasePoint d))) selected
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  have chartPreserving : MeasurePreserving chart volume volume :=
    (renamePreserving.prod (MeasurePreserving.id (volume : Measure ({p : Fin N // ¬selected p} → PhasePoint d)))).comp splitPreserving
  have first (phases : Configuration d N) (particle : Fin data.incidence.lineCount) :
      (chart phases).1 particle = phases (embedding particle) := by
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm ((split phases).1) (index particle)
    rw [Equiv.symm_apply_apply] at read
    exact read
  have chartUpdated (phases : Configuration d N) : chart (update phases) =
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning labels)).trajectory (chart phases).1 query, (chart phases).2) := by
    apply Prod.ext
    · funext particle
      rw [first, updated]
      have inputEq : (fun p => phases (embedding p)) = (chart phases).1 := by
        funext p
        exact (first phases p).symm
      rw [inputEq]
    · funext particle
      exact unchanged phases particle.1 particle.2
  have inChart := (MeasurePreserving.symm chart chartPreserving).quasiMeasurePreserving.ae almost
  have evolved := ae_replay_prod_preserves labels hd positive query (fun phases => property (chart.symm phases)) inChart
  filter_upwards [chartPreserving.quasiMeasurePreserving.ae evolved] with phases good
  rw [← chartUpdated, MeasurableEquiv.symm_apply_apply] at good
  exact good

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

private def pieceLayerMap
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount :=
  fun particle =>
    if occurs : labels.symm particle ∈ (equation588CandidateMoleculeData sequence).layers.linesOccurringAt
        (equation588CandidatePieceLayer piece) then
      let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨labels.symm particle, occurs⟩
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv original))
    else phases particle



private theorem layer_on_line
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (phases : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount)
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau phases
        (labels (equation588PieceLineToCandidateRaw sequence piece line)) =
      (alexanderModifiedDynamicsRegularRealization hd positive (section5CausalReplayGoverning pieceLabels)).trajectory
        (fun p => phases (labels (equation588PieceLineToCandidateRaw sequence piece
          (deleted.deletion.lineEquiv.symm (pieceLabels.symm p))))) tau.1
        (pieceLabels (deleted.deletion.lineEquiv line)) := by
  have occurs := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line).2
  simp only [pieceLayerMap, Equiv.symm_apply_apply]
  erw [dite_eq_left occurs]
  have original : (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
      ⟨equation588PieceLineToCandidateRaw sequence piece line, occurs⟩ = line :=
    (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm_apply_apply line
  rw [original]


private theorem ae_pieceLayerMap_preserves
    (sequence : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (deleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : NormalizedLineLabeling deleted.target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (property : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ phases ∂volume, property (pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau phases) := by
  let embedding : Fin deleted.target.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))), by
      intro first second equal
      exact pieceLabels.symm.injective (deleted.deletion.lineEquiv.symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal)))⟩
  apply ae_injected_replay_preserves pieceLabels hd positive tau.1 embedding
    (pieceLayerMap sequence piece deleted labels pieceLabels hd positive tau) _ _ property almost
  · intro phases particle
    have result := layer_on_line sequence piece deleted labels pieceLabels hd positive tau phases
      (deleted.deletion.lineEquiv.symm (pieceLabels.symm particle))
    simp only [Equiv.apply_symm_apply] at result
    exact result
  · intro phases particle absent
    unfold pieceLayerMap
    split
    · rename_i occurs
      exfalso
      apply absent
      let original := (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm
        ⟨labels.symm particle, occurs⟩
      refine ⟨pieceLabels (deleted.deletion.lineEquiv original), ?_⟩
      change labels (equation588PieceLineToCandidateRaw sequence piece
        (deleted.deletion.lineEquiv.symm (pieceLabels.symm
          (pieceLabels (deleted.deletion.lineEquiv original))))) = particle
      simp only [Equiv.symm_apply_apply]
      have read := congrArg Subtype.val
        ((equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).apply_symm_apply
          ⟨labels.symm particle, occurs⟩)
      exact (congrArg labels read).trans (labels.apply_symm_apply particle)
    · rfl

/-- Every actual ordered prefix pulls a conull predicate back to the
original full initial volume. The original T1, genuine AllO selections,
and all untouched coordinates are retained. -/
theorem ae_sourcePieceAllOStage_preserves
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (count : ℕ) (bounded : count ≤ ell.1)
    (property : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ initial ∂volume,
      property (equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded initial) := by
  let flows := List.ofFn (fun index : Fin count =>
    pieceLayerMap sequence (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
      (deleted (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) labels
      (pieceLabels (pieceAtIndex ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)) hd positive tau)
  have each : ∀ flow ∈ flows,
      ∀ p : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → Prop,
      (∀ᵐ phases ∂volume, p phases) → ∀ᵐ phases ∂volume, p (flow phases) := by
    intro flow member p good
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact ae_pieceLayerMap_preserves sequence _ _ labels _ hd positive tau p good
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
theorem ae_sourcePieceAllOStage_inputs
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (properties : ∀ piece, Configuration d (sequence.pieces piece).1.data.incidence.lineCount → Prop)
    (almost : ∀ piece, ∀ᵐ phases ∂volume, properties piece phases) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        properties piece (fun particle =>
          equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm particle)))) := by
  apply ae_all_iff.mpr
  intro piece
  let embedding : Fin (sequence.pieces piece).1.data.incidence.lineCount ↪
      Fin (equation588CandidateMoleculeData sequence).incidence.lineCount :=
    ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
      ((originalLabels piece).symm particle)), by
      intro first second equal
      exact (originalLabels piece).symm.injective
        (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal))⟩
  have projected := (configuration_restrict_quasiMeasurePreserving embedding).ae (almost piece)
  exact ae_sourcePieceAllOStage_preserves sequence deleted labels pieceLabels hd positive tau
    (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2)
    (fun phases => properties piece (fun particle => phases (embedding particle))) projected

/-- On ONE original-initial conull set, ALL original mixed reductions
starting at ANY actual source-piece prefix input have regular contacts,
the complete strict time domain, and injective original atom clocks.
No global reduction, piece-support conclusion, or regularity premise is
used to obtain this common conull set. -/
theorem ae_sourcePieceAllOStage_actualReduction_genericity
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (deleted piece).target.incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    (presentations : ∀ piece, (sequence.pieces piece).1.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (piece : PositiveCumulantLayerIndex ell.1)
        (gamma : RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
        (r : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon gamma tau.1),
        gamma 0 = (fun particle =>
          equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((originalLabels piece).symm particle)))) →
        (∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
          (presentations piece atom).definition73RegularContactStateSet epsilon) ∧
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau ∧
        Function.Injective r.absoluteClockAtomTimes := by
  apply ae_sourcePieceAllOStage_inputs sequence deleted labels pieceLabels originalLabels hd positive tau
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

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceStages
