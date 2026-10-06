module

public import Boltzmann.HardSphere.Section5SourcePieceSupportEquivalence
public import Boltzmann.HardSphere.Section5SourcePieceAllONullImages
public import Boltzmann.Molecule.AssociatedReductionFinitePredecessors

/-!
# Original output fibers of actual source-piece transport

Forward null-image control removes the exceptional inputs from both
literal output fibers. The surviving terms retain their original inputs;
actual whole reductions supply finite supported predecessor sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5RawFiberTransport
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5SourcePieceStages Section5ReverseSupport Section5SupportEquivalence
open Section5SourcePieceComposition Section5SourcePieceNullImages
open scoped NNReal ENNReal
noncomputable section

private theorem ae_raw_fibers_of_supported_null_images
    {X : Type*} [MeasureSpace X] (first second : X → X) (firstSupport secondSupport : Set X)
    (good : ∀ᵐ initial ∂volume,
      (initial ∈ firstSupport ↔ initial ∈ secondSupport) ∧
        (initial ∈ firstSupport → first initial = second initial))
    (firstNull : ∀ bad : Set X, volume bad = 0 → volume (first '' (bad ∩ firstSupport)) = 0)
    (secondNull : ∀ bad : Set X, volume bad = 0 → volume (second '' (bad ∩ secondSupport)) = 0)
    (finiteFirst : ∀ output, {initial | first initial = output ∧ initial ∈ firstSupport}.Finite) :
    ∀ᵐ output : X ∂volume,
      (∀ density : X → ℝ,
        Summable (fun initial : {initial // first initial = output} =>
          firstSupport.indicator (fun x => |density x|) initial.1) ∧
        Summable (fun initial : {initial // second initial = output} =>
          secondSupport.indicator (fun x => |density x|) initial.1) ∧
        (∑' initial : {initial // first initial = output}, firstSupport.indicator density initial.1) =
          ∑' initial : {initial // second initial = output}, secondSupport.indicator density initial.1) ∧
      ∀ weight : X → ℝ≥0∞,
        (∑' initial : {initial // first initial = output}, firstSupport.indicator weight initial.1) =
          ∑' initial : {initial // second initial = output}, secondSupport.indicator weight initial.1 := by
  let regular := fun initial => (initial ∈ firstSupport ↔ initial ∈ secondSupport) ∧
    (initial ∈ firstSupport → first initial = second initial)
  let bad := {initial | ¬regular initial}
  have badNull : volume bad = 0 := ae_iff.mp good
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (firstNull bad badNull),
    measure_eq_zero_iff_ae_notMem.mp (secondNull bad badNull)] with output avoidsFirst avoidsSecond
  have indicators {E : Type} [Zero E] (density : X → E) :
      {initial | first initial = output}.indicator (firstSupport.indicator density) =
        {initial | second initial = output}.indicator (secondSupport.indicator density) := by
    funext initial
    by_cases agrees : regular initial
    · by_cases supported : initial ∈ firstSupport
      · have secondSupported := agrees.1.mp supported
        have same := agrees.2 supported
        simp only [indicator_apply, mem_ofPred_eq, ite_eq_left supported, ite_eq_left secondSupported, same]
      · have secondUnsupported := mt agrees.1.mpr supported
        simp only [indicator_apply, mem_ofPred_eq, ite_eq_right supported, ite_eq_right secondUnsupported, ite_self]
    · have firstZero : {initial | first initial = output}.indicator (firstSupport.indicator density) initial = 0 := by
        by_cases supported : initial ∈ firstSupport
        · have absent : first initial ≠ output := fun equal =>
            avoidsFirst ⟨initial, ⟨agrees, supported⟩, equal⟩
          simp only [indicator_apply, mem_ofPred_eq, ite_eq_right absent]
        · simp only [indicator_apply, mem_ofPred_eq, ite_eq_right supported, ite_self]
      have secondZero : {initial | second initial = output}.indicator (secondSupport.indicator density) initial = 0 := by
        by_cases supported : initial ∈ secondSupport
        · have absent : second initial ≠ output := fun equal =>
            avoidsSecond ⟨initial, ⟨agrees, supported⟩, equal⟩
          simp only [indicator_apply, mem_ofPred_eq, ite_eq_right absent]
        · simp only [indicator_apply, mem_ofPred_eq, ite_eq_right supported, ite_self]
      rw [firstZero, secondZero]
  have firstSummable (density : X → ℝ) :
      Summable (fun initial : {initial // first initial = output} => firstSupport.indicator density initial.1) := by
    apply (summable_subtype_iff_indicator (s := {initial | first initial = output})
      (f := firstSupport.indicator density)).mpr
    apply summable_of_hasFiniteSupport
    apply (finiteFirst output).subset
    intro initial nonzero
    change {initial | first initial = output}.indicator (firstSupport.indicator density) initial ≠ 0 at nonzero
    by_cases atOutput : first initial = output
    · by_cases supported : initial ∈ firstSupport
      · exact ⟨atOutput, supported⟩
      · exact False.elim (nonzero (by simp only [indicator_apply, mem_ofPred_eq, ite_eq_left atOutput, ite_eq_right supported]))
    · exact False.elim (nonzero (by simp only [indicator_apply, mem_ofPred_eq, ite_eq_right atOutput]))
  have secondSummable (density : X → ℝ) :
      Summable (fun initial : {initial // second initial = output} => secondSupport.indicator density initial.1) := by
    have total : Summable ({initial | first initial = output}.indicator (firstSupport.indicator density)) :=
      (summable_subtype_iff_indicator (s := {initial | first initial = output})
        (f := firstSupport.indicator density)).mp (firstSummable density)
    rw [indicators density] at total
    exact (summable_subtype_iff_indicator (s := {initial | second initial = output})
      (f := secondSupport.indicator density)).mpr total
  constructor
  · intro density
    refine ⟨firstSummable (fun x => |density x|), secondSummable (fun x => |density x|), ?_⟩
    calc
      _ = ∑' initial, {initial | first initial = output}.indicator
          (firstSupport.indicator density) initial := tsum_subtype _ _
      _ = ∑' initial, {initial | second initial = output}.indicator
          (secondSupport.indicator density) initial := by rw [indicators density]
      _ = _ := (tsum_subtype _ _).symm
  · intro weight
    calc
      _ = ∑' initial, {initial | first initial = output}.indicator
          (firstSupport.indicator weight) initial := tsum_subtype _ _
      _ = ∑' initial, {initial | second initial = output}.indicator
          (secondSupport.indicator weight) initial := by rw [indicators weight]
      _ = _ := (tsum_subtype _ _).symm

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The original whole replay and the actual T1/piece-flow/T2 composition,
with their OWN original mixed supports, have the same literal raw-fiber
transport on ONE output conull set before ALL densities. Both real series
are absolutely summable there by actual finite supported predecessors;
nonnegative weights may be infinite. Support and flow comparisons, null
images, and summability are proved internally. This does not yet rewrite
the composite fiber as the ordered product of individual piece operators. -/
theorem sourcePieceAllO_original_rawFiber_transport
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
    let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
    let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning (globalDeleted.deletion.transportNormalizedLineLabeling labels))).trajectory
        (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
        time (finCongr globalDeleted.deletion.lineCount_eq particle)
    let trajectories := fun (initial : Configuration d source.incidence.lineCount) piece time particle =>
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section5CausalReplayGoverning (pieceLabels piece))).trajectory
        (fun p => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw sequence piece
            ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) time
        ((pieceLabels piece) ((deleted piece).deletion.lineEquiv ((originalLabels piece).symm particle)))
    let wholeSupport := {initial | ∃ actual : AssociatedTopologicalReduction source epsilon (replay initial) tau.1,
      actual.lineParticleEquiv = labels}
    let pieceSupport := {initial | ∀ piece, ∃ actual : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (trajectories initial piece) tau.1, actual.lineParticleEquiv = originalLabels piece}
    let endpoint := fun initial => replay initial (associatedTransportTime source tau.1)
    let composite := equation594SourcePieceAllOComposition sequence deleted labels pieceLabels hd positive tau
    ∀ᵐ output : Configuration d source.incidence.lineCount ∂volume,
      (∀ density : Configuration d source.incidence.lineCount → ℝ,
        Summable (fun initial : {initial // endpoint initial = output} =>
          wholeSupport.indicator (fun x => |density x|) initial.1) ∧
        Summable (fun initial : {initial // composite initial = output} =>
          pieceSupport.indicator (fun x => |density x|) initial.1) ∧
        (∑' initial : {initial // endpoint initial = output}, wholeSupport.indicator density initial.1) =
          ∑' initial : {initial // composite initial = output}, pieceSupport.indicator density initial.1) ∧
      ∀ weight : Configuration d source.incidence.lineCount → ℝ≥0∞,
        (∑' initial : {initial // endpoint initial = output}, wholeSupport.indicator weight initial.1) =
          ∑' initial : {initial // composite initial = output}, pieceSupport.indicator weight initial.1 := by
  let source := equation588CandidateMoleculeData sequence
  let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
  let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (globalDeleted.deletion.transportNormalizedLineLabeling labels))).trajectory
      (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      time (finCongr globalDeleted.deletion.lineCount_eq particle)
  let trajectories := fun (initial : Configuration d source.incidence.lineCount) piece time particle =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (pieceLabels piece))).trajectory
      (fun p => equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece
          ((deleted piece).deletion.lineEquiv.symm ((pieceLabels piece).symm p))))) time
      ((pieceLabels piece) ((deleted piece).deletion.lineEquiv ((originalLabels piece).symm particle)))
  let wholeSupport := {initial | ∃ actual : AssociatedTopologicalReduction source epsilon (replay initial) tau.1,
    actual.lineParticleEquiv = labels}
  let pieceSupport := {initial | ∀ piece, ∃ actual : AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
    (trajectories initial piece) tau.1, actual.lineParticleEquiv = originalLabels piece}
  let endpoint := fun initial => replay initial (associatedTransportTime source tau.1)
  let composite := equation594SourcePieceAllOComposition sequence deleted labels pieceLabels hd positive tau
  have initialized (initial : Configuration d source.incidence.lineCount) : replay initial 0 = initial := by
    funext particle
    change (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (globalDeleted.deletion.transportNormalizedLineLabeling labels))).trajectory
      (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      0 (finCongr globalDeleted.deletion.lineCount_eq particle) = _
    rw [ModifiedDynamicsRegularRealization.trajectory_zero]
    exact globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle
  have queryIn : associatedTransportTime source tau.1 ∈ associatedReductionTimeWindow source tau.1 :=
    ⟨zero_le, le_rfl⟩
  apply ae_raw_fibers_of_supported_null_images endpoint composite wholeSupport pieceSupport
  · filter_upwards [ae_actualReduction_sourcePieceAllOStage_support sequence globalDeleted deleted labels originalLabels
      hd positive tau,
      ae_sourcePieceAllOStage_globalAllO_support sequence globalDeleted.deletion deleted labels pieceLabels originalLabels
        hd positive tau,
      ae_actualReduction_equation594_sourcePieceAllOComposition sequence globalDeleted deleted labels pieceLabels
        hd positive tau] with initial forward reverse composed
    constructor
    · constructor
      · rintro ⟨actual, named⟩
        intro piece
        obtain ⟨pieceActual, pieceNamed, _clocks⟩ := forward (replay initial) actual (initialized initial) named piece
        exact ⟨pieceActual, pieceNamed⟩
      · intro supported
        choose reductions named using supported
        obtain ⟨actual, actualNamed, _clocks⟩ := reverse reductions named
        exact ⟨actual, actualNamed⟩
    · rintro ⟨actual, named⟩
      exact (composed (replay initial) actual (initialized initial) named).symm
  · intro bad badNull
    have images := volume_associatedReduction_physicalQuery_image_eq_zero
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1 (associatedTransportTime source tau.1) queryIn bad badNull
    apply measure_mono_null _ images
    rintro output ⟨initial, ⟨inBad, actual, _named⟩, rfl⟩
    refine ⟨replay initial, actual, ?_, rfl⟩
    rw [initialized]
    exact inBad
  · intro bad badNull
    exact measure_mono_null (image_mono inter_subset_left)
      (volume_equation594SourcePieceAllOComposition_image_of_null sequence deleted labels pieceLabels hd positive tau bad badNull)
  · intro output
    apply (finite_associatedReduction_physicalQuery_predecessors tau.1
      (associatedTransportTime source tau.1) queryIn output).subset
    rintro initial ⟨atOutput, actual, _named⟩
    exact ⟨replay initial, actual, initialized initial, atOutput⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5RawFiberTransport
