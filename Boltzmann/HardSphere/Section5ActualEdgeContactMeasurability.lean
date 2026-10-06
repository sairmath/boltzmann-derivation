module

public import Boltzmann.HardSphere.Section5ActualMoleculeCoordinateReaders
public import Boltzmann.HardSphere.Section5MeasurableIncomingContactTime
public import Boltzmann.Molecule.Section5ActualPieceTimeCell
public import Boltzmann.HardSphere.Section5TopologicalInteractions

/-!
# Measurability of actual edge contact at a measurable query

The exact Definition 5.3 contact is read from the original two BODY
witnesses using their measurable edge phases and original time cells.
Both complete edge carriers, the closed observation window and the
non-strict incoming condition are retained. No reduction choice is assumed
measurable, and the truncation guard remains a separate factor.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Set Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The actual edge contact is exactly the original time-cell and affine
phase test, retaining both edge carriers and the closed time window. -/
theorem edgePrecollisionAt_iff_originalCoordinates
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {molecules : Definition53DisjointMoleculePair N ell}
    {initial : Definition51FullConfiguration d N}
    (context : EdgeContext hd positive Lambda Gamma tau molecules initial)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) (query : ℝ≥0) :
    EdgePrecollisionAt context firstEdge secondEdge query ↔
      query ≤ tau ∧
      query ∈ definition73OvSegmentTimeCell
        (fun atom => (context.firstReduction.reduction.events.eventTime atom : ℝ))
        (molecules.first.data.incidence.maximalOvSegmentOf firstEdge) ∧
      query ∈ definition73OvSegmentTimeCell
        (fun atom => (context.secondReduction.reduction.events.eventTime atom : ℝ))
        (molecules.second.data.incidence.maximalOvSegmentOf secondEdge) ∧
      Precollisional epsilon
        (Kinetic.freeTransport (query : ℝ) (context.firstEdgePiece firstEdge).virtualPhase)
        (Kinetic.freeTransport (query : ℝ) (context.secondEdgePiece secondEdge).virtualPhase) := by
  have phases (firstMember : query ∈ (context.firstEdgePiece firstEdge).times)
      (secondMember : query ∈ (context.secondEdgePiece secondEdge).times) :
      ParticlePairPrecollisionalAt epsilon
        (composedUnionTrajectory hd positive Lambda Gamma molecules initial) query
        (molecules.edgeParticlePair firstEdge secondEdge) ↔
      Precollisional epsilon
        (Kinetic.freeTransport (query : ℝ) (context.firstEdgePiece firstEdge).virtualPhase)
        (Kinetic.freeTransport (query : ℝ) (context.secondEdgePiece secondEdge).virtualPhase) := by
    have firstRead := (context.firstEdgePiece firstEdge).eq_freeTransport_virtualPhase firstMember
    have secondRead := (context.secondEdgePiece secondEdge).eq_freeTransport_virtualPhase secondMember
    have firstOwner := context.firstReduction.particleLines firstEdge
    have secondOwner := context.secondReduction.particleLines secondEdge
    change (context.firstEdgePiece firstEdge).particle = _ at firstOwner
    change (context.secondEdgePiece secondEdge).particle = _ at secondOwner
    rw [firstOwner] at firstRead
    rw [secondOwner] at secondRead
    have different : molecules.firstEdgeParticle firstEdge ≠ molecules.secondEdgeParticle secondEdge := by
      apply molecules.unionLabelEquivFin.injective.ne
      exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _
    rw [Definition53DisjointMoleculePair.edgeParticlePair,
      particlePairPrecollisionalAt_distinctParticlePair_iff]
    simp only [PrecollisionalAt,
      composedUnionTrajectory_firstEdgeParticle, composedUnionTrajectory_secondEdgeParticle,
      firstRead, secondRead, Precollisional]
    constructor
    · rintro ⟨normal, _different, contact⟩
      exact ⟨normal, contact⟩
    · rintro ⟨normal, contact⟩
      exact ⟨normal, different, contact⟩
  constructor
  · rintro ⟨inside, firstMember, secondMember, contact⟩
    exact ⟨inside.2,
      context.firstReduction.reduction.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece _ query firstMember,
      context.secondReduction.reduction.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece _ query secondMember,
      (phases firstMember secondMember).mp contact⟩
  · rintro ⟨bounded, firstCell, secondCell, contact⟩
    have firstMember := (context.firstReduction.reduction.mem_segmentPiece_iff_originalTimeCell
      firstEdge query (by simpa only [molecules.first.associatedTransportTime_eq] using bounded)).mpr firstCell
    have secondMember := (context.secondReduction.reduction.mem_segmentPiece_iff_originalTimeCell
      secondEdge query (by simpa only [molecules.second.associatedTransportTime_eq] using bounded)).mpr secondCell
    exact ⟨⟨zero_le, bounded⟩, firstMember, secondMember, (phases firstMember secondMember).mpr contact⟩

/-- Actual contact of the two original edges at any measurable input
dependent query is null measurable on the original ambient volume. -/
theorem nullMeasurableSet_actualEdgePrecollisionAt
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge)
    (query : Definition51FullConfiguration d N → ℝ≥0) (queryMeasurable : Measurable query) :
    NullMeasurableSet {initial | ∃ context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial,
      EdgePrecollisionAt context firstEdge secondEdge (query initial)} volume := by
  obtain ⟨firstPhases, firstTimes, firstPhasesMeasurable, firstTimesMeasurable, firstReads⟩ :=
    exists_measurable_actualMolecule_edgePhases_and_eventTimes hd positive Lambda Gamma tau molecules.first
  obtain ⟨secondPhases, secondTimes, secondPhasesMeasurable, secondTimesMeasurable, secondReads⟩ :=
    exists_measurable_actualMolecule_edgePhases_and_eventTimes hd positive Lambda Gamma tau molecules.second
  let firstClock := fun initial atom => (firstTimes initial atom : ℝ)
  let secondClock := fun initial atom => (secondTimes initial atom : ℝ)
  have firstClockMeasurable : Measurable firstClock := by
    exact measurable_pi_lambda _ (fun atom =>
      ((measurable_pi_apply atom).comp firstTimesMeasurable).coe_nnreal_real)
  have secondClockMeasurable : Measurable secondClock := by
    exact measurable_pi_lambda _ (fun atom =>
      ((measurable_pi_apply atom).comp secondTimesMeasurable).coe_nnreal_real)
  let contact : Definition51FullConfiguration d N → Prop := fun initial =>
    query initial ≤ tau.1 ∧
    query initial ∈ definition73OvSegmentTimeCell (firstClock initial)
      (molecules.first.data.incidence.maximalOvSegmentOf firstEdge) ∧
    query initial ∈ definition73OvSegmentTimeCell (secondClock initial)
      (molecules.second.data.incidence.maximalOvSegmentOf secondEdge) ∧
    Precollisional epsilon
      (Kinetic.freeTransport (query initial : ℝ) (firstPhases initial firstEdge))
      (Kinetic.freeTransport (query initial : ℝ) (secondPhases initial secondEdge))
  have contactMeasurable : MeasurableSet {initial | contact initial} := by
    have pairMeasurable : Measurable (fun initial =>
      (Kinetic.freeTransport (query initial : ℝ) (firstPhases initial firstEdge),
        Kinetic.freeTransport (query initial : ℝ) (secondPhases initial secondEdge))) := by
      dsimp only [Kinetic.freeTransport, position, velocity]
      fun_prop
    exact (measurableSet_le queryMeasurable measurable_const).inter
      ((measurableSet_originalOvSegmentTimeCell firstClock query firstClockMeasurable queryMeasurable _).inter
        ((measurableSet_originalOvSegmentTimeCell secondClock query secondClockMeasurable queryMeasurable _).inter
          ((measurableSet_precollisionalPhasePair positive).preimage pairMeasurable)))
  have firstBody := nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau molecules.first
  have secondBody := nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau molecules.second
  apply ((firstBody.inter secondBody).inter contactMeasurable.nullMeasurableSet).congr
  apply Filter.Eventually.of_forall
  intro initial
  have reads (context : EdgeContext hd positive Lambda Gamma tau.1 molecules initial) :
      contact initial ↔ EdgePrecollisionAt context firstEdge secondEdge (query initial) := by
    have firstRead := firstReads initial context.firstReduction
    have secondRead := secondReads initial context.secondReduction
    have firstTimesEq : firstClock initial =
        (fun atom => (context.firstReduction.reduction.events.eventTime atom : ℝ)) := by
      funext atom
      exact congrArg (fun time : ℝ≥0 => (time : ℝ)) (firstRead.2 atom)
    have secondTimesEq : secondClock initial =
        (fun atom => (context.secondReduction.reduction.events.eventTime atom : ℝ)) := by
      funext atom
      exact congrArg (fun time : ℝ≥0 => (time : ℝ)) (secondRead.2 atom)
    rw [edgePrecollisionAt_iff_originalCoordinates]
    dsimp only [contact]
    rw [firstTimesEq, secondTimesEq, firstRead.1 firstEdge, secondRead.1 secondEdge]
    rfl
  apply propext
  change ((actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 molecules.first initial ∧
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 molecules.second initial) ∧ contact initial) ↔ _
  constructor
  · rintro ⟨⟨⟨first⟩, ⟨second⟩⟩, happens⟩
    exact ⟨⟨first, second⟩, (reads ⟨first, second⟩).mp happens⟩
  · rintro ⟨context, happens⟩
    exact ⟨⟨⟨context.firstReduction⟩, ⟨context.secondReduction⟩⟩, (reads context).mpr happens⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
