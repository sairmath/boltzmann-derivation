module

public import Boltzmann.HardSphere.CanonicalCollisionWordRegularState
public import Boltzmann.HardSphere.CanonicalCollisionWordAssembledIdentity
public import Boltzmann.HardSphere.CanonicalCollisionWordAssociatedEvents
public import Boltzmann.Molecule.Definition73AssembledGeneralAdmissibility
public import Boltzmann.Molecule.Definition73AssembledGeneralPieceEquivalence
public import Boltzmann.Molecule.Definition73AssembledCollisionIncidence
public import Boltzmann.Molecule.Definition73SegmentTimeCellGerms

/-!
# The full closed reduction of the actual incoming-history continuation

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.8 and
3.15--3.17, Definition 3.22 and Remark 3.24, Definition 7.3 and
Remark 7.4(1), printed pages 25--30, 32--33 and 64--67. The actual
strict collision word constructs the existing full associated reduction
of its literal incoming-history free continuation on the supplied CLOSED
ambient horizon ell*tau. The history query may be smaller than that horizon.

All thirteen certificate fields are derived. The existing genuine
maximal-segment/global-piece equivalence retains every original segment,
isolated particle, whole time cell and unbounded final piece. Actual
incidence supplies both side germs and actual particle participation.
The original C-atoms name the actual closed-window collision occurrences;
the empty original O-atom carrier does not exclude incidental overlaps.

Only CLOSED atom-time and layer windows are used. Original zero-time and
grid-boundary collisions strictly before the query remain. No noGrid,
strict D, supplied alignment, singleton-segment shortcut or reduction
existence premise occurs. The trajectory reduced is the proved literal
continuation, not the original trajectory's unrestricted future. No
governing-oracle identification, Footnote-6 repair, measurability or
almost-everywhere assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem localizeClosedWordAdmissibleTrajectory
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon trajectory) (times : Set ℝ≥0) :
    AdmissibleTrajectoryOn epsilon trajectory times where
  piecewiseAffine particle := by
    obtain ⟨breaks, discrete, flight⟩ := admissible.piecewiseAffine particle
    refine ⟨breaks, discrete.mono Set.inter_subset_left, ?_⟩
    intro first last _ _ ordered disjoint
    exact flight first last ordered disjoint
  positionContinuous particle := (admissible.positionContinuous particle).continuousOn
  velocityLeftContinuous particle time _ :=
    (admissible.velocityLeftContinuous particle time).mono Set.inter_subset_right
  discontinuityTimesDiscrete :=
    admissible.discontinuityTimesDiscrete.mono Set.inter_subset_left
  collisionLaw _ discontinuity := admissible.collisionLaw discontinuity

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

/-- Proof-local transport along the actual assembly identity. Event clocks
are read explicitly before deriving the genuine incidence fields. -/
private def strictPastCollisionWordReductionOfAssembly
    (trajectory : RawTrajectory d N)
    (assembly :
      (physicalCollisionWordRawIncidence_linePathWellFormed
        regular.strictPastCollisionOrderedPairs).definition73AssembledTrajectory
          regular.strictPastCollisionWordLineLabeling
          (certificate.strictPastCollisionWordEdgePhases regular)
          (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) = trajectory)
    (events : AssociatedAtomEventCorrespondence
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound)
      epsilon trajectory tau.1)
    (eventTime : ∀ atom, events.eventTime atom = regular.strictPastCollisionWordAtomTime atom) :
    AssociatedTopologicalReduction
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound)
      epsilon trajectory tau.1 := by
  subst trajectory
  let data := regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound
  let hpath : data.incidence.LinePathWellFormed :=
    physicalCollisionWordRawIncidence_linePathWellFormed regular.strictPastCollisionOrderedPairs
  let labels : NormalizedLineLabeling data.incidence := regular.strictPastCollisionWordLineLabeling
  let presentations : data.incidence.Definition73AtomBranchPresentationFamily :=
    physicalCollisionWordAtomBranchPresentationFamily regular.strictPastCollisionOrderedPairs
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    certificate.strictPastCollisionWordAssociatedState regular
  have regularState : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    certificate.strictPastCollisionWordAssociatedState_all_mem_regularContactStateSet regular
  have order : ∀ parent child, data.incidence.Parent parent child →
      state.2 child < state.2 parent :=
    regular.strictPastCollisionWordAtomTime_lt_of_parent
  have injective : Function.Injective state.2 :=
    regular.strictPastCollisionWordMoleculeData_realTime_injective ell ellPositive tau queryBound
  have times (atom : data.incidence.Atom) :
      0 ≤ state.2 atom ∧ state.2 atom ≤ (associatedTransportTime data tau.1 : ℝ) := by
    constructor
    · exact (regular.strictPastCollisionWordAtomTime atom).2
    · have bounded : regular.strictPastCollisionWordAtomTime atom ≤
          associatedTransportTime data tau.1 := by
        rw [regular.strictPastCollisionWordMoleculeData_associatedTransportTime
          ell ellPositive tau queryBound]
        exact (regular.strictPastCollisionWordAtomTime_spec atom).2.le.trans queryBound
      exact (NNReal.coe_le_coe).2 bounded
  let pieces := hpath.definition73AssembledGeneralSegmentPieceEquiv labels presentations
    certificate.diameter_positive state regularState order injective
    (associatedTransportTime data tau.1) times
  have pieceSpec (segment : data.incidence.MaximalOvSegment)
      (edge : data.incidence.Edge) (member : edge ∈ segment.1) :
      (pieces segment).1.particle = labels (data.incidence.lineOfEdge edge) ∧
        (pieces segment).1.times = definition73OvSegmentTimeCell state.2 segment ∧
          (pieces segment).1.virtualPhase = state.1 edge :=
    hpath.definition73AssembledGeneralSegmentPieceEquiv_spec labels presentations
      certificate.diameter_positive state regularState order injective
      (associatedTransportTime data tau.1) times segment edge member
  have clock (atom : data.incidence.Atom) :
      events.eventTime atom = (⟨state.2 atom, (times atom).1⟩ : ℝ≥0) := by
    rw [eventTime atom]
    rfl
  refine
    { dimension_at_least_two := certificate.dimension_at_least_two
      lowestLayerPositive := by exact le_rfl
      epsilon_pos := certificate.diameter_positive
      tau_pos := tau.2
      moleculeWellFormed := regular.strictPastCollisionWordMoleculeData_wellFormed
        ell ellPositive tau queryBound
      trajectoryAdmissible := localizeClosedWordAdmissibleTrajectory
        (hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
          labels presentations certificate.diameter_positive state regularState order injective)
        (associatedReductionTimeWindow data tau.1)
      segmentPieceEquiv := pieces
      events := events
      collision_incidence := ?_
      overlap_incidence := ?_
      parent_time_order := ?_
      sameLine_sameParticle := ?_
      layer_time := ?_ }
  · intro atom segment side incidence
    obtain ⟨edge, member, incidence⟩ := incidence
    have properties := pieceSpec segment edge member
    have collisionTime : (events.collisionEquiv atom).time =
        (⟨state.2 atom.1, (times atom.1).1⟩ : ℝ≥0) :=
      (events.collision_time atom).symm.trans (clock atom.1)
    change (pieces segment).1.ApproachesTimeFromSide side (events.collisionEquiv atom).time ∧
      ParticleParticipatesInCollisionAt epsilon
        (hpath.definition73AssembledTrajectory labels state.1 state.2)
        (events.collisionEquiv atom).time (pieces segment).1.particle
    rw [collisionTime]
    constructor
    · exact hpath.approachesTimeFromSide_of_times_eq_definition73OvSegmentTimeCell
        state.2 order (fun current => (times current).1)
        segment (pieces segment).1 side member incidence properties.2.1
    · rw [properties.1]
      exact (hpath.particleParticipates_definition73AssembledTrajectory_iff_incidence
        labels certificate.diameter_positive state injective order (presentations atom.1)
        atom.2 (regularState atom.1) (times atom.1).1
        (data.incidence.lineOfEdge edge) side).mpr ⟨edge, incidence, rfl⟩
  · intro atom _segment _side _incidence
    exact ((regular.strictPastCollisionWordMoleculeData_overlapAtom_isEmpty
      ell ellPositive tau queryBound).false atom).elim
  · intro parent child related
    rw [clock child, clock parent]
    exact order parent child related
  · intro first second sameLine
    obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameOwner⟩ := sameLine
    exact (pieceSpec first firstEdge firstMember).1.trans
      ((congrArg labels sameOwner).trans (pieceSpec second secondEdge secondMember).1.symm)
  · intro atom
    rw [eventTime atom]
    exact regular.strictPastCollisionWordAssociatedEvents_layer_time
      ell ellPositive tau queryBound atom

/-- Transport keeps the supplied actual event correspondence, not merely
an extensionally equal event clock or an arbitrary new bijection. -/
private theorem strictPastCollisionWordReductionOfAssembly_events
    (trajectory : RawTrajectory d N)
    (assembly :
      (physicalCollisionWordRawIncidence_linePathWellFormed
        regular.strictPastCollisionOrderedPairs).definition73AssembledTrajectory
          regular.strictPastCollisionWordLineLabeling
          (certificate.strictPastCollisionWordEdgePhases regular)
          (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) = trajectory)
    (events : AssociatedAtomEventCorrespondence
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound)
      epsilon trajectory tau.1)
    (eventTime : ∀ atom, events.eventTime atom = regular.strictPastCollisionWordAtomTime atom) :
    (strictPastCollisionWordReductionOfAssembly certificate regular ell ellPositive tau queryBound
      trajectory assembly events eventTime).events = events := by
  subst trajectory
  rfl

/-- The entire existing associated reduction of the actual incoming-history
continuation, with CLOSED layers and no noGrid or strict-domain premise. -/
def strictPastCollisionWordClosedReduction :
    AssociatedTopologicalReduction
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau.1 :=
  strictPastCollisionWordReductionOfAssembly certificate regular ell ellPositive tau queryBound
    (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
    (certificate.strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation regular)
    (regular.strictPastCollisionWordAssociatedEvents ell ellPositive tau queryBound)
    (regular.strictPastCollisionWordAssociatedEvents_eventTime ell ellPositive tau queryBound)

/-- The full reduction retains the already constructed actual closed
collision equivalence and empty-domain overlap embedding exactly. -/
theorem strictPastCollisionWordClosedReduction_events :
    (certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound).events =
      regular.strictPastCollisionWordAssociatedEvents ell ellPositive tau queryBound :=
  strictPastCollisionWordReductionOfAssembly_events certificate regular ell ellPositive tau queryBound
    (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
    (certificate.strictPastCollisionWordAssembledTrajectory_eq_historyFreeContinuation regular)
    (regular.strictPastCollisionWordAssociatedEvents ell ellPositive tau queryBound)
    (regular.strictPastCollisionWordAssociatedEvents_eventTime ell ellPositive tau queryBound)

/-- Every represented event retains its SAME original nonnegative clock,
including zero and all closed layer-grid endpoints before the query. -/
theorem strictPastCollisionWordClosedReduction_eventTime
    (atom : (regular.strictPastCollisionWordMoleculeData
      ell ellPositive tau queryBound).incidence.Atom) :
    (certificate.strictPastCollisionWordClosedReduction
      regular ell ellPositive tau queryBound).events.eventTime atom =
      regular.strictPastCollisionWordAtomTime atom := by
  rw [certificate.strictPastCollisionWordClosedReduction_events]
  rfl

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
