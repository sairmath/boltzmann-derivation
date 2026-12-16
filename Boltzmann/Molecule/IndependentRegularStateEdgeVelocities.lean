module

public import Boltzmann.Molecule.IndependentGrowingPrefixNullAvoidance
public import Boltzmann.Molecule.Definition73EveryEdgeGrowingFrontier

/-!
# Independent original-edge velocities differ at almost every bottom pair

The equal-velocity diagonal is null in positive-dimensional velocity product
volume, by its singleton sections. The genuine coordinate evaluations on
each ORIGINAL all-line phase carrier preserve null sets, as does their
product. This proves the selected-velocity cylinder null in the full live
product volume without discarding or normalizing any complementary phase
coordinates.

Every fixed original edge is read at a combinatorially selected stopped
frontier. The count is chosen BEFORE either all-edge/time state. The proved
two-prefix null avoidance therefore implies that, at almost every pair of
original bottoms, ALL compatible fully regular states have unequal selected
edge velocities. A finite intersection makes this simultaneous for every
original edge pair, still before both state quantifiers.

This is a bottom-reference-volume statement for the genuine original finite
carriers. No fixed-bottom absolute continuity, independent selected marginal
volume identity, measurable state selection, physical subset chart, actual
trajectory, contact-time uniqueness or union-flow identity is assumed or
claimed. Empty and atom-free lines remain in the original carriers.

Source: Definitions 3.1, 5.1(3), 5.3 and 7.3, Remark 7.4(1), and the local
calculation (7.15) of the locked arXiv:2408.07818v3 paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Measure

noncomputable section

/-- The literal equal-velocity cylinder on TWO original live carriers has
zero full product volume. Complementary coordinates are never normalized. -/
theorem volume_definition73IndependentLineVelocityDiagonal
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ} (hd : 0 < d)
    (firstLine : firstMolecule.Line) (secondLine : secondMolecule.Line) :
    ((volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)))
      {phases | Boltzmann.velocity (phases.1 firstLine) =
        Boltzmann.velocity (phases.2 secondLine)} = 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have diagonalNull : ((volume : Measure (Velocity d)).prod
      (volume : Measure (Velocity d))) {velocities | velocities.1 = velocities.2} = 0 := by
    apply measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_fst measurable_snd)
    apply Filter.Eventually.of_forall
    intro firstVelocity
    change (volume : Measure (Velocity d)) {secondVelocity | firstVelocity = secondVelocity} = 0
    simpa only [Set.ofPred_eq_eq_singleton'] using
      (measure_singleton firstVelocity : (volume : Measure (Velocity d)) {firstVelocity} = 0)
  have reader (molecule : RawIncidence) (line : molecule.Line) :
      QuasiMeasurePreserving
        (fun phases : Definition73LinePhaseConfiguration d molecule ↦
          Boltzmann.velocity (phases line))
        (volume : Measure (Definition73LinePhaseConfiguration d molecule))
        (volume : Measure (Velocity d)) := by
    have evaluate : QuasiMeasurePreserving
        (fun phases : Definition73LinePhaseConfiguration d molecule ↦ phases line)
        (volume : Measure (Definition73LinePhaseConfiguration d molecule))
        (volume : Measure (PhasePoint d)) := by
      simpa only [volume_pi] using
        (Measure.quasiMeasurePreserving_eval
          (fun _ : molecule.Line ↦ (volume : Measure (PhasePoint d))) line)
    exact (quasiMeasurePreserving_snd
      (μ := (volume : Measure (Position d)))
      (ν := (volume : Measure (Velocity d)))).comp evaluate
  exact (MeasureTheory.QuasiMeasurePreserving.prodMap
    (reader firstMolecule firstLine) (reader secondMolecule secondLine)).preimage_null diagonalNull

variable {firstMolecule secondMolecule : RawIncidence} {d : ℕ}
    (firstSchedule : firstMolecule.Definition73AtomLinearization)
    (secondSchedule : secondMolecule.Definition73AtomLinearization)
    (firstPath : firstMolecule.LinePathWellFormed)
    (secondPath : secondMolecule.LinePathWellFormed)
    (firstPresentations : firstMolecule.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondMolecule.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)

include firstSchedule secondSchedule firstPath secondPath hd hepsilon

/-- For a fixed pair of original edges, ONE joint bottom-volume exceptional
set works for every pair of compatible fully regular original states. -/
theorem ae_definition73IndependentRegularStates_edge_velocities_ne
    (firstEdge : firstMolecule.Edge) (secondEdge : secondMolecule.Edge) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d firstMolecule ×
        Definition73BottomEndPhaseConfiguration d secondMolecule
      ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule))),
      ∀ (firstState : Definition73AllEdgeRealAssociatedVariables d firstMolecule)
        (secondState : Definition73AllEdgeRealAssociatedVariables d secondMolecule),
        definition73BottomEndPhaseRestriction firstState.1 = bottom.1 →
        definition73BottomEndPhaseRestriction secondState.1 = bottom.2 →
        (∀ atom : firstMolecule.Atom,
          firstState ∈ (firstPresentations atom).definition73RegularContactStateSet epsilon) →
        (∀ atom : secondMolecule.Atom,
          secondState ∈ (secondPresentations atom).definition73RegularContactStateSet epsilon) →
        Boltzmann.velocity (firstState.1 firstEdge) ≠
          Boltzmann.velocity (secondState.1 secondEdge) := by
  obtain ⟨firstCount, hfirst, firstRead⟩ :=
    firstSchedule.definition73GrowingLivePhaseReader_exists_originalEdge
      firstPath firstPresentations firstEdge d
  obtain ⟨secondCount, hsecond, secondRead⟩ :=
    secondSchedule.definition73GrowingLivePhaseReader_exists_originalEdge
      secondPath secondPresentations secondEdge d
  let bad : Set (Definition73LinePhaseConfiguration d firstMolecule ×
      Definition73LinePhaseConfiguration d secondMolecule) :=
    {phases | Boltzmann.velocity (phases.1 (firstMolecule.lineOfEdge firstEdge)) =
      Boltzmann.velocity (phases.2 (secondMolecule.lineOfEdge secondEdge))}
  have measurableBad : MeasurableSet bad :=
    measurableSet_eq_fun (by unfold Boltzmann.velocity; fun_prop)
      (by unfold Boltzmann.velocity; fun_prop)
  have nullBad : ((volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule))) bad = 0 :=
    volume_definition73IndependentLineVelocityDiagonal hd
      (firstMolecule.lineOfEdge firstEdge) (secondMolecule.lineOfEdge secondEdge)
  have good := ae_definition73IndependentGrowingLiveReaders_notMem_of_volume_null
    firstSchedule secondSchedule firstPath secondPath firstPresentations secondPresentations
    hd (epsilon := epsilon) hepsilon firstCount secondCount hfirst hsecond bad measurableBad nullBad
  filter_upwards [good] with bottom avoids
  intro firstState secondState firstBoundary secondBoundary firstRegular secondRegular same
  apply avoids firstState secondState firstBoundary secondBoundary
    (fun atom _ ↦ firstRegular atom) (fun atom _ ↦ secondRegular atom)
  change Boltzmann.velocity
      (firstSchedule.definition73GrowingLivePhaseReader
        firstPath firstPresentations firstCount hfirst
        (firstSchedule.definition73GrowingHistoryPrefixProjection hfirst
          (definition73AtomOutputHistoryMeasurableEquiv firstPath firstPresentations firstState))
        (firstMolecule.lineOfEdge firstEdge)) =
    Boltzmann.velocity
      (secondSchedule.definition73GrowingLivePhaseReader
        secondPath secondPresentations secondCount hsecond
        (secondSchedule.definition73GrowingHistoryPrefixProjection hsecond
          (definition73AtomOutputHistoryMeasurableEquiv secondPath secondPresentations secondState))
        (secondMolecule.lineOfEdge secondEdge))
  rw [firstRead firstState, secondRead secondState]
  exact same

/-- The same joint exceptional set can be chosen BEFORE both full states
and ALL original edge pairs. The edge intersection is finite, not a
state-dependent or uncountable intersection. -/
theorem ae_definition73IndependentRegularStates_all_edge_velocities_ne :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d firstMolecule ×
        Definition73BottomEndPhaseConfiguration d secondMolecule
      ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule))),
      ∀ (firstState : Definition73AllEdgeRealAssociatedVariables d firstMolecule)
        (secondState : Definition73AllEdgeRealAssociatedVariables d secondMolecule),
        definition73BottomEndPhaseRestriction firstState.1 = bottom.1 →
        definition73BottomEndPhaseRestriction secondState.1 = bottom.2 →
        (∀ atom : firstMolecule.Atom,
          firstState ∈ (firstPresentations atom).definition73RegularContactStateSet epsilon) →
        (∀ atom : secondMolecule.Atom,
          secondState ∈ (secondPresentations atom).definition73RegularContactStateSet epsilon) →
        ∀ (firstEdge : firstMolecule.Edge) (secondEdge : secondMolecule.Edge),
          Boltzmann.velocity (firstState.1 firstEdge) ≠
            Boltzmann.velocity (secondState.1 secondEdge) := by
  have each := fun (firstEdge : firstMolecule.Edge) (secondEdge : secondMolecule.Edge) ↦
    ae_definition73IndependentRegularStates_edge_velocities_ne
      firstSchedule secondSchedule firstPath secondPath firstPresentations secondPresentations
      hd hepsilon firstEdge secondEdge
  have simultaneous := ae_all_iff.mpr fun firstEdge ↦ ae_all_iff.mpr (each firstEdge)
  filter_upwards [simultaneous] with bottom allEdges
  intro firstState secondState firstBoundary secondBoundary firstRegular secondRegular
    firstEdge secondEdge
  exact allEdges firstEdge secondEdge firstState secondState firstBoundary secondBoundary
    firstRegular secondRegular

end

end Boltzmann.Molecule
