module

public import Boltzmann.Molecule.IndependentGrowingPrefixNullAvoidance
public import Boltzmann.Molecule.Definition73EveryEdgeGrowingFrontier
public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Independent actual edges avoid contact at a fixed clock

Both original edges are read at their own combinatorially chosen genuine
growing frontiers. Sphere nullity in one selected live phase and Fubini
give a product-volume null set. Actual independent prefix domination then
fixes one bottom exceptional set before either regular state is chosen.
The clock is fixed before the AE quantifier; no recorded clocks are
declared independent of their own histories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Measure

noncomputable section

private theorem phase_contact_null
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ) (center : Position d) :
    volume {phase : PhasePoint d |
      dist (Kinetic.freeTransport time phase).1 center = epsilon} = 0 := by
  have sourceEq : {phase : PhasePoint d |
      dist (Kinetic.freeTransport time phase).1 center = epsilon} =
      Kinetic.freeTransport time ⁻¹'
        (Metric.sphere center epsilon ×ˢ (Set.univ : Set (Velocity d))) := by
    ext phase
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Metric.mem_sphere, Set.mem_univ, and_true]
  rw [sourceEq,
    (Kinetic.measurePreserving_freeTransport time).measure_preimage
      (Metric.isClosed_sphere.measurableSet.prod MeasurableSet.univ).nullMeasurableSet,
    phasePoint_volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_sphere_of_ne_zero volume center he.ne', zero_mul]

/-- Every fixed original edge pair avoids positive-radius contact at a
fixed clock, uniformly over all compatible fully regular states after ONE
joint original-bottom AE quantifier. -/
theorem ae_definition73IndependentRegularStates_no_edge_contact_at_fixed_time
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ}
    (firstSchedule : firstMolecule.Definition73AtomLinearization)
    (secondSchedule : secondMolecule.Definition73AtomLinearization)
    (firstPath : firstMolecule.LinePathWellFormed)
    (secondPath : secondMolecule.LinePathWellFormed)
    (firstPresentations : firstMolecule.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondMolecule.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (time : ℝ) (firstEdge : firstMolecule.Edge) (secondEdge : secondMolecule.Edge) :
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
        dist (Kinetic.freeTransport time (secondState.1 secondEdge)).1
          (Kinetic.freeTransport time (firstState.1 firstEdge)).1 ≠ epsilon := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  obtain ⟨firstCount, hfirst, firstRead⟩ :=
    firstSchedule.definition73GrowingLivePhaseReader_exists_originalEdge
      firstPath firstPresentations firstEdge d
  obtain ⟨secondCount, hsecond, secondRead⟩ :=
    secondSchedule.definition73GrowingLivePhaseReader_exists_originalEdge
      secondPath secondPresentations secondEdge d
  let bad : Set (Definition73LinePhaseConfiguration d firstMolecule ×
      Definition73LinePhaseConfiguration d secondMolecule) :=
    {phases | dist (Kinetic.freeTransport time (phases.2 (secondMolecule.lineOfEdge secondEdge))).1
      (Kinetic.freeTransport time (phases.1 (firstMolecule.lineOfEdge firstEdge))).1 = epsilon}
  have measurableBad : MeasurableSet bad := by
    apply measurableSet_eq_fun _ measurable_const
    dsimp only [Kinetic.freeTransport]
    fun_prop
  have nullBad : ((volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule))) bad = 0 := by
    apply Measure.measure_prod_null_of_ae_null measurableBad
    filter_upwards [] with firstPhases
    have evaluate : QuasiMeasurePreserving
        (fun phases : Definition73LinePhaseConfiguration d secondMolecule =>
          phases (secondMolecule.lineOfEdge secondEdge)) volume volume := by
      simpa only [volume_pi] using (Measure.quasiMeasurePreserving_eval
        (fun _ : secondMolecule.Line => (volume : Measure (PhasePoint d)))
        (secondMolecule.lineOfEdge secondEdge))
    exact evaluate.preimage_null (phase_contact_null hepsilon time
      (Kinetic.freeTransport time (firstPhases (firstMolecule.lineOfEdge firstEdge))).1)
  filter_upwards [ae_definition73IndependentGrowingLiveReaders_notMem_of_volume_null
    firstSchedule secondSchedule firstPath secondPath firstPresentations secondPresentations
    hd hepsilon firstCount secondCount hfirst hsecond bad measurableBad nullBad] with bottom avoids
  intro firstState secondState firstBoundary secondBoundary firstRegular secondRegular
  have avoided := avoids firstState secondState firstBoundary secondBoundary
    (fun atom _ => firstRegular atom) (fun atom _ => secondRegular atom)
  dsimp only [bad, Set.mem_ofPred_eq] at avoided
  rw [firstRead, secondRead] at avoided
  exact avoided

end

end Boltzmann.Molecule
