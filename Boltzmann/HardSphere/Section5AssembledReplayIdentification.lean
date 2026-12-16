module

public import Boltzmann.HardSphere.Section5CausalReductionCollisionLaw
public import Boltzmann.HardSphere.AlexanderWellDefinedness
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness
public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73AssembledFreeFlightLaw
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates

/-!
# Identify the actual assembled C-trajectory with the selected replay flow

The original regular associated state constructs its reduction, labels,
initial configuration, collision law and pointwise free flight. Alexander's
selected replay certificate at that same initial configuration then agrees
with the assembly through the original closed associated horizon. Neither
a candidate certificate nor a governing-collision catalogue is an input.

The initial chart is the existing inverse bottom-clock chart, including its
phase transport. The proof uses actual strict-prefix histories and their
enabled atoms; a zero layer code is never used to exclude collisions.
The pointwise result retains its good-initial-state condition. The exact
volume-preserving bottom chart then removes that condition on one ordinary
all-bottom conull set, before every compatible regular state is queried.
This identifies the constructed causal replay flow, not the unresolved
general-molecule oracle, every fixed-root fiber or all of Proposition 3.25.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal

noncomputable section

/-- The selected causal replay flow has the actual assembled closed prefix
at the original inverse-clock bottom initial configuration. All certificates,
finite histories, local collision tests and free-flight laws are derived. -/
theorem section5Assembled_prefixEquivalent_alexanderReplay
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (onlyC : data.IsCMolecule)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
    let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      hWF.lineEndWellFormed labels d
      ((definition73BottomClockOriginMeasurableEquiv origin).symm
        (definition73BottomEndPhaseRestriction state.1))
    initial ∉ alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon →
      TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
        ((alexanderModifiedDynamicsRegularRealization hd hepsilon
          (section5CausalReplayGoverning labels)).trajectory initial)
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  let initial := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hWF.lineEndWellFormed labels d
    ((definition73BottomClockOriginMeasurableEquiv origin).symm
      (definition73BottomEndPhaseRestriction state.1))
  let gamma := hWF.linePathWellFormed.definition73AssembledTrajectory
    labels shifted.1 shifted.2
  let horizon := associatedTransportTime data tau.1
  let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  change initial ∉ alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon →
    TrajectoryPrefixEquivalent horizon (realization.trajectory initial) gamma
  intro good
  let source := realization.certificate initial good
  have sourceTrajectory : realization.trajectory initial = source.trajectory :=
    realization.extendTrajectory_eq_certificate _ good
  rw [sourceTrajectory]
  have shiftedRegular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have shiftedOrder : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child related
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child related) origin
  have shiftedInjective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    exact sub_left_inj.mp equal
  have admissible : AdmissibleTrajectory epsilon gamma :=
    hWF.linePathWellFormed.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon shifted shiftedRegular shiftedOrder shiftedInjective
  have motion : OriginalFreeFlightTrajectory epsilon gamma :=
    hWF.linePathWellFormed.originalFreeFlightTrajectory_definition73AssembledTrajectory_of_allRegular
      labels presentations hepsilon shifted shiftedRegular shiftedOrder shiftedInjective
  let reduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  have actualLabels : reduction.lineParticleEquiv = labels :=
    hWF.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective
  have candidateRegular : RegularTrajectoryOn epsilon gamma horizon :=
    reduction.section5_regularTrajectoryOn_of_admissible admissible horizon le_rfl
  have initialEq : gamma 0 = initial :=
    hWF.definition73AssembledGeneralAssociatedReduction_initialConfiguration hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective
  have collisions : ∀ time : ℝ≥0, time < horizon →
      ∀ pair : DistinctParticlePair data.incidence.lineCount,
        ParticlePairCollisionAt epsilon gamma time pair ↔
          ModifiedCollisionEnabledAt (section5CausalReplayGoverning labels)
            gamma candidateRegular.admissible time pair := by
    intro time before pair
    have actual := reduction.section5_causalReplayCollision_iff_of_admissible
      admissible before.le onlyC pair
    rw [actualLabels] at actual
    exact actual
  apply source.prefixEquivalent_of_localGoverningLaws
    (source.regularTrajectoryOn_of_notMem_exceptional good horizon)
    candidateRegular initialEq collisions
  intro particle time before notEnabled
  apply motion particle time
  intro originalCollision
  obtain ⟨partner, normal, collision⟩ :=
    (admissible.particleCollisionAt_iff_originalParticleCollisionAt particle time).mpr
      originalCollision
  have actual : ParticlePairCollisionAt epsilon gamma time
      (distinctParticlePair particle partner collision.precollisional.1) :=
    (particlePairCollisionAt_distinctParticlePair_iff collision.precollisional.1).mpr
      ⟨normal, collision⟩
  exact notEnabled ⟨partner, collision.precollisional.1,
    (collisions time before _).mp actual⟩

/-- One original all-bottom volume good set works for every regular
associated state with that bottom tuple. The exceptional-state condition
is pulled back through the literal inverse clock and normalized chart;
no statement about every fixed-root fiber is inferred. -/
theorem section5Assembled_ae_bottom_prefixEquivalent_alexanderReplay
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (onlyC : data.IsCMolecule) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau →
        Function.Injective state.2 →
        let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
        TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
          ((alexanderModifiedDynamicsRegularRealization hd hepsilon
            (section5CausalReplayGoverning labels)).trajectory
              (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
                hWF.lineEndWellFormed labels d
                ((definition73BottomClockOriginMeasurableEquiv origin).symm bottom)))
          (hWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let initial := fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      hWF.lineEndWellFormed labels d
      ((definition73BottomClockOriginMeasurableEquiv origin).symm bottom)
  have clock : MeasurePreserving
      (definition73BottomClockOriginMeasurableEquiv
        (d := d) (M := data.incidence) origin).symm volume volume := by
    change MeasurePreserving
      (fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
        fun edge => Kinetic.freeTransport origin (bottom edge)) volume volume
    exact volume_preserving_pi fun _ => Kinetic.measurePreserving_freeTransport origin
  have chart : MeasurePreserving initial volume volume :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      hWF.lineEndWellFormed labels).comp clock
  have goodAE :
      ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
        initial bottom ∉ alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon :=
    chart.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp
        (volume_alexanderDynamicalExceptionalSet hepsilon))
  filter_upwards [goodAE] with bottom good
  intro state sameBottom regular domain injective
  have stateGood : initial (definition73BottomEndPhaseRestriction state.1) ∉
      alexanderDynamicalExceptionalSet d data.incidence.lineCount epsilon := by
    rw [sameBottom]
    exact good
  have comparison := hWF.section5Assembled_prefixEquivalent_alexanderReplay
    hd hlowest labels presentations tau hepsilon state onlyC regular domain injective stateGood
  simpa only [sameBottom] using comparison

end

end Boltzmann.Molecule.MoleculeData.WellFormed
