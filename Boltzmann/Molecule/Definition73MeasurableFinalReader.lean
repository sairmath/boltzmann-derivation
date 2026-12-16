module

public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability
public import Boltzmann.Molecule.Definition73RegularJointScheduleIndependence
public import Boltzmann.Molecule.Definition73ActualReductionFinalCoordinates
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates
public import Boltzmann.Molecule.AssociatedReductionNormalizedInitialCoordinates

/-!
# A measurable final reader for actual reductions in one original label fiber

The genuine raw bottom kernel makes every constrained regular-extension
event measurable. Complete regular extensions with the same bottom are
unique. Consequently their clocked top reader, extended by zero where
there is no regular extension, is measurable. The choice is only proof
local; no new flow, residual measure or target realization is defined.

The actual initial chart and strict-domain final-coordinate theorem then
identify this reader with EVERY actual normalized reduction in the fixed
original label fiber, on one ordinary physical-initial conull set. The
final time is the original horizon, and its absolute reader clock is
literally horizon plus the original clock origin. Empty ends remain.

This proves measurability on actual reduction supports. It does not assert
global measurability for an arbitrary trajectory family, existence of a
reduction, or an exceptional-set statement at every fixed root.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private theorem exists_measurable_regular_reader
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M → Configuration d M.lineCount)
    (hreader : Measurable reader) :
    ∃ chosen : Definition73BottomEndPhaseConfiguration d M → Configuration d M.lineCount,
      Measurable chosen ∧ ∀ state,
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        chosen (definition73BottomEndPhaseRestriction state.1) = reader state := by
  let existsState (bottom : Definition73BottomEndPhaseConfiguration d M) :=
    ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  let chosen (bottom : Definition73BottomEndPhaseConfiguration d M) :=
    if h : existsState bottom then reader h.choose else 0
  have reads (state : Definition73AllEdgeRealAssociatedVariables d M)
      (regular : ∀ atom,
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
      chosen (definition73BottomEndPhaseRestriction state.1) = reader state := by
    have existsHere : existsState (definition73BottomEndPhaseRestriction state.1) :=
      ⟨state, rfl, regular⟩
    have unique := schedule.eq_of_regularContact_of_bottomEndPhase_eq
      hpath presentations epsilon existsHere.choose_spec.1 existsHere.choose_spec.2 regular
    simp only [chosen, dite_eq_left existsHere, unique]
  refine ⟨chosen, ?_, reads⟩
  intro states measurableStates
  have preimage : chosen ⁻¹' states =
      definition73RegularExtensionBottomSet presentations epsilon (reader ⁻¹' states) ∪
        ((definition73RegularExtensionBottomSet presentations epsilon
          (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d M)))ᶜ ∩
            (fun _ : Definition73BottomEndPhaseConfiguration d M =>
              (0 : Configuration d M.lineCount)) ⁻¹' states) := by
    ext bottom
    constructor
    · intro member
      by_cases existsHere : existsState bottom
      · exact Or.inl ⟨existsHere.choose, existsHere.choose_spec.1,
          existsHere.choose_spec.2, by
            simpa only [Set.mem_preimage, chosen, dite_eq_left existsHere] using member⟩
      · refine Or.inr ⟨?_, ?_⟩
        · rintro ⟨state, boundary, regular, _⟩
          exact existsHere ⟨state, boundary, regular⟩
        · simpa only [Set.mem_preimage, chosen, dite_eq_right existsHere] using member
    · rintro (⟨state, boundary, regular, member⟩ | ⟨none, member⟩)
      · change chosen bottom ∈ states
        rw [← boundary, reads state regular]
        exact member
      · have absent : ¬ existsState bottom := by
          rintro ⟨state, boundary, regular⟩
          exact none ⟨state, boundary, regular, Set.mem_univ _⟩
        simpa only [Set.mem_preimage, chosen, dite_eq_right absent] using member
  rw [preimage]
  exact (schedule.measurableSet_definition73RegularExtensionBottomSet hpath presentations
    epsilon _ (hreader measurableStates)).union
      ((schedule.measurableSet_definition73RegularExtensionBottomSet hpath presentations
        epsilon _ MeasurableSet.univ).compl.inter (measurable_const measurableStates))

/-- A genuine measurable map reads the actual FINAL configuration of every
normalized reduction with the fixed original labeling, after one ordinary
physical-initial exceptional set. No trajectory choice is assumed measurable. -/
theorem exists_measurable_ae_actualReduction_final_reader
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (labels : NormalizedLineLabeling data.incidence)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∃ finalReader : Configuration d data.incidence.lineCount →
        Configuration d data.incidence.lineCount,
      Measurable finalReader ∧
        ∀ᵐ initial ∂(volume : Measure (Configuration d data.incidence.lineCount)),
          ∀ (gamma : RawTrajectory d data.incidence.lineCount)
            (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
            gamma 0 = initial → r.lineParticleEquiv = labels →
              finalReader initial = gamma (associatedTransportTime data tau.1) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let readingTime : ℝ := (associatedTransportTime data tau.1 : ℝ) + origin
  let topReader : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Configuration d data.incidence.lineCount := fun state particle =>
    Kinetic.freeTransport readingTime
      (state.1 (hpath.lineEnds.topEndOf (labels.symm particle)).1)
  have topMeasurable : Measurable topReader := by
    apply Measurable.of_eval
    intro particle
    exact (Kinetic.measurable_freeTransport readingTime).comp
      ((measurable_pi_apply _).comp measurable_fst)
  obtain ⟨chosen, measurableChosen, reads⟩ :=
    schedule.exists_measurable_regular_reader hpath presentations epsilon topReader topMeasurable
  let toBottom := fun initial : Configuration d data.incidence.lineCount =>
    definition73BottomClockOriginMeasurableEquiv origin
      ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        hpath.lineEnds labels d).symm initial)
  refine ⟨chosen ∘ toBottom, measurableChosen.comp
    (measurePreserving_definition73PhysicalInitialBottom hpath.lineEnds labels origin).measurable, ?_⟩
  filter_upwards
    [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      hpath presentations hd he tau] with initial generic
  intro gamma r initialEq labelEq
  have boundary := r.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
  rw [labelEq] at boundary
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, initialEq] at boundary
  change definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = toBottom initial
    at boundary
  change chosen (toBottom initial) = _
  rw [← boundary, reads _ (generic gamma r initialEq).1]
  funext particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  change Kinetic.freeTransport readingTime
    (r.absoluteClockEdgePhase (hpath.lineEnds.topEndOf (labels.symm (labels line))).1) = _
  rw [Equiv.symm_apply_apply]
  simpa only [labelEq, readingTime, origin, AssociatedTopologicalReduction.realClockOrigin] using
    (r.finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain
      (generic gamma r initialEq).2.1 line).symm

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
