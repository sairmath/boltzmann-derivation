module

public import Boltzmann.Molecule.Section5ActualAssociatedStateReader
public import Boltzmann.HardSphere.Section5ActualBodyMeasurability
public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility

/-!
# Measurable original edge phases and event times on actual BODY support

Read the complete regular state through the original physical input chart.
Every actual C witness has that same regular state. The original absolute
clock is then undone to recover its genuine local virtual edge phases and
event times. All actual witnesses are read simultaneously; their choice
does not enter the measurable maps.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The full associated state is a measurable function of the original
ambient input on every actual C BODY witness, without an AE restriction. -/
theorem exists_measurable_actualMolecule_stateReader
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (M : Definition53OneLayerCMolecule N ell) :
    ∃ reader : Definition51FullConfiguration d N →
        Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
      Measurable reader ∧ ∀ initial
        (witness : ActualMoleculeWitness hd positive Lambda Gamma tau.1 M initial),
        reader initial = (witness.reduction.absoluteClockEdgePhase, witness.reduction.absoluteClockAtomTimes) := by
  obtain ⟨reader, measurableReader, reads⟩ :=
    M.wellFormed.exists_measurable_actualRegularState_reader Identity.equivFin tau epsilon
  refine ⟨reader ∘ actualMoleculeInitial M,
    measurableReader.comp (actualMoleculeInitial_quasiMeasurePreserving M).measurable, ?_⟩
  intro initial witness
  apply reads (actualMoleculeInitial M initial) _ witness.reduction
  · rw [moleculePartialTrajectory_zero]
    rfl
  · exact witness.lineParticleEquiv_eq
  · exact witness.reduction.absoluteClock_regularContact_of_isCMolecule
      M.wellFormed.definition73AtomBranchPresentationFamily M.isCMolecule

/-- Measurable original local phases and atom times read ALL genuine BODY
witnesses. These are the coordinates needed by the actual O-contact tests. -/
theorem exists_measurable_actualMolecule_edgePhases_and_eventTimes
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (M : Definition53OneLayerCMolecule N ell) :
    ∃ phases : Definition51FullConfiguration d N → (M.data.incidence.Edge → PhasePoint d),
      ∃ times : Definition51FullConfiguration d N → (M.data.incidence.Atom → ℝ≥0),
        Measurable phases ∧ Measurable times ∧ ∀ initial
          (witness : ActualMoleculeWitness hd positive Lambda Gamma tau.1 M initial),
          (∀ edge, phases initial edge = (witness.reduction.segmentPieceEquiv
            (M.data.incidence.maximalOvSegmentOf edge)).1.virtualPhase) ∧
          (∀ atom, times initial atom = witness.reduction.events.eventTime atom) := by
  obtain ⟨reader, measurableReader, reads⟩ :=
    exists_measurable_actualMolecule_stateReader hd positive Lambda Gamma tau M
  let origin : ℝ := ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let phases := fun initial : Definition51FullConfiguration d N => fun edge =>
    Kinetic.freeTransport origin ((reader initial).1 edge)
  let times := fun initial : Definition51FullConfiguration d N => fun atom =>
    Real.toNNReal ((reader initial).2 atom - origin)
  have phasesMeasurable : Measurable phases := by
    apply measurable_pi_lambda
    intro edge
    exact (Kinetic.measurable_freeTransport origin).comp
      ((measurable_pi_apply edge).comp measurableReader.fst)
  have timesMeasurable : Measurable times := by
    apply measurable_pi_lambda
    intro atom
    exact (((measurable_pi_apply atom).comp measurableReader.snd).sub measurable_const).real_toNNReal
  refine ⟨phases, times, phasesMeasurable, timesMeasurable, ?_⟩
  intro initial witness
  constructor
  · intro edge
    change Kinetic.freeTransport origin ((reader initial).1 edge) = _
    rw [reads initial witness]
    simpa only [AssociatedTopologicalReduction.realClockOrigin, zero_add,
      Kinetic.freeTransport_zero, AssociatedTopologicalReduction.localClockEdgePhase] using
      witness.reduction.freeTransport_absoluteClockEdgePhase edge 0
  · intro atom
    change Real.toNNReal ((reader initial).2 atom - origin) = _
    rw [reads initial witness]
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
      AssociatedTopologicalReduction.realClockOrigin, origin, add_sub_cancel_right,
      Real.toNNReal_coe]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
