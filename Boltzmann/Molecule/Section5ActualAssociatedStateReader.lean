module

public import Boltzmann.Molecule.Definition73MeasurableFinalReader
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable complete associated-state readers for Chapter 5

The existing uniqueness of regular extensions makes bottom restriction a
measurable embedding on its Borel regular domain. Its measurable inverse
extension reads the entire original edge/time state. This reuses regular
extension uniqueness; no new dynamics or measurable selection assumption
is introduced. The physical reader retains the original bottom clock.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The existing regular-extension uniqueness gives a measurable reader
of the complete original state, including all edge phases and atom times. -/
theorem RawIncidence.Definition73AtomLinearization.exists_measurable_regularState_reader
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∃ reader : Definition73BottomEndPhaseConfiguration d M →
        Definition73AllEdgeRealAssociatedVariables d M,
      Measurable reader ∧ ∀ state,
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        reader (definition73BottomEndPhaseRestriction state.1) = state := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73AllEdgeRealAssociatedVariables d M) := by
    change StandardBorelSpace ((M.Edge → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
    change StandardBorelSpace (M.BottomEnd → PhasePoint d)
    infer_instance
  let regular : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    ⋂ atom, (presentations atom).definition73RegularContactStateSet epsilon
  have regularMeasurable : MeasurableSet regular :=
    MeasurableSet.iInter (fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon)
  haveI : StandardBorelSpace regular := regularMeasurable.standardBorel
  let bottom : regular → Definition73BottomEndPhaseConfiguration d M :=
    fun state => definition73BottomEndPhaseRestriction state.1.1
  have measurableBottom : Measurable bottom :=
    measurable_definition73BottomEndPhaseRestriction.comp (measurable_fst.comp measurable_subtype_coe)
  have injective : Function.Injective bottom := by
    intro first second equal
    apply Subtype.ext
    exact schedule.eq_of_regularContact_of_bottomEndPhase_eq path presentations epsilon equal
      (Set.mem_iInter.mp first.2) (Set.mem_iInter.mp second.2)
  have embedding := measurableBottom.measurableEmbedding injective
  refine ⟨Function.extend bottom Subtype.val (fun _ => 0),
    embedding.measurable_extend measurable_subtype_coe measurable_const, ?_⟩
  intro state good
  exact embedding.injective.extend_apply _ _ ⟨state, Set.mem_iInter.mpr good⟩

/-- A measurable original physical-input reader agrees with every genuine
named reduction whose own absolute state is regular. -/
theorem MoleculeData.WellFormed.exists_measurable_actualRegularState_reader
    {data : MoleculeData} {d : ℕ} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth) (epsilon : ℝ) :
    ∃ reader : Configuration d data.incidence.lineCount →
        Definition73AllEdgeRealAssociatedVariables d data.incidence,
      Measurable reader ∧ ∀ (initial : Configuration d data.incidence.lineCount)
        (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        (∀ atom, (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
          (wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) →
        reader initial = (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) := by
  obtain ⟨chosen, measurableChosen, reads⟩ :=
    wf.parentAcyclic.definition73AtomLinearization.exists_measurable_regularState_reader
      wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily epsilon
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let toBottom := fun initial : Configuration d data.incidence.lineCount =>
    definition73BottomClockOriginMeasurableEquiv origin
      ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        wf.lineEndWellFormed labels d).symm initial)
  refine ⟨chosen ∘ toBottom, measurableChosen.comp
    (measurePreserving_definition73PhysicalInitialBottom wf.lineEndWellFormed labels origin).measurable, ?_⟩
  intro initial gamma r initialized named regular
  have boundary := r.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
  rw [named] at boundary
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, initialized] at boundary
  change definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = toBottom initial at boundary
  change chosen (toBottom initial) = _
  rw [← boundary]
  exact reads (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) regular

/-- On one original initial conull set, the complete measurable state
reader recovers every named original C/O reduction. -/
theorem MoleculeData.WellFormed.exists_measurable_ae_actualReduction_state_reader
    {data : MoleculeData} {d : ℕ} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∃ reader : Configuration d data.incidence.lineCount →
        Definition73AllEdgeRealAssociatedVariables d data.incidence,
      Measurable reader ∧ ∀ᵐ initial ∂(volume : Measure (Configuration d data.incidence.lineCount)),
        ∀ (gamma : RawTrajectory d data.incidence.lineCount)
          (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
          gamma 0 = initial → r.lineParticleEquiv = labels →
          reader initial = (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) := by
  obtain ⟨reader, measurableReader, reads⟩ := wf.exists_measurable_actualRegularState_reader labels tau epsilon
  refine ⟨reader, measurableReader, ?_⟩
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily dimension positive tau]
    with initial generic
  intro gamma r initialized named
  exact reads initial gamma r initialized named (generic gamma r initialized).1

end
end Boltzmann.Molecule
