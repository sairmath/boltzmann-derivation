module

public import Boltzmann.Molecule.Section14CanonicalInputTransport
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Section14RootAtom

/-!
# The same original root-tested whole-Q joint mass under isomorphism

The mass uses the actual scheduled regular joint measure restricted to the
complete strict time domain and the original physical root top-end test at
ellHi times tau. Its observable is the absolute value of the literal
Section 14 input, including every original bottom factor and the printed
plus shift, with one associated-integral epsilon prefactor.

An actual molecule-data isomorphism transports the whole joint law, the
root line, its original top end, the terminal physical clock and the full
input. Source and target schedules and presentations may be chosen
independently. The root-label corollary compares the existing unique-root
representatives used by the actual error-class preimage count. Values may
be infinite; no L1, fixed-fiber AE or supplied integral equality is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualRootWholeQJointIso

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal ENNReal

noncomputable section

private def rootDomain {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (tau : PositiveLayerWidth) (root : RootLine data.layers) (test : Set (PhasePoint d)) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
    Kinetic.freeTransport ((data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
      (state.1 (wellFormed.lineEndWellFormed.topEndOf root.1).1) ∈ test}

/-- The original whole-D, physical-root-tested absolute input mass with
its associated-integral epsilon factor, allowing an infinite value. -/
def rootWholeQJointMass {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (root : RootLine data.layers) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
    ∫⁻ state, ENNReal.ofReal |data.section14InputQ tau g state|
      ∂(schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        (rootDomain data wellFormed tau root test)

private theorem measurableSet_rootDomain {d : ℕ}
    (data : MoleculeData) (wellFormed : data.WellFormed) (tau : PositiveLayerWidth)
    (root : RootLine data.layers) (test : Set (PhasePoint d))
    (measurableTest : MeasurableSet test) :
    MeasurableSet (rootDomain data wellFormed tau root test) :=
  ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd).inter
    (measurableTest.preimage ((Kinetic.measurable_freeTransport _).comp
      ((measurable_pi_apply (wellFormed.lineEndWellFormed.topEndOf root.1).1).comp measurable_fst)))

private theorem rootOutput_map {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed) (targetWellFormed : target.WellFormed)
    {d : ℕ} (tau : PositiveLayerWidth) (root : RootLine source.layers)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    Kinetic.freeTransport ((target.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
      ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1
        (targetWellFormed.lineEndWellFormed.topEndOf (iso.rootLineEquiv root).1).1) =
      Kinetic.freeTransport ((source.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        (state.1 (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1) := by
  have topMap := congrArg Subtype.val (FixedTopIsoVolume.topEnd_map iso.incidenceIso
    sourceWellFormed.linePathWellFormed targetWellFormed.linePathWellFormed root.1)
  change (targetWellFormed.lineEndWellFormed.topEndOf (iso.incidenceIso.lineEquiv root.1)).1 =
    iso.incidenceIso.edgeEquiv (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1 at topMap
  change Kinetic.freeTransport ((target.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
      ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1
        (targetWellFormed.lineEndWellFormed.topEndOf (iso.incidenceIso.lineEquiv root.1)).1) = _
  rw [topMap, iso.incidenceIso.definition73RealStateMeasurableEquiv_phase, ← iso.ellHi_eq]

private theorem rootDomain_map {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed) (targetWellFormed : target.WellFormed)
    {d : ℕ} (tau : PositiveLayerWidth) (root : RootLine source.layers)
    (test : Set (PhasePoint d)) :
    rootDomain source sourceWellFormed tau root test =
      iso.incidenceIso.definition73RealStateMeasurableEquiv d ⁻¹'
        rootDomain target targetWellFormed tau (iso.rootLineEquiv root) test := by
  ext state
  change (state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      Kinetic.freeTransport ((source.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        (state.1 (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1) ∈ test) ↔
    ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).2 ∈
        definition73RealAssociatedTimeDomain target.layers tau ∧
      Kinetic.freeTransport ((target.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1
          (targetWellFormed.lineEndWellFormed.topEndOf (iso.rootLineEquiv root).1).1) ∈ test)
  rw [iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state,
    rootOutput_map iso sourceWellFormed targetWellFormed tau root state]

/-- Every original root-tested whole-Q joint mass is unchanged under the
actual molecule-data chart. Both actual schedules and presentation families
are arbitrary; their equality or transport is not a premise. -/
theorem rootWholeQJointMass_iso {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed) (targetWellFormed : target.WellFormed)
    {d : ℕ} (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (root : RootLine source.layers) (test : Set (PhasePoint d)) (measurableTest : MeasurableSet test) :
    rootWholeQJointMass source sourceWellFormed sourceSchedule sourcePresentations epsilon tau g root test =
      rootWholeQJointMass target targetWellFormed targetSchedule targetPresentations epsilon tau g
        (iso.rootLineEquiv root) test := by
  have domains := rootDomain_map iso sourceWellFormed targetWellFormed tau root test
  have targetDomainMeasurable := measurableSet_rootDomain target targetWellFormed tau
    (iso.rootLineEquiv root) test measurableTest
  have mapped :
      ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d) sourcePresentations epsilon).restrict
        (rootDomain source sourceWellFormed tau root test)).map
          (iso.incidenceIso.definition73RealStateMeasurableEquiv d) =
      (targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        (rootDomain target targetWellFormed tau (iso.rootLineEquiv root) test) := by
    rw [domains, ← Measure.restrict_map
      (iso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable targetDomainMeasurable,
      iso.incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
        sourceWellFormed.linePathWellFormed sourceSchedule targetSchedule
        sourcePresentations targetPresentations epsilon]
  have measurableInput : Measurable
      (fun state => ENNReal.ofReal |target.section14InputQ tau g state|) :=
    (target.section14InputQ_measurable tau g measurableG).abs.ennreal_ofReal
  have transported :
      (∫⁻ state, ENNReal.ofReal |target.section14InputQ tau g state|
        ∂(targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
          (rootDomain target targetWellFormed tau (iso.rootLineEquiv root) test)) =
      ∫⁻ state, ENNReal.ofReal |source.section14InputQ tau g state|
        ∂(sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon).restrict
          (rootDomain source sourceWellFormed tau root test) := by
    rw [← mapped, lintegral_map measurableInput
      (iso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable]
    apply lintegral_congr
    intro state
    rw [iso.section14InputQ_map]
  unfold rootWholeQJointMass
  rw [iso.associatedIntegralEpsilonFactor_eq d epsilon, transported]

/-- The actual root-label representative change identifies the existing
unique physical roots, hence the same error-class root-tested mass, without
introducing a new representative relation or root pointing. -/
theorem rootWholeQJointMass_uniqueRoot_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    {d : ℕ} (sourceSchedule : source.data.incidence.Definition73AtomLinearization)
    (targetSchedule : target.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (test : Set (PhasePoint d)) (measurableTest : MeasurableSet test) :
    rootWholeQJointMass source.data source.wellFormed sourceSchedule sourcePresentations epsilon tau g
        ⟨source.section14RootLine sourceRoot, source.section14RootLine_isRoot sourceRoot⟩ test =
      rootWholeQJointMass target.data target.wellFormed targetSchedule targetPresentations epsilon tau g
        ⟨target.section14RootLine targetRoot, target.section14RootLine_isRoot targetRoot⟩ test := by
  have rootRead : iso.dataIso.rootLineEquiv
      ⟨source.section14RootLine sourceRoot, source.section14RootLine_isRoot sourceRoot⟩ =
      ⟨target.section14RootLine targetRoot, target.section14RootLine_isRoot targetRoot⟩ := by
    apply Subtype.ext
    exact iso.section14RootLine_map sourceRoot targetRoot
  have mass := rootWholeQJointMass_iso iso.dataIso source.wellFormed target.wellFormed
    sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon tau g measurableG
    ⟨source.section14RootLine sourceRoot, source.section14RootLine_isRoot sourceRoot⟩ test measurableTest
  rw [rootRead] at mass
  exact mass

end

end Boltzmann.HardSphere.Section14ActualRootWholeQJointIso
