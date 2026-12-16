module

public import Boltzmann.HardSphere.Section14ActualRootWholeQJointIso
public import Boltzmann.Molecule.ActualContactORegularExtensionMajorant

/-!
# Original qualified-contact mass under the actual representative isomorphism

The leading residual is first read on its actual original representative.
The contact class sum uses the canonical original class representative.
This bridge transports the qualified event itself: both original edges,
their incoming cells and strict upper atom endpoints, the original layer
window, incoming sign and contact radius. It retains the entire original
joint measure, physical unique root and whole input Q with one epsilon
factor. The event is never enlarged to the whole domain during transport.

Schedules and branch presentations may be arbitrary actual choices. Their
transport law is proved for the existing regular joint measure. No event
mass equality, prescribed trajectory matching, target bound or integrability
is assumed; the nonnegative mass may be infinite.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualQualifiedContactJointIso

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal ENNReal

noncomputable section

/-- The same original whole-Q mass restricted to a genuine qualified
contact at the original physical root, including its epsilon factor. -/
def qualifiedContactWholeQJointMass {d : ℕ} (data : MoleculeData)
    (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (edges : Fin 2 → data.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : RootLine data.layers) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
    ∫⁻ state in ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
      data edges wellFormed epsilon tau root test,
      ENNReal.ofReal |data.section14InputQ tau g state|
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon

private theorem edgeTimeCell_map {source target : RawIncidence} {d : ℕ}
    (iso : RawIncidenceIso source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source)
    (edge : source.Edge) (query : ℝ≥0) :
    query ∈ definition73EdgeTimeCell
        (iso.definition73RealStateMeasurableEquiv d state).2 (iso.edgeEquiv edge) ↔
      query ∈ definition73EdgeTimeCell state.2 edge := by
  constructor
  · intro member
    constructor
    · intro atom incident
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.1 (iso.atomEquiv atom) (iso.edgeAtAtomOnSide incident)
    · intro atom incident
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.2 (iso.atomEquiv atom) (iso.edgeAtAtomOnSide incident)
  · intro member
    constructor
    · intro atom incident
      obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.1 original ((iso.edgeAtAtomOnSide_iff original .top edge).mp incident)
    · intro atom incident
      obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.2 original ((iso.edgeAtAtomOnSide_iff original .bottom edge).mp incident)

private theorem qualifiedContactAt_map {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (edges : Fin 2 → source.incidence.Edge)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (query : ℝ≥0) :
    ActualContactORegularExtensionMajorant.qualifiedContactAt target
        (iso.incidenceIso.edgeEquiv ∘ edges) epsilon tau
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d state) query ↔
      ActualContactORegularExtensionMajorant.qualifiedContactAt source edges epsilon tau state query := by
  have upper :
      (∀ i atom, target.incidence.EdgeAtAtomOnSide atom .bottom
          (iso.incidenceIso.edgeEquiv (edges i)) →
        (query : ℝ) < (iso.incidenceIso.definition73RealStateMeasurableEquiv d state).2 atom) ↔
      (∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
        (query : ℝ) < state.2 atom) := by
    constructor
    · intro bounded i atom incident
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        bounded i (iso.incidenceIso.atomEquiv atom) (iso.incidenceIso.edgeAtAtomOnSide incident)
    · intro bounded i atom incident
      obtain ⟨original, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        bounded i original ((iso.incidenceIso.edgeAtAtomOnSide_iff original .bottom (edges i)).mp incident)
  have top : (target.layers.bounds.top).1 = (source.layers.bounds.top).1 := iso.ellHi_eq.symm
  unfold ActualContactORegularExtensionMajorant.qualifiedContactAt
  simp only [Function.comp_apply, iso.incidenceIso.definition73RealStateMeasurableEquiv_phase]
  rw [top]
  exact and_congr Iff.rfl (and_congr
    (forall_congr' (fun i => edgeTimeCell_map iso.incidenceIso state (edges i) query))
    (and_congr upper Iff.rfl))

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

private theorem contactEvent_map {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed) (targetWellFormed : target.WellFormed)
    {d : ℕ} (edges : Fin 2 → source.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (root : RootLine source.layers) (test : Set (PhasePoint d)) :
    ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
        source edges sourceWellFormed epsilon tau root test =
      iso.incidenceIso.definition73RealStateMeasurableEquiv d ⁻¹'
        ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
          target (iso.incidenceIso.edgeEquiv ∘ edges) targetWellFormed epsilon tau
          (iso.rootLineEquiv root) test := by
  ext state
  change (state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      Kinetic.freeTransport ((source.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        (state.1 (sourceWellFormed.lineEndWellFormed.topEndOf root.1).1) ∈ test ∧
      ∃ query, ActualContactORegularExtensionMajorant.qualifiedContactAt
        source edges epsilon tau state query) ↔
    ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).2 ∈
        definition73RealAssociatedTimeDomain target.layers tau ∧
      Kinetic.freeTransport ((target.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
        ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1
          (targetWellFormed.lineEndWellFormed.topEndOf (iso.rootLineEquiv root).1).1) ∈ test ∧
      ∃ query, ActualContactORegularExtensionMajorant.qualifiedContactAt
        target (iso.incidenceIso.edgeEquiv ∘ edges) epsilon tau
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d state) query)
  rw [iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state,
    rootOutput_map iso sourceWellFormed targetWellFormed tau root state]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr (fun query => (qualifiedContactAt_map iso edges epsilon tau state query).symm)))

private theorem contactMass_iso {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed) (targetWellFormed : target.WellFormed)
    {d : ℕ} (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (edges : Fin 2 → source.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (root : RootLine source.layers) (test : Set (PhasePoint d)) :
    qualifiedContactWholeQJointMass source sourceWellFormed sourceSchedule sourcePresentations
        edges epsilon tau g root test =
      qualifiedContactWholeQJointMass target targetWellFormed targetSchedule targetPresentations
        (iso.incidenceIso.edgeEquiv ∘ edges) epsilon tau g (iso.rootLineEquiv root) test := by
  have events := contactEvent_map iso sourceWellFormed targetWellFormed edges epsilon tau root test
  have mapped :
      ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d) sourcePresentations epsilon).restrict
        (ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
          source edges sourceWellFormed epsilon tau root test)).map
            (iso.incidenceIso.definition73RealStateMeasurableEquiv d) =
      (targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        (ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
          target (iso.incidenceIso.edgeEquiv ∘ edges) targetWellFormed epsilon tau
          (iso.rootLineEquiv root) test) := by
    rw [events, ← MeasurableEquiv.restrict_map,
      iso.incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
        sourceWellFormed.linePathWellFormed sourceSchedule targetSchedule
        sourcePresentations targetPresentations epsilon]
  have measurableInput : Measurable
      (fun state => ENNReal.ofReal |target.section14InputQ tau g state|) :=
    (target.section14InputQ_measurable tau g measurableG).abs.ennreal_ofReal
  have transported :
      (∫⁻ state, ENNReal.ofReal |target.section14InputQ tau g state|
        ∂(targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
          (ActualContactORegularExtensionMajorant.qualifiedContactRootEvent target
            (iso.incidenceIso.edgeEquiv ∘ edges) targetWellFormed epsilon tau (iso.rootLineEquiv root) test)) =
      ∫⁻ state, ENNReal.ofReal |source.section14InputQ tau g state|
        ∂(sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon).restrict
          (ActualContactORegularExtensionMajorant.qualifiedContactRootEvent
            source edges sourceWellFormed epsilon tau root test) := by
    rw [← mapped, lintegral_map measurableInput
      (iso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable]
    apply lintegral_congr
    intro state
    rw [iso.section14InputQ_map]
  unfold qualifiedContactWholeQJointMass
  rw [iso.associatedIntegralEpsilonFactor_eq d epsilon, transported]

/-- The actual label-preserving representative change transports the
qualified event and its whole-Q mass at the unique original physical root.
The original clock qualifications and epsilon gain remain inside the event. -/
theorem qualifiedContactWholeQJointMass_uniqueRoot_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    {d : ℕ} (sourceSchedule : source.data.incidence.Definition73AtomLinearization)
    (targetSchedule : target.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.data.incidence.Definition73AtomBranchPresentationFamily)
    (edges : Fin 2 → source.data.incidence.Edge) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) (test : Set (PhasePoint d)) :
    qualifiedContactWholeQJointMass source.data source.wellFormed sourceSchedule sourcePresentations
        edges epsilon tau g
        ⟨source.section14RootLine sourceRoot, source.section14RootLine_isRoot sourceRoot⟩ test =
      qualifiedContactWholeQJointMass target.data target.wellFormed targetSchedule targetPresentations
        (iso.dataIso.incidenceIso.edgeEquiv ∘ edges) epsilon tau g
        ⟨target.section14RootLine targetRoot, target.section14RootLine_isRoot targetRoot⟩ test := by
  have rootRead : iso.dataIso.rootLineEquiv
      ⟨source.section14RootLine sourceRoot, source.section14RootLine_isRoot sourceRoot⟩ =
      ⟨target.section14RootLine targetRoot, target.section14RootLine_isRoot targetRoot⟩ := by
    apply Subtype.ext
    exact iso.section14RootLine_map sourceRoot targetRoot
  have mass := contactMass_iso iso.dataIso source.wellFormed target.wellFormed
    sourceSchedule targetSchedule sourcePresentations targetPresentations edges epsilon tau g measurableG
    ⟨source.section14RootLine sourceRoot, source.section14RootLine_isRoot sourceRoot⟩ test
  rw [rootRead] at mass
  exact mass

end

end Boltzmann.HardSphere.Section14ActualQualifiedContactJointIso
