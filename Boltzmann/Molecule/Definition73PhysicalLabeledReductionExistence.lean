module

public import Boltzmann.Molecule.Definition73ConstructedReductionInitialCoordinates
public import Boltzmann.Molecule.Definition73AlmostEverywhereReductionBottomEvent
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates

/-!
# Physical initial configurations admitting an actual labeled reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3 and Proposition 7.5, printed pages
27--28, 32--33 and 64--67. The event below asserts existence of an
actual trajectory starting at the supplied physical configuration and
an actual associated reduction inducing the specified original labeling.
Its complete absolute atom-time tuple lies in the unchanged time set.

This event agrees almost everywhere with the EXISTING actual-reduction
bottom event pulled back through the EXISTING inverse normalized chart
and the negative-origin bottom clock map. The forward implication uses
the actual reduction's initial-coordinate identity. In the reverse
direction, a complete regular extension has injective times at almost
every ordinary bottom, so the actual general C/O reduction can be built.
Its proved initial and labeling readers discharge both physical conditions.
No regularity, injectivity, coordinate alignment or measurable choice of a
reduction is supplied as a premise. The ordinary measure is the same
ALL-bottom product volume transported to ordinary physical initial volume.

The first comparison allows arbitrary time sets contained in the WHOLE
original real domain. For measurable time sets the physical existential
event is only asserted NULL measurable, not Borel measurable. The original
normalized particle count, associated horizon, clock origin, all lines and
empty ends are retained. This is actual labeled reduction EXISTENCE, not
the molecule-prescribed trajectory indicator (3.8), a governing-flow law,
the printed-minus input-weight identity, or Proposition 7.5 itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal ENNReal

noncomputable section

/-- Actual normalized trajectories starting at the given configuration
and admitting a reduction with the specified induced labels and times. -/
def definition73PhysicalLabeledReductionTimeSet
    {d : ℕ} (data : MoleculeData) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (labels : NormalizedLineLabeling data.incidence)
    (timeSet : Set (Definition73RealAtomTimes data.incidence)) :
    Set (Configuration d data.incidence.lineCount) :=
  {initial | ∃ (gamma : RawTrajectory d data.incidence.lineCount)
      (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
    gamma 0 = initial ∧ r.lineParticleEquiv = labels ∧
      r.absoluteClockAtomTimes ∈ timeSet}

namespace MoleculeData.WellFormed

variable {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)

include hWF hd hlowest labels presentations hepsilon hsub

/-- Physical labeled actual-existence is AE the literal clocked inverse
normalized-chart pullback of the existing bottom event. No measurability
of the original time set is needed. -/
theorem definition73PhysicalLabeledReductionTimeSet_ae_eq_bottom_preimage
    (schedule : data.incidence.Definition73AtomLinearization) :
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
    definition73PhysicalLabeledReductionTimeSet (d := d) data epsilon tau labels timeSet
      =ᵐ[(volume : Measure (Configuration d data.incidence.lineCount))]
        (fun initial : Configuration d data.incidence.lineCount ↦
          definition73BottomClockOriginMeasurableEquiv origin
            ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
              hWF.lineEndWellFormed labels d).symm initial)) ⁻¹'
          definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let normalized := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    hWF.lineEndWellFormed labels d
  let clock := definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := data.incidence) origin
  let toBottom : Configuration d data.incidence.lineCount →
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    fun initial ↦ clock (normalized.symm initial)
  have preserves : MeasurePreserving toBottom volume volume :=
    measurePreserving_definition73PhysicalInitialBottom
      (d := d) hWF.lineEndWellFormed labels origin
  have positiveDimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  filter_upwards
    [preserves.quasiMeasurePreserving.ae
      (hWF.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
        hd hlowest labels presentations tau hepsilon timeSet hsub schedule),
     preserves.quasiMeasurePreserving.ae
      (schedule.ae_definition73BottomEndPhase_regular_wholeDomain_time_injective
        hWF.linePathWellFormed presentations positiveDimension hepsilon data.layers tau)]
      with initial equal regularInjective
  apply propext
  constructor
  · rintro ⟨gamma, reduction, initialEqual, actualLabels, time⟩
    have boundary := reduction.absoluteBottom_eq_clocked_inverse_normalizedInitial labels
    rw [actualLabels] at boundary
    have relabeled :
        (fun particle ↦ gamma 0 ((labels.symm.trans labels) particle)) = initial := by
      funext particle
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact congrFun initialEqual particle
    rw [relabeled] at boundary
    change definition73BottomEndPhaseRestriction reduction.absoluteClockEdgePhase =
      toBottom initial at boundary
    exact ⟨gamma, reduction, boundary, time⟩
  · intro actual
    have regularWitness : toBottom initial ∈
        definition73RegularTimeExtensionBottomSet presentations epsilon timeSet :=
      Eq.mp equal actual
    obtain ⟨state, boundary, regular, time⟩ := regularWitness
    have injective : Function.Injective state.2 :=
      regularInjective state boundary regular (hsub time)
    let reduction := hWF.definition73AssembledGeneralAssociatedReduction
      hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    have actualLabels : reduction.lineParticleEquiv = labels :=
      hWF.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
        hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    have times : reduction.absoluteClockAtomTimes = state.2 :=
      hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    refine ⟨_, reduction, ?_, actualLabels, ?_⟩
    · have initialReader :=
        hWF.definition73AssembledGeneralAssociatedReduction_initialConfiguration
          hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
      change _ = normalized (clock.symm
        (definition73BottomEndPhaseRestriction state.1)) at initialReader
      change definition73BottomEndPhaseRestriction state.1 =
        clock (normalized.symm initial) at boundary
      rw [boundary, MeasurableEquiv.symm_apply_apply,
        MeasurableEquiv.apply_symm_apply] at initialReader
      exact initialReader
    · rw [times]
      exact time

/-- A measurable original time set gives a NULL measurable physical
labeled-existence event, without asserting a Borel existential projection. -/
theorem nullMeasurableSet_definition73PhysicalLabeledReductionTimeSet
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    NullMeasurableSet
      (definition73PhysicalLabeledReductionTimeSet (d := d) data epsilon tau labels timeSet)
      (volume : Measure (Configuration d data.incidence.lineCount)) := by
  have bottomNullMeasurable :=
    hWF.nullMeasurableSet_definition73AssociatedReductionTimeBottomSet
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas
  have pulled := bottomNullMeasurable.preimage
    (measurePreserving_definition73PhysicalInitialBottom (d := d)
      hWF.lineEndWellFormed labels
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).quasiMeasurePreserving
  exact pulled.congr
    (hWF.definition73PhysicalLabeledReductionTimeSet_ae_eq_bottom_preimage
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule).symm

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
