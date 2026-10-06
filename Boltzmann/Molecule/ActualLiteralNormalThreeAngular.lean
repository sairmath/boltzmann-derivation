module

public import Boltzmann.Molecule.ActualNormalThreeAngularSource
public import Boltzmann.Molecule.ActualNormalThreeNormalization
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Original literal normal-O input on the actual complement angular source

The actual original literal Q_M 1_P is evaluated without dropping its event,
original time-domain zero extension, old empty phases or signed clocks.
The source angular identity supplies one surface-radius factor. Actual cut
normalization absorbs it into the genuine free-output prefactor, with no
fixed-top/bottom restriction and no source or unit-mass premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralNormalThreeAngular

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualNormalThreeAngularSource ActualNormalThreeNormalization
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- The original literal input and measurable physical event consume the
actual normal-three angular source. The ORIGINAL epsilon factor becomes
exactly the actual complement-free factor, not an assumed normalization.
Every component of the original Q and its time domain is retained. -/
theorem exists_literal_indicator_eq_complement_angular
    {source target : MoleculeData} {d : ℕ} (hd : 0 < d)
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (he : 0 < epsilon)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      deletion.sourceWellFormed labels epsilon)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let A := (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    let expanded := fun (phase : PhasePoint d)
      (state : Definition73AllEdgeRealAssociatedVariables d A) =>
      zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => phase))
    ∃ old : A.Edge,
      schedule.definition73FullRegularAssociatedLIntegral hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon originalQ =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d A epsilon) *
          ∫⁻ state, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            ∫⁻ velocity : Velocity d,
              ENNReal.ofReal (-min (⟪(state.1 old).2 - velocity,
                (omega : Velocity d)⟫_ℝ) 0) *
                allEdgeQ ((expanded ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                    epsilon • (omega : Velocity d), velocity) state).1,
                  Function.update (expanded
                    ((state.1 old).1 + time • ((state.1 old).2 - velocity) -
                      epsilon • (omega : Velocity d), velocity) state).2
                    deletion.site.atom time)
              ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume
            ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  intro A originalQ allEdgeQ expanded
  let sourceChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (d := d) hfull
  have originalMeasurable : Measurable originalQ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have allEdgeMeasurable : Measurable allEdgeQ :=
    originalMeasurable.comp sourceChart.symm.measurable
  have sourcePairing :
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon) =
      ∫⁻ state, allEdgeQ state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      deletion.sourceWellFormed.linePathWellFormed presentations epsilon,
      lintegral_map allEdgeMeasurable sourceChart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (sourceChart.symm_apply_apply input).symm
  obtain ⟨old, angular⟩ := exists_lintegral_original_eq_angular deletion shape schedule
    targetSchedule scheduleA presentations targetPresentations pA
  refine ⟨old, ?_⟩
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) *
      (∫⁻ input, originalQ input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon) = _
  rw [sourcePairing, angular d hd epsilon he allEdgeQ allEdgeMeasurable,
    ← mul_assoc, ofReal_original_mul_surfaceScalar deletion shape d he]

end

end Boltzmann.Molecule.ActualLiteralNormalThreeAngular
