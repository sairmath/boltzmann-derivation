module

public import Boltzmann.HardSphere.Definition317GeometricDynamicsNaturality
public import Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality

/-!
# Raw unsigned operator covariance for the geometric prescription

The operators use their OWN selected geometric flow and original mixed
named support. Actual supported physical-query null images remove the bad
input set from both output fibers; this includes every supported input,
without ignoring exceptional selected inputs. Finite physical predecessors
supply absolute summability. ONE output conull set precedes ALL densities.
No global selected-flow measurability or measure-preservation is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition322GeometricOperatorNaturality
open Classical Boltzmann.Molecule MeasureTheory Set
open Definition317GeometricDynamicsNaturality Definition322323GeometricDynamicsIntegral
open Section5OriginalUnsignedOperatorNaturality
open scoped NNReal ENNReal
noncomputable section

private def reindexedFiberEquiv {X Y : Type*} (chart : Y ≃ X) (flow : X → X) (output : Y) :
    {initial // chart.symm (flow (chart initial)) = output} ≃
      {initial // flow initial = chart output} where
  toFun initial := ⟨chart initial.1, by
    apply chart.symm.injective
    rw [chart.symm_apply_apply]
    exact initial.2⟩
  invFun initial := ⟨chart.symm initial.1, by
    rw [chart.apply_symm_apply, initial.2, chart.symm_apply_apply]⟩
  left_inv initial := Subtype.ext (chart.symm_apply_apply initial.1)
  right_inv initial := Subtype.ext (chart.apply_symm_apply initial.1)

/-- Actual geometric unsigned original mixed operators are covariant under the
true molecule-data map with compatible normalized charts. No flow or
support identity, measurable selected flow, full certified realization or
fiber-summability hypothesis is supplied. ONE output conull set works
before ALL real densities, with the actual original coordinate pullback. -/
theorem ae_geometricUnsignedOperator_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (first : AllODeletedCMolecule source) (second : AllODeletedCMolecule target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d target.incidence.lineCount ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        geometricUnsignedOperator first sourceLabels hd positive tau density (iso.configurationEquiv d output) =
          geometricUnsignedOperator second targetLabels hd positive tau (density ∘ iso.configurationEquiv d) output := by
  let chart := iso.configurationEquiv d
  let sourceReplay := geometricAllOTrajectory first sourceLabels hd positive tau
  let targetReplay := geometricAllOTrajectory second targetLabels hd positive tau
  let sourceEndpoint := fun initial => sourceReplay initial (associatedTransportTime source tau.1)
  let targetEndpoint := fun initial => targetReplay initial (associatedTransportTime target tau.1)
  let movedEndpoint := fun initial => chart.symm (sourceEndpoint (chart initial))
  let sourceSupport := {initial | ∃ actual : AssociatedTopologicalReduction source epsilon (sourceReplay initial) tau.1,
    actual.lineParticleEquiv = sourceLabels}
  let targetSupport := {initial | ∃ actual : AssociatedTopologicalReduction target epsilon (targetReplay initial) tau.1,
    actual.lineParticleEquiv = targetLabels}
  let movedSupport := chart ⁻¹' sourceSupport
  let movedReplay := fun initial time => chart.symm (sourceReplay (chart initial) time)
  have movedConjugate (initial : Configuration d target.incidence.lineCount) :
      TrajectoryConjugate (sourceReplay (chart initial)) (movedReplay initial) iso.lineFinEquiv := by
    intro time particle
    have equal := congrFun (chart.apply_symm_apply (sourceReplay (chart initial) time)) particle
    exact equal.symm
  have movedZero (initial : Configuration d target.incidence.lineCount) : movedReplay initial 0 = initial := by
    change chart.symm (geometricAllOTrajectory first sourceLabels hd positive tau (chart initial) 0) = initial
    rw [geometricAllOTrajectory_zero, chart.symm_apply_apply]
  have movedQuery (initial : Configuration d target.incidence.lineCount) :
      movedReplay initial (associatedTransportTime target tau.1) = movedEndpoint initial := by
    change chart.symm (sourceReplay (chart initial) (associatedTransportTime target tau.1)) = _
    rw [← associatedTransportTime_eq_of_bounds iso.bounds_eq tau.1]
  have targetZero (initial : Configuration d target.incidence.lineCount) : targetReplay initial 0 = initial :=
    geometricAllOTrajectory_zero second targetLabels hd positive tau initial
  have queryIn : associatedTransportTime target tau.1 ∈ associatedReductionTimeWindow target tau.1 :=
    ⟨zero_le, le_rfl⟩
  have compare := ae_raw_fibers_of_supported_null_images targetEndpoint movedEndpoint targetSupport movedSupport
    (by
      filter_upwards [ae_geometricAllOTrajectory_iso iso first second sourceLabels targetLabels compatible hd positive,
        ae_geometricReductionSupport_iso iso first second sourceLabels targetLabels compatible hd positive]
        with initial conjugate supports
      constructor
      · exact (supports tau).symm
      · intro _supported
        apply chart.injective
        rw [chart.apply_symm_apply]
        change chart (targetReplay initial (associatedTransportTime target tau.1)) =
          sourceReplay (chart initial) (associatedTransportTime source tau.1)
        rw [associatedTransportTime_eq_of_bounds iso.bounds_eq tau.1]
        funext particle
        exact (conjugate tau (associatedTransportTime target tau.1) particle).symm)
    (by
      intro bad badNull
      have imageNull := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
        (associatedTransportTime target tau.1) queryIn bad badNull
      apply measure_mono_null _ imageNull
      rintro output ⟨initial, ⟨inBad, actual, _named⟩, rfl⟩
      refine ⟨targetReplay initial, actual, ?_, rfl⟩
      rw [targetZero]
      exact inBad)
    (by
      intro bad badNull
      have imageNull := volume_associatedReduction_physicalQuery_image_eq_zero
        (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
        (associatedTransportTime target tau.1) queryIn bad badNull
      apply measure_mono_null _ imageNull
      rintro output ⟨initial, ⟨inBad, actual, _named⟩, rfl⟩
      refine ⟨movedReplay initial,
        actual.isoTransport iso (movedConjugate initial) second.deletion.source_wellFormed, ?_, ?_⟩
      · rw [movedZero]
        exact inBad
      · exact (movedQuery initial).symm)
    (by
      intro output
      apply (finite_associatedReduction_physicalQuery_predecessors tau.1
        (associatedTransportTime target tau.1) queryIn output).subset
      rintro initial ⟨atOutput, actual, _named⟩
      exact ⟨targetReplay initial, actual, targetZero initial, atOutput⟩)
  filter_upwards [compare] with output comparison
  intro density
  have reindexed := (reindexedFiberEquiv chart sourceEndpoint output).tsum_eq
    (fun initial => sourceSupport.indicator density initial.1)
  have identity : (∑' initial : {initial // movedEndpoint initial = output},
      movedSupport.indicator (density ∘ chart) initial.1) =
      ∑' initial : {initial // movedEndpoint initial = output},
        sourceSupport.indicator density (chart initial.1) := by
    apply tsum_congr
    intro initial
    simp only [movedSupport, indicator_apply, mem_preimage, Function.comp_apply]
  have equality := (comparison.1 (density ∘ chart)).2.2
  exact reindexed.symm.trans (identity.symm.trans equality.symm)

end
end Boltzmann.HardSphere.Definition322GeometricOperatorNaturality
