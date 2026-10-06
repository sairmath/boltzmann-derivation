module

public import Boltzmann.Estimates.Section14SubleadingInputGain
public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource

/-!
# The original input gain on the actual regularized Section 14 source

The proved native recovery identity carries the previous solution/remainder
bound to EVERY fixed-root target fiber. The subset V, all four Gaussian
factors and all original bottom/top energy sums remain exactly the original
ones, read by literal recovery; no Gaussian is assigned to extra split ends.
This is the actual input to the subsequent localization and cutting bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration Boltzmann.Estimates
open scoped BigOperators ENNReal
noncomputable section

/-- Point 1's original input bound holds on the actual regularized native
measure from Point 4, for every original root and actual bottom subset V. -/
theorem section14_ae_regularized_subleadingInputQ_gain
    {d L : ℕ} (positiveLayers : 0 < L) (data : MoleculeData) (wellFormed : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (epsilonPositive : 0 < epsilon)
    (betaNonneg : 0 ≤ beta) (nonnegR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (root : FixedTopEdge data.incidence)
    (uniqueFixed : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (fixed : FixedTopPhase d data.incidence)
    (V : Finset data.incidence.Edge) (inputSubset : V ⊆ data.incidence.bottomEndEdges) :
    ∀ᵐ state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
      (Section14RootSegment.incidence_linePathWellFormed root wellFormed.linePathWellFormed
        wellFormed.parentAcyclic) (Section14RootSegment.presentations root presentations)
      epsilon (fun _ => fixed root),
      Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2) *
          |data.section14SubleadingInputQ tau f remainder V (Section14RootSegment.stateRecover root state)| ≤
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ (data.incidence.bottomEndEdges \ V).card) *
          (Real.exp (-(beta / (40 * L)) * ‖(fixed root).2‖ ^ 2) *
            Real.exp (-(beta / (40 * L)) * (∑ edge ∈ V, ‖((Section14RootSegment.stateRecover root state).1 edge).2‖ ^ 2)) *
            Real.exp (-(beta / 2) * (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖((Section14RootSegment.stateRecover root state).1 edge).2‖ ^ 2)) *
            Real.exp (-(section14IntermediateBeta L beta previous) *
              (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖((Section14RootSegment.stateRecover root state).1 edge).2‖ ^ 2))) := by
  have originalGain := section14_ae_retained_subleadingInputQ_gain positiveLayers data wellFormed
    schedule presentations tau epsilonPositive betaNonneg nonnegR previous f remainder
    solutionBound remainderBound root fixed V inputSubset
  have recovered := Section14RootSegment.retainedFixedTopKernel_map_recover root schedule
    wellFormed.linePathWellFormed wellFormed.parentAcyclic uniqueFixed presentations epsilonPositive fixed
  rw [← recovered] at originalGain
  exact ae_of_ae_map (Section14RootSegment.measurable_stateRecover root d).aemeasurable originalGain

end
end Boltzmann.Molecule
