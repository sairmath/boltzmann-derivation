module

public import Boltzmann.Estimates.ActualCappedSectorConsumer

/-!
# Literal source-sector identification for the original clock-volume consumer

The source event is restricted to the SAME original spatial sector through
the original full-real chart and to its original all-edge cap. The resulting
complete compensated graph test is POINTWISE the actual capped C855 test.
This is the matching step needed to apply the produced clock-volume bound
to each actual source sector, without a matching-law premise or a spatial
cover assertion. No sum is moved through an unweighted native word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCappedSourceSectorIdentity

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualBottomSectorTrace ActualCappedSectorConsumer ActualLiteralCapEvent
open scoped ENNReal BigOperators

noncomputable section

/-- The original clock-volume test for the literal capped sector equals
C855's actual test at EVERY observation, not merely almost everywhere on
an ambient measure or after an unproved source-to-fiber restriction. -/
theorem original_capped_source_sector_test_eq {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) (gamma : ℝ)
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks) input)
    let sectorEvent := (event ∩ fullAllEdgeVelocityCap full d L) ∩
      chart ⁻¹' originalBottomCellSector ctx data lowest alpha
    (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      if (parameterProjection selection d theta, obs.2) ∈
          readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
      then ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
          (fun state => sectorEvent.indicator base (chart.symm state) *
            ENNReal.ofReal (Real.exp (2 * gamma *
              ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2))) obs.2
      else 0) =
        cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
          selection choices orientations theta presentations event n L := by
  intro chart base sectorEvent
  funext obs
  dsimp only [cappedSectorLiteralTest]
  by_cases graph : (parameterProjection selection d theta, obs.2) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
  · simp only [ite_eq_left graph]
    by_cases radius : ∀ edge : ↥data.incidence.endEdges,
        ‖(obs.2.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge
    <;> by_cases sector : obs.2 ∈ originalBottomCellSector ctx data lowest alpha
    <;> simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_inter_iff,
      sectorEvent, Set.mem_preimage, chart.apply_symm_apply, radius, sector,
      and_true, and_false, ite_false, zero_mul, ite_self]
    rfl
  · simp only [ite_eq_right graph]

end

end Boltzmann.Estimates.ActualCappedSourceSectorIdentity
