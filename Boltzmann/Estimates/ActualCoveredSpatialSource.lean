module

public import Boltzmann.Estimates.ActualBottomSectorTrace
public import Boltzmann.Estimates.ActualLiteralCapEvent
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Actual covered spatial source and its retained complement

The original capped literal source is partitioned into the UNION of its
original bottom-cell sectors and the complementary uncovered part. Only
the covered source is dominated by the sum of the same sector associated
integrals. This is the direct consumer of a finite original-sector sum;
no all-dimensional lattice-ball cover, disjointness, cap removal or small
uncovered-tail assertion is used. Original clocks and epsilon remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCoveredSpatialSource

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualBottomSectorTrace ActualLiteralCapEvent
open scoped ENNReal BigOperators

noncomputable section

/-- The SAME capped source is covered part plus uncovered tail, and its
covered part is bounded by its countable original spatial-sector sum.
The sectors may overlap and are not asserted to cover the entire carrier. -/
theorem literal_capped_source_covered_partition {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (eventMeasurable : MeasurableSet event) (L : ℝ) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let Q := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks) input)
    let capped := event ∩ fullAllEdgeVelocityCap full d L
    let sectors := fun alpha : data.incidence.BottomEnd → (Fin d → ℤ) =>
      chart ⁻¹' originalBottomCellSector ctx data lowest alpha
    let covered := ⋃ alpha : data.incidence.BottomEnd → (Fin d → ℤ), sectors alpha
    let integral := schedule.definition73FullRegularAssociatedLIntegral
      full hpath presentations ctx.parameters.epsilon
    integral (capped.indicator Q) =
        integral ((capped ∩ covered).indicator Q) +
          integral ((capped \ covered).indicator Q) ∧
      integral ((capped ∩ covered).indicator Q) ≤
        ∑' alpha : data.incidence.BottomEnd → (Fin d → ℤ),
          integral ((capped ∩ sectors alpha).indicator Q) := by
  intro chart Q capped sectors covered integral
  have measurableQ : Measurable Q := ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input full lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks))
  have cappedMeasurable : MeasurableSet capped :=
    eventMeasurable.inter (measurableSet_fullAllEdgeVelocityCap full d L)
  have sectorMeasurable (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) :
      MeasurableSet (sectors alpha) :=
    (measurableSet_originalBottomCellSector ctx data lowest alpha).preimage chart.measurable
  have coveredMeasurable : MeasurableSet covered := MeasurableSet.iUnion sectorMeasurable
  constructor
  · have partition : capped.indicator Q = fun input =>
        (capped ∩ covered).indicator Q input + (capped \ covered).indicator Q input := by
      funext input
      by_cases member : input ∈ capped
      · by_cases inside : input ∈ covered
        · simp [Set.indicator_of_mem, member, inside]
        · simp [Set.indicator_of_mem, member, inside]
      · simp [Set.indicator_of_notMem, member]
    dsimp only [integral]
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [partition, lintegral_add_left
      (measurableQ.indicator (cappedMeasurable.inter coveredMeasurable)), mul_add]
  · dsimp only [integral]
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [ENNReal.tsum_mul_left]
    apply mul_le_mul' le_rfl
    calc
      _ ≤ ∫⁻ input, ∑' alpha : data.incidence.BottomEnd → (Fin d → ℤ),
          (capped ∩ sectors alpha).indicator Q input
            ∂schedule.definition73FullRegularAssociatedMeasure
              full hpath presentations ctx.parameters.epsilon := by
        apply lintegral_mono
        intro input
        by_cases member : input ∈ capped ∩ covered
        · obtain ⟨alpha, inside⟩ := Set.mem_iUnion.mp member.2
          have sectorMember : input ∈ capped ∩ sectors alpha := ⟨member.1, inside⟩
          calc
            _ = (capped ∩ sectors alpha).indicator Q input := by
              rw [Set.indicator_of_mem member, Set.indicator_of_mem sectorMember]
            _ ≤ _ := ENNReal.le_tsum
              (f := fun alpha => (capped ∩ sectors alpha).indicator Q input) alpha
        · rw [Set.indicator_of_notMem member]
          exact bot_le
      _ = _ := lintegral_tsum (fun alpha =>
        (measurableQ.indicator (cappedMeasurable.inter (sectorMeasurable alpha))).aemeasurable)

end

end Boltzmann.Estimates.ActualCoveredSpatialSource
