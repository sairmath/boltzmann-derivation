module

public import Boltzmann.Molecule.Definition91ActualEmptyEndAmbientMeasure
public import Boltzmann.Molecule.Definition91ActualEmptyEndBound

/-!
# Ambient almost-everywhere bounds for the actual single-empty-end source

Locked source: arXiv:2408.07818v3,
Proposition 9.1(4), equations (9.8)--(9.9), printed pages 75--77.

For the literal unique empty edge and zero atoms, the actual regular
source has already been proved equal to its ORIGINAL star/time Lebesgue
volume. This exact equality, and only this equality, transports ambient
almost-everywhere bounds and literal-coordinate support to the source.

A measurable bounded supported representative is explicitly constructed
and proved equal to the SAME original real Q almost everywhere. The
pointwise single-empty-end estimate then supplies genuine source L1 and
the existing signed associated functional bound. No L1/source-law premise,
positive epsilon, positive dimension, positive radii, ambient-to-collision
AE transfer, or logarithmic coefficient-one simplification is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyEndEssentialBound

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original ambient AE bound and AE literal empty-star support imply
actual-source integrability and the same exact signed phase-box estimate.
This uses the proved empty-source/ambient equality, not a premise asserting
absolute continuity for a singular collision source. -/
theorem integrable_and_abs_associatedIntegral_le_of_ambient_ae
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon B : ℝ) (center : Position d) (positionRadius velocityRadius : ℝ)
    (hB : 0 ≤ B)
    {Q : Definition73RealAssociatedVariables d M → ℝ} (hQ : Measurable Q)
    (bound : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M, |Q input| ≤ B)
    (support : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M,
      Q input ≠ 0 →
        (input.1 (⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩ :
          Definition73StarEdge M)).1 ∈ Metric.closedBall center positionRadius ∧
        (input.1 (⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩ :
          Definition73StarEdge M)).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius) :
    Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon Q| ≤
        |(epsilon ^ (d - 1))⁻¹| *
          (B * ((volume : Measure (Position d))
              (Metric.closedBall center positionRadius)).toReal *
            ((volume : Measure (Velocity d))
              (Metric.closedBall (0 : Velocity d) velocityRadius)).toReal) := by
  let full := ActualEmptyEndSource.isFull edge only empty
  let mu := schedule.definition73FullRegularAssociatedMeasure
    (d := d) full hpath presentations epsilon
  let star : Definition73StarEdge M :=
    ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let phase : Definition73RealAssociatedVariables d M → PhasePoint d :=
    fun input => input.1 star
  let box : Set (PhasePoint d) :=
    Metric.closedBall center positionRadius ×ˢ
      Metric.closedBall (0 : Velocity d) velocityRadius
  let good : Set (Definition73RealAssociatedVariables d M) :=
    {input | |Q input| ≤ B} ∩ phase ⁻¹' box
  let representative : Definition73RealAssociatedVariables d M → ℝ := good.indicator Q
  have phaseMeasurable : Measurable phase :=
    (measurable_pi_apply star).comp measurable_fst
  have boxMeasurable : MeasurableSet box :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have goodMeasurable : MeasurableSet good :=
    (measurableSet_le hQ.abs measurable_const).inter (boxMeasurable.preimage phaseMeasurable)
  have representativeMeasurable : Measurable representative := hQ.indicator goodMeasurable
  have representativeBound (input : Definition73RealAssociatedVariables d M) :
      |representative input| ≤ B := by
    by_cases inside : input ∈ good
    · rw [show representative input = Q input from Set.indicator_of_mem inside Q]
      exact inside.1
    · rw [show representative input = 0 from Set.indicator_of_notMem inside Q, abs_zero]
      exact hB
  have representativeSupport (input : Definition73RealAssociatedVariables d M)
      (nonzero : representative input ≠ 0) :
      (input.1 star).1 ∈ Metric.closedBall center positionRadius ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) velocityRadius := by
    have inside : input ∈ good := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact inside.2
  have representativeAmbient : representative =ᵐ[definition73RealAssociatedLebesgueVolume d M] Q := by
    filter_upwards [bound, support] with input bounded supported
    by_cases nonzero : Q input = 0
    · simp only [representative, Set.indicator_apply, nonzero, ite_self]
    · have inside : input ∈ good := ⟨bounded, supported nonzero⟩
      exact Set.indicator_of_mem inside Q
  have source_eq : mu = definition73RealAssociatedLebesgueVolume d M :=
    ActualEmptyEndAmbientMeasure.fullRegularAssociatedMeasure_eq_ambient
      schedule hpath presentations edge only empty zero epsilon
  have representativeSource : representative =ᵐ[mu] Q := by
    rw [source_eq]
    exact representativeAmbient
  have pointwiseResult := ActualEmptyEndBound.integrable_and_abs_associatedIntegral_le
    schedule hpath presentations edge only empty zero epsilon B center positionRadius velocityRadius
    hB representativeMeasurable representativeBound representativeSupport
  refine ⟨(integrable_congr representativeSource).mp pointwiseResult.1, ?_⟩
  have sameIntegral : (∫ input, representative input ∂mu) = ∫ input, Q input ∂mu :=
    integral_congr_ae representativeSource
  change |definition73AssociatedEpsilonFactor d M epsilon * (∫ input, Q input ∂mu)| ≤ _
  rw [← sameIntegral]
  exact pointwiseResult.2

end

end Boltzmann.Molecule.ActualEmptyEndEssentialBound
