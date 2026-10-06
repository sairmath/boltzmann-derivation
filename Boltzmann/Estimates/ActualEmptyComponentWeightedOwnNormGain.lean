module

public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Boltzmann.Molecule.Definition91ActualEmptyEndAmbientMeasure
public import Boltzmann.Estimates.ActualEmptyWeightedLogGain
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# An actual empty component: weighted gain with its original own norm


Locked Proposition9.2(3), (9.18)--(9.19), printed77--78, with the actual
empty integral (9.8) on printed76. The canonical complete component of
the original empty edge supplies its literal unique edge, zero atoms,
fullness and genuine presentation family before all analytic parameters.
Its actual associated source is proved equal to its original associated
Lebesgue volume, rather than assumed to have an ambient trace property.

The input Q is merely measurable and in ambient L-infinity. Its original
all-star phase-box support is required only almost everywhere. A good-set
representative has the pointwise bounds needed by the existing weighted
estimate and equals the SAME Q almost everywhere for the actual source.
The weighted integrability and signed integral are then transferred back
to Q. The bound uses Q's OWN unweighted lpNorm, including norm zero.

The literal weight is one on the CLOSED near ball and epsilon^upsilon
outside it. The original inverse natural epsilon power is kept separate
from the real-power gain. Positive dimension, positive epsilon,
0<upsilon<1/2, nonnegative Cx, arbitrary real Cv and the exact threshold
exp(-max(1,2*c_d^2)) are retained. No continuity, compactness, numerical
B, source L1, finite source mass, carrier, fullness or zero-atom premise
is added. No time event is introduced for the zero-atom component.

Only the proved empty-source equality justifies this ambient-AE transfer;
no analogous assertion for singular collision sources is made. Other
source components remain untouched, and no physical Delta identification
or complete Proposition9.2 claim is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyComponentWeightedOwnNormGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual original empty component gains epsilon^upsilon under the
literal near-closed weight, using the SAME measurable Q's unweighted own norm. -/
theorem exists_full_family_weighted_own_norm_gain
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (edge : sourceData.incidence.Edge)
    (empty : sourceData.incidence.edgeForm edge = .emptyEnd)
    (schedule : (componentRestrictionData sourceData wellFormed
      {sourceData.incidence.moleculeComponentOfEdge edge}).incidence.Definition73AtomLinearization) :
    let component := sourceData.incidence.moleculeComponentOfEdge edge
    let target := componentRestrictionData sourceData wellFormed {component}
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    ∃ hfull : target.incidence.IsFull,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ targetEdge : target.incidence.Edge,
          ∃ targetEmpty : target.incidence.edgeForm targetEdge = .emptyEnd,
            (realization.edgeEquiv.symm targetEdge).1 = edge ∧
            (∀ other : target.incidence.Edge, other = targetEdge) ∧
            target.incidence.atomCount = 0 ∧
            (∀ (d : ℕ) (epsilon : ℝ),
              schedule.definition73FullRegularAssociatedMeasure (d := d)
                  hfull hpath presentations epsilon =
                definition73RealAssociatedLebesgueVolume d target.incidence) ∧
            ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
              epsilon ≤ Real.exp
                (-(max 1 (2 * (Estimates.euclideanBallVolumeConstant d).toReal ^ 2))) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (Cx Cv : ℝ), 0 ≤ Cx →
                  ∀ (centers : target.incidence.Edge → Position d)
                    (externalCenter : Position d)
                    (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
                    Measurable Q →
                    MemLp Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) →
                    (∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d target.incidence,
                      Q input ≠ 0 → ∀ star : Definition73StarEdge target.incidence,
                        ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
                        ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) →
                    let star : Definition73StarEdge target.incidence :=
                      ⟨targetEdge, (target.incidence.mem_starEdges targetEdge).mpr
                        (Or.inr (Or.inr targetEmpty))⟩
                    let W : Definition73RealAssociatedVariables d target.incidence → ℝ :=
                      fun input =>
                        if ‖(input.1 star).1 - externalCenter‖ ≤ epsilon ^ (1 - upsilon)
                          then 1 else epsilon ^ upsilon
                    Integrable (fun input => W input * Q input)
                        (schedule.definition73FullRegularAssociatedMeasure
                          hfull hpath presentations epsilon) ∧
                      |schedule.definition73FullRegularAssociatedIntegral
                          hfull hpath presentations epsilon (fun input => W input * Q input)| ≤
                        (epsilon ^ (d - 1))⁻¹ * epsilon ^ upsilon *
                          lpNorm Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) *
                          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := by
  let component := sourceData.incidence.moleculeComponentOfEdge edge
  let target := componentRestrictionData sourceData wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed := targetWellFormed.linePathWellFormed
  obtain ⟨targetEdge, original, only, targetEmpty, zero, hfull⟩ :=
    ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
      sourceData wellFormed edge empty
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      hpath targetWellFormed.atomsHaveTwoBottomPorts atom).some
  have sourceEq (d : ℕ) (epsilon : ℝ) :
      schedule.definition73FullRegularAssociatedMeasure (d := d)
          hfull hpath presentations epsilon =
        definition73RealAssociatedLebesgueVolume d target.incidence :=
    ActualEmptyEndAmbientMeasure.fullRegularAssociatedMeasure_eq_ambient (d := d)
      schedule hpath presentations targetEdge only targetEmpty zero epsilon
  refine ⟨hfull, presentations, targetEdge, targetEmpty, original, only, zero, sourceEq, ?_⟩
  intro d hd epsilon he hsmall upsilon hupsilon Cx Cv hCx centers externalCenter Q hQ hMem support
  let ambient := definition73RealAssociatedLebesgueVolume d target.incidence
  let mu := schedule.definition73FullRegularAssociatedMeasure (d := d)
    hfull hpath presentations epsilon
  let B := lpNorm Q ∞ ambient
  have hB : 0 ≤ B := lpNorm_nonneg
  have bound : ∀ᵐ input ∂ambient, |Q input| ≤ B := by
    simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hMem
  let star : Definition73StarEdge target.incidence :=
    ⟨targetEdge, (target.incidence.mem_starEdges targetEdge).mpr (Or.inr (Or.inr targetEmpty))⟩
  let W : Definition73RealAssociatedVariables d target.incidence → ℝ := fun input =>
    if ‖(input.1 star).1 - externalCenter‖ ≤ epsilon ^ (1 - upsilon)
      then 1 else epsilon ^ upsilon
  let phase : Definition73RealAssociatedVariables d target.incidence → PhasePoint d :=
    fun input => input.1 star
  let box : Set (PhasePoint d) :=
    Metric.closedBall (centers targetEdge) (|Real.log epsilon| ^ Cx) ×ˢ
      Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv)
  let good : Set (Definition73RealAssociatedVariables d target.incidence) :=
    {input | |Q input| ≤ B} ∩ phase ⁻¹' box
  let representative : Definition73RealAssociatedVariables d target.incidence → ℝ :=
    good.indicator Q
  have phaseMeasurable : Measurable phase :=
    (measurable_pi_apply star).comp measurable_fst
  have boxMeasurable : MeasurableSet box :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have goodMeasurable : MeasurableSet good :=
    (measurableSet_le hQ.abs measurable_const).inter (boxMeasurable.preimage phaseMeasurable)
  have representativeMeasurable : Measurable representative := hQ.indicator goodMeasurable
  have representativeBound (input : Definition73RealAssociatedVariables d target.incidence) :
      |representative input| ≤ B := by
    by_cases inside : input ∈ good
    · rw [show representative input = Q input from Set.indicator_of_mem inside Q]
      exact inside.1
    · rw [show representative input = 0 from Set.indicator_of_notMem inside Q, abs_zero]
      exact hB
  have representativeSupport (input : Definition73RealAssociatedVariables d target.incidence)
      (nonzero : representative input ≠ 0) (other : Definition73StarEdge target.incidence) :
      ‖(input.1 other).1 - centers other.1‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 other).2‖ ≤ |Real.log epsilon| ^ Cv := by
    have inside : input ∈ good := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have same : other = star := Subtype.ext (only other.1)
    subst other
    have inBox : (input.1 star).1 ∈
        Metric.closedBall (centers targetEdge) (|Real.log epsilon| ^ Cx) ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv) :=
      inside.2
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using inBox
  have representativeAmbient : representative =ᵐ[ambient] Q := by
    filter_upwards [bound, support] with input bounded supported
    by_cases vanishes : Q input = 0
    · simp only [representative, Set.indicator_apply, vanishes, ite_self]
    · have inBox : phase input ∈ box := by
        simpa only [phase, box, Set.mem_prod, Metric.mem_closedBall, dist_eq_norm, sub_zero] using
          supported vanishes star
      exact Set.indicator_of_mem (show input ∈ good from ⟨bounded, inBox⟩) Q
  have representativeSource : representative =ᵐ[mu] Q := by
    change representative =ᵐ[schedule.definition73FullRegularAssociatedMeasure
      hfull hpath presentations epsilon] Q
    rw [sourceEq d epsilon]
    exact representativeAmbient
  have weightedSource : (fun input => W input * representative input) =ᵐ[mu]
      (fun input => W input * Q input) := by
    filter_upwards [representativeSource] with input equal
    rw [equal]
  have pointwiseResult := ActualEmptyWeightedLogGain.integrable_and_abs_associatedIntegral_le_log_gain
    hd schedule hpath presentations targetEdge only targetEmpty zero he hsmall
    upsilon hupsilon Cx Cv hCx centers externalCenter representative representativeMeasurable
    B hB representativeBound representativeSupport
  refine ⟨(integrable_congr weightedSource).mp pointwiseResult.1, ?_⟩
  have sameIntegral : (∫ input, W input * representative input ∂mu) =
      ∫ input, W input * Q input ∂mu := integral_congr_ae weightedSource
  change |definition73AssociatedEpsilonFactor d target.incidence epsilon *
    (∫ input, W input * Q input ∂mu)| ≤ _
  rw [← sameIntegral]
  exact pointwiseResult.2

end

end Boltzmann.Molecule.ActualEmptyComponentWeightedOwnNormGain
