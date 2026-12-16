module

public import Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm
public import Boltzmann.Estimates.ActualEmptyWeightedLogGain

/-!
# The weighted empty-end source gains with its own sharp ambient norm


Locked Proposition9.2(3), (9.18)--(9.19), printed77--78. The original
single empty edge and zero-atom associated source are unchanged. The
literal open-D restriction of a continuous compact base test has an
EVERY-point bound by its OWN finite native associated ambient norm.
Using that bound in the existing weighted empty-source estimate derives
weighted source L1 and the same signed associated-integral gain.

The norm belongs to the unweighted sharp test, not the weighted input.
The weight is one on the closed near ball and epsilon^upsilon outside;
no equality between the printed overlapping boundary clauses is claimed.
The dimension-only threshold, free real upsilon, nonnegative Cx, arbitrary
real Cv and all original centers/support boxes remain literal. The
natural-power inverse epsilon factor and real-power gain stay separate.
No supplied B, finite source, input L1, ambient-AE trace, arbitrary
measurable extension, physical-fiber or full Proposition9.2 claim is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyWeightedAmbientNormGain

open MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The actual near-closed weighted empty-end integral is controlled by
the SAME sharp test's own ambient norm, with weighted source L1 derived.
The pointwise norm theorem also covers the zero-norm case. -/
theorem memLp_integrable_and_abs_associatedIntegral_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp
      (-(max 1 (2 * (Estimates.euclideanBallVolumeConstant d).toReal ^ 2))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (hCx : 0 ≤ Cx) (centers : M.Edge → Position d)
    (externalCenter : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      ∀ star : Definition73StarEdge M,
        ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let ambient := definition73RealAssociatedLebesgueVolume d M
    let sharpQ := {input : Definition73RealAssociatedVariables d M |
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let star : Definition73StarEdge M :=
      ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
    let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
      if ‖(input.1 star).1 - externalCenter‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    MemLp sharpQ ∞ ambient ∧
      Integrable (fun input => W input * sharpQ input)
        (schedule.definition73FullRegularAssociatedMeasure
          (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon
        (fun input => W input * sharpQ input)| ≤
        (epsilon ^ (d - 1))⁻¹ * epsilon ^ upsilon * lpNorm sharpQ ∞ ambient *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := by
  let domain : Set (Definition73RealAssociatedVariables d M) :=
    {input | input.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := domain.indicator Q
  have normBound := OriginalSharpAssociatedAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have domainMeasurable : MeasurableSet domain :=
    (isOpen_definition73RealAssociatedTimeDomain layers tau).measurableSet.preimage measurable_snd
  have sharpMeasurable : Measurable sharpQ := continuousQ.measurable.indicator domainMeasurable
  have sharpSupport (input : Definition73RealAssociatedVariables d M)
      (nonzero : sharpQ input ≠ 0) :
      ∀ star : Definition73StarEdge M,
        ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv := by
    have inside : input ∈ domain := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have baseNonzero : Q input ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem inside] using nonzero
    exact support input baseNonzero inside
  exact ⟨normBound.1,
    ActualEmptyWeightedLogGain.integrable_and_abs_associatedIntegral_le_log_gain
      hd schedule hpath presentations edge only empty zero he hsmall
      upsilon hupsilon Cx Cv hCx centers externalCenter sharpQ sharpMeasurable
      (lpNorm sharpQ ∞ (definition73RealAssociatedLebesgueVolume d M))
      lpNorm_nonneg normBound.2 sharpSupport⟩

end

end Boltzmann.Molecule.ActualEmptyWeightedAmbientNormGain
