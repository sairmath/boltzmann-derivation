module

public import Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm
public import Boltzmann.Estimates.ActualFullWeightedExternalPositionLogGain

/-!
# Full original weighted external-position gain with its own sharp norm


Locked Proposition9.2(2)/(4), (9.17)/(9.20), printed77--78.
The original full-associated test keeps its actual star-edge coordinates,
the literal strict time domain and all original support boxes. The native
ambient norm of sharpQ=D.indicator Q supplies EVERY-point control for a
continuous compact base Q. It is the unweighted sharp norm, not a norm
of a surrogate or weighted input. The existing near/far source estimate
then derives genuine weighted source L1 and the original normalized
scalar bound. The single inverse epsilon factor, free real upsilon,
complete real exponent maximum and dimension/tau threshold remain exact.
The weight is one on the closed near event and epsilon^upsilon outside;
no equality of the printed overlapping boundary values is asserted.
This does not extend arbitrary ambient-AE classes to singular sources.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullWeightedExternalAmbientNormGain

open MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The actual full-source weighted integral is controlled by the SAME
sharp test's own norm, deriving L1 rather than assuming it. -/
theorem memLp_integrable_and_abs_associatedIntegral_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (i : Fin 4) (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 2
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      ∀ original : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
          centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
          |Real.log epsilon| ^ Cv) :
    let ambient := definition73RealAssociatedLebesgueVolume d M
    let sharpQ := {input : Definition73RealAssociatedVariables d M |
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let edge : Fin 4 → M.Edge :=
      Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
    let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
      if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
          epsilon ^ (1 - upsilon) then 1 else epsilon ^ upsilon
    MemLp sharpQ ∞ ambient ∧
      Integrable (fun input => W input * sharpQ input)
        (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
        (fun input => W input * sharpQ input)| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * lpNorm sharpQ ∞ ambient) *
          |Real.log epsilon| ^
            (max ((2 * (d : ℝ) + 1) * Cv)
              ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv) + 2) := by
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
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ original : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
          centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
          |Real.log epsilon| ^ Cv := by
    have inside : input ∈ domain := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have baseNonzero : Q input ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem inside] using nonzero
    exact ⟨inside, support input baseNonzero inside⟩
  exact ⟨normBound.1,
    ActualFullWeightedExternalPositionLogGain.integrable_and_abs_associatedIntegral_le_weighted_external_position_log
      hd schedule hpath hfull presentations one bottom_shape i layers tau he hsmall
      upsilon hupsilon Cx Cv centers xStar sharpQ sharpMeasurable
      (lpNorm sharpQ ∞ (definition73RealAssociatedLebesgueVolume d M))
      lpNorm_nonneg normBound.2 sharpSupport⟩

end

end Boltzmann.Molecule.ActualFullWeightedExternalAmbientNormGain
