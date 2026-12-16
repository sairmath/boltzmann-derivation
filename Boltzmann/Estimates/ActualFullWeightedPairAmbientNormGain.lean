module

public import Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm
public import Boltzmann.Estimates.ActualFullWeightedPositionPairLogGain

/-!
# Full original weighted pair-position gain with its own sharp norm


Locked Proposition9.2(2)/(4), (9.17)/(9.20), printed77--78.
The legal distinct original pair and BOTH unordered O serial exclusions
are retained. The continuous compact base test has its literal open-D
restriction bounded EVERYWHERE by its OWN native ambient norm. Applying
the genuine full-source near/far estimate derives weighted source L1
and the normalized scalar bound. No input B, integrability or finite
source mass is assumed. The threshold, real maximum exponent, single
inverse epsilon factor and free real upsilon are unchanged. The weight
uses the closed near event; the complement has weight epsilon^upsilon.
This is not an arbitrary ambient-AE trace or unrestricted Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullWeightedPairAmbientNormGain

open MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The exact legal full-source pair weight gains epsilon^upsilon with
the unweighted sharp input's OWN norm, including its zero-norm case. -/
theorem memLp_integrable_and_abs_associatedIntegral_le
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 2
      (max (ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ))
        (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 3)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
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
      if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
          epsilon ^ (1 - upsilon) then 1 else epsilon ^ upsilon
    MemLp sharpQ ∞ ambient ∧
      Integrable (fun input => W input * sharpQ input)
        (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
        (fun input => W input * sharpQ input)| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * lpNorm sharpQ ∞ ambient) *
          |Real.log epsilon| ^
            (max ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2)
              ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) + 1) := by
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
    ActualFullWeightedPositionPairLogGain.integrable_and_abs_associatedIntegral_le_weighted_position_pair_log
      hd schedule hpath hfull presentations one bottom_shape i j hij hlegal layers tau he hsmall
      upsilon hupsilon Cx Cv centers sharpQ sharpMeasurable
      (lpNorm sharpQ ∞ (definition73RealAssociatedLebesgueVolume d M))
      lpNorm_nonneg normBound.2 sharpSupport⟩

end

end Boltzmann.Molecule.ActualFullWeightedPairAmbientNormGain
