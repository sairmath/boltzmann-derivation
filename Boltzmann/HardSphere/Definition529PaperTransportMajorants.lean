module

public import Boltzmann.HardSphere.Definition529PaperInputMajorants
public import Boltzmann.HardSphere.ExactPenroseEquation517Series

/-!
# Pointwise majorants through the SAME retained raw transport

The boundary's universal raw-fiber summability allows the existing scalar
summable-series comparison theorem to be applied to its actual normalized
fibers. Each summand is evaluated at the literal physical merge with the
output's unchanged complementary coordinates. Thus input absolute bounds
pass through the SAME `transportOnPhase`, without an integral law or an AE
replacement.

Applying the proved PAPER input estimates gives a pointwise bound for the
NEW paper-named operator and tight/coarse bounds for its difference from the
same signed raw transport with the PAPER multiplier alone. The sign, PAPER
multiplier, original AL-prime index carrier and interaction indicators are
not changed. The comparison operator does not insert a separate associated
reduction indicator.

These are boundary-relative operator estimates. No source-selected
prescription compatibility, existence of the supplied transport boundary,
integrability, measurable representative, certified/PAPER identification,
Lemma 5.9 or closure of physical equations (5.12)--(5.13) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- A pointwise input absolute majorant passes through the ACTUAL retained
raw transport and its original frozen-complement physical lift. The two
series are summable by the existing boundary, not by a new analytic premise. -/
theorem transportOnPhase_abs_le_of_pointwise
    (first majorant : realization.Phase → ℝ)
    (dominated : ∀ input, |first input| ≤ majorant input)
    (output : realization.Phase) :
    |realization.transportOnPhase first output| ≤
      realization.transportOnPhase majorant output := by
  let assemble : Boltzmann.Configuration d
      realization.retained.molecule.data.incidence.lineCount → realization.Phase :=
    fun input => definition51MergeConfiguration
      realization.equation510Boundary.ambient.particleSet
      (realization.retainedPhaseEquiv.symm input)
      (definition51RestrictComplementConfiguration
        realization.equation510Boundary.ambient.particleSet output)
  let normalizedOutput := realization.retainedPhaseEquiv
    (definition51RestrictConfiguration
      realization.equation510Boundary.ambient.particleSet output)
  let Fiber := ModifiedFlowPreimage realization.associated.flow.dynamics.realization
    (associatedTransportTime realization.retained.molecule.data tau.1) normalizedOutput
  change |∑' input : Fiber, first (assemble input.1)| ≤
    ∑' input : Fiber, majorant (assemble input.1)
  exact definition16_abs_tsum_le_tsum_of_summable_majorant
    (fun input : Fiber => first (assemble input.1))
    (fun input : Fiber => majorant (assemble input.1))
    (realization.associated.rawSummable (fun input => first (assemble input))
      normalizedOutput)
    (realization.associated.rawSummable (fun input => majorant (assemble input))
      normalizedOutput)
    (fun input => dominated (assemble input.1))

/-- The same physical retained raw transport is positive on every
pointwise nonnegative input, without any integral-preservation hypothesis. -/
theorem transportOnPhase_nonnegative
    (f : realization.Phase → ℝ) (nonnegative : ∀ input, 0 ≤ f input)
    (output : realization.Phase) :
    0 ≤ realization.transportOnPhase f output := by
  have bound := realization.transportOnPhase_abs_le_of_pointwise
    (0 : realization.Phase → ℝ) f
    (fun input => by simpa only [Pi.zero_apply, abs_zero] using nonnegative input) output
  simpa only [map_zero, Pi.zero_apply, abs_zero] using bound

/-- The complete PAPER operator is pointwise dominated by the SAME raw
retained transport of the absolute input. -/
theorem paperArtificialPenroseOperator_abs_le_transport_abs
    (f : realization.Phase → ℝ) (output : realization.Phase) :
    |realization.paperArtificialPenroseOperator f output| ≤
      realization.transportOnPhase (fun input => |f input|) output := by
  have signAbs : |overlapAtomSign realization.retained.molecule.data| = 1 := by
    simp [overlapAtomSign, abs_pow]
  rw [realization.paperArtificialPenroseOperator_apply, abs_mul, signAbs, one_mul]
  exact realization.transportOnPhase_abs_le_of_pointwise
    (fun input => realization.paperTruncatedIndicator input *
      (realization.allowedPrimeNoninteractionMultiplier input * f input))
    (fun input => |f input|)
    (realization.paperTruncatedTimesAllowedPrimeInput_abs_le f) output

/-- Removing the ORIGINAL AL-prime multiplication changes the PAPER
operator by at most transport of the support-aware original interaction
sum. The comparison retains the SAME sign and raw transport with PAPER alone. -/
theorem paperArtificialPenroseOperator_sub_signedPaperTransport_abs_le
    (f : realization.Phase → ℝ) (output : realization.Phase) :
    |realization.paperArtificialPenroseOperator f output -
        overlapAtomSign realization.retained.molecule.data *
          realization.transportOnPhase
            (fun input => realization.paperTruncatedIndicator input * f input) output| ≤
      realization.transportOnPhase
        (fun input => realization.paperTruncatedIndicator input * |f input| *
          ∑ index : Definition510AllowedPrimeIndex
            base s_le_N Lambda two_le_Lambda F,
            realization.allowedPrimeInteractionIndicator index input) output := by
  have signAbs : |overlapAtomSign realization.retained.molecule.data| = 1 := by
    simp [overlapAtomSign, abs_pow]
  have subtraction :
      realization.transportOnPhase
          (fun input => realization.paperTruncatedIndicator input *
              (realization.allowedPrimeNoninteractionMultiplier input * f input) -
            realization.paperTruncatedIndicator input * f input) output =
        realization.transportOnPhase
            (fun input => realization.paperTruncatedIndicator input *
              (realization.allowedPrimeNoninteractionMultiplier input * f input)) output -
          realization.transportOnPhase
            (fun input => realization.paperTruncatedIndicator input * f input) output :=
    congrFun (map_sub realization.transportOnPhase
      (fun input => realization.paperTruncatedIndicator input *
        (realization.allowedPrimeNoninteractionMultiplier input * f input))
      (fun input => realization.paperTruncatedIndicator input * f input)) output
  rw [realization.paperArtificialPenroseOperator_apply, ← mul_sub,
    abs_mul, signAbs, one_mul, ← subtraction]
  exact realization.transportOnPhase_abs_le_of_pointwise
    (fun input => realization.paperTruncatedIndicator input *
        (realization.allowedPrimeNoninteractionMultiplier input * f input) -
      realization.paperTruncatedIndicator input * f input)
    (fun input => realization.paperTruncatedIndicator input * |f input| *
      ∑ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
        realization.allowedPrimeInteractionIndicator index input)
    (realization.paperTruncatedTimesAllowedPrimeInput_sub_paperInput_le f) output

/-- The coarse version drops only the unit-bounded PAPER factor in the
majorant; the comparison operator and ORIGINAL AL-prime sum are unchanged. -/
theorem paperArtificialPenroseOperator_sub_signedPaperTransport_abs_le_sum
    (f : realization.Phase → ℝ) (output : realization.Phase) :
    |realization.paperArtificialPenroseOperator f output -
        overlapAtomSign realization.retained.molecule.data *
          realization.transportOnPhase
            (fun input => realization.paperTruncatedIndicator input * f input) output| ≤
      realization.transportOnPhase
        (fun input => |f input| *
          ∑ index : Definition510AllowedPrimeIndex
            base s_le_N Lambda two_le_Lambda F,
            realization.allowedPrimeInteractionIndicator index input) output := by
  have signAbs : |overlapAtomSign realization.retained.molecule.data| = 1 := by
    simp [overlapAtomSign, abs_pow]
  have subtraction :
      realization.transportOnPhase
          (fun input => realization.paperTruncatedIndicator input *
              (realization.allowedPrimeNoninteractionMultiplier input * f input) -
            realization.paperTruncatedIndicator input * f input) output =
        realization.transportOnPhase
            (fun input => realization.paperTruncatedIndicator input *
              (realization.allowedPrimeNoninteractionMultiplier input * f input)) output -
          realization.transportOnPhase
            (fun input => realization.paperTruncatedIndicator input * f input) output :=
    congrFun (map_sub realization.transportOnPhase
      (fun input => realization.paperTruncatedIndicator input *
        (realization.allowedPrimeNoninteractionMultiplier input * f input))
      (fun input => realization.paperTruncatedIndicator input * f input)) output
  rw [realization.paperArtificialPenroseOperator_apply, ← mul_sub,
    abs_mul, signAbs, one_mul, ← subtraction]
  exact realization.transportOnPhase_abs_le_of_pointwise
    (fun input => realization.paperTruncatedIndicator input *
        (realization.allowedPrimeNoninteractionMultiplier input * f input) -
      realization.paperTruncatedIndicator input * f input)
    (fun input => |f input| *
      ∑ index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F,
        realization.allowedPrimeInteractionIndicator index input)
    (realization.paperTruncatedTimesAllowedPrimeInput_sub_paperInput_le_sum f) output

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
