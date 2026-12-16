module

public import Boltzmann.Molecule.Definition73ProductResidualProfile
public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor

/-!
# Constructed local residual profiles and compact ordered cut limits

Locked source: arXiv:2408.07818v3, Definition 7.3, Remarks 7.4--7.7,
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. The product profile is constructed on the ORIGINAL
atom-indexed full residual carrier. Its compactness, unit mass and precise
finite-dimensional scaling are proved from the local profiles.

The actual local-profile/printed-flux product is bridged pointwise to the
existing full-real approximation, with the incoming flux once per atom.
Original source L1 is derived before ordered Fubini. The ordered cut limit
retains the SAME original signed Q and the actual outer-dependent fixed
parameters; no limit is passed through an inner integral.

The limit has the inherited FULL-source, positive-dimension/epsilon,
continuous compact-test scope of the existing regular-measure theorem.
It does not add fullness to a general paper statement or identify a
regular measure with unrestricted Delta. Arbitrary fixed-end singular
composition, general O-segment surgery and discontinuous physical/whole-D
tests remain outside this result. See docs/CUT_COMPACT_LIMIT_C544.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual local finite-dimensional dilations as ordinary nonnegative
profiles. The positive-scale bridge below removes the ofReal truncation. -/
def definition73ScaledLocalResidualProfiles
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ) (scale : ℝ) :
    M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
  fun atom residual => ENNReal.ofReal
    (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
      profiles atom (scale • residual))

/-- Exact real value of the scaled local profile/flux product. The
printed flux remains once per atom, and positivity removes only ofReal's
truncation, not any physical/contact condition. -/
theorem definition73ScaledProfileFluxProduct_toReal
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    {scale : ℝ} (positiveScale : 0 < scale)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale) state).toReal =
      (∏ atom, (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
        profiles atom (scale • definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom))) *
        (definition73AllEdgePrintedFluxProduct presentations epsilon state).toReal := by
  rw [definition73AllEdgeProfileFluxProduct_eq, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro atom _
  exact ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg positiveScale.le _) (nonnegative atom _))

/-- Pointwise bridge from the ACTUAL scaled local factors to the SAME
global approximant used by the existing full-real compact-limit theorem. -/
theorem definition73ScaledProfileFluxProduct_fullReal_eq
    (full : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    {scale : ℝ} (positiveScale : 0 < scale)
    (input : Definition73RealAssociatedVariables d M) :
    (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)).toReal =
      let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)
      (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        definition73ProductResidualProfile profiles
          (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal := by
  dsimp only
  rw [definition73ScaledProfileFluxProduct_toReal presentations epsilon profiles nonnegative positiveScale,
    definition73FixedBottomLiteralPrintedResidual_history_eq,
    definition73FixedBottomPrintedFluxProduct_history_eq,
    definition73ProductResidualProfile_scaled_eq]

/-- The compact signed original test paired with the ACTUAL scaled local
factors converges to the independent full regular measure. The global
product profile,its unit mass and its correct dilation are all proved. -/
theorem tendsto_integral_definition73ScaledProfileFluxProduct_compact
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input, Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)).toReal
        ∂definition73RealAssociatedLebesgueVolume d M)
      atTop (𝓝 (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
        full hpath presentations epsilon)) := by
  have original := tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
    schedule full hpath presentations hd positive Q continuousQ compactQ
    (definition73ProductResidualProfile profiles)
    (definition73ProductResidualProfile_nonneg profiles nonnegative)
    (hasCompactSupport_definition73ProductResidualProfile profiles compactProfiles)
    (integral_definition73ProductResidualProfile_eq_one profiles unitMass)
  apply original.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input => by
    dsimp only
    rw [definition73ScaledProfileFluxProduct_fullReal_eq full hpath presentations epsilon profiles
      nonnegative positiveScale input]
    dsimp only
    ring

end
end Boltzmann.Molecule
