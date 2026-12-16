module

public import Boltzmann.Molecule.Definition73ScaledProfileFactor
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Nonfull scaled profiles in the existing literal history coordinates

Supporting lemmas for Definition 7.3 and the joint distributional
interpretation of Remark 8.15, locked arXiv:2408.07818v3, printed pages
64--67 and 73. The existing star/fixed chart glues EVERY original fixed
coordinate and retains the complete real atom-time tuple.

The actual scaled local-profile/printed-flux product equals the existing
literal residual-history density, with the exact global dilation power
and one printed incoming flux per atom. An arbitrary real JOINT test is
retained under the two existing inverse charts. No full-root assumption,
atom-kind restriction, positive dimension/epsilon, measurability, L1,
contact or source-law premise is added. Nonnegative local profiles and
positive scale only remove the existing ofReal truncation.

These are pointwise identities, not an independent fixed-parameter
marginal, a native conditional law, a limit interchange, or a cut law.
Empty carriers and arbitrary mixed fixed-end orientations remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullScaledProfileIdentity

open NonfullFixedCoordinateTransfer

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Actual fixed/star gluing has the exact existing scaled history
density at every supplied original fixed tuple, with no fullness premise. -/
theorem scaledProfileFluxProduct_glued_history_eq
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    {scale : ℝ} (positiveScale : 0 < scale)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (definition73GlueFixedPhase d M fixed input.1, input.2)).toReal =
      let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        (definition73GlueFixedPhase d M fixed input.1, input.2)
      (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        definition73ProductResidualProfile profiles
          (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal := by
  dsimp only
  rw [definition73ScaledProfileFluxProduct_toReal presentations epsilon profiles nonnegative
    positiveScale, definition73FixedBottomLiteralPrintedResidual_history_eq,
    definition73FixedBottomPrintedFluxProduct_history_eq,
    definition73ProductResidualProfile_scaled_eq]

/-- The SAME arbitrary joint test of original star/time variables and
all supplied fixed coordinates is transported to the literal history
integrand. This identity requires neither test regularity nor a source
measure, and it does not factor the test or any fixed-parameter law. -/
theorem scaledProfileFluxProduct_nonfull_test_eq
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    {scale : ℝ} (positiveScale : 0 < scale)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (input : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M) :
    let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
      ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)
    Q input * (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)).symm input)).toReal =
      (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        definition73ProductResidualProfile profiles
          (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2)) *
        (definition73FixedBottomPrintedFluxProduct
          hpath presentations epsilon history.1 history.2).toReal *
        Q (nonfullFixedCoordinateMeasurableEquiv
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)) := by
  dsimp only
  simp only [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.apply_symm_apply]
  simp only [nonfullFixedCoordinateMeasurableEquiv_symm_apply]
  rw [scaledProfileFluxProduct_glued_history_eq hpath presentations epsilon profiles
    nonnegative positiveScale input.2 input.1]
  dsimp only
  exact mul_comm _ _

end

end Boltzmann.Molecule.NonfullScaledProfileIdentity
