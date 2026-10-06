module

public import Boltzmann.Molecule.Definition73FullRealCompactResidualApproximation
public import Mathlib.MeasureTheory.Integral.Pi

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
open scoped Topology
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A genuinely constructed GLOBAL residual profile, the product of one
specified local profile on every original atom's full residual tuple. -/
def definition73ProductResidualProfile
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) : ℝ :=
  ∏ atom, profiles atom (residual atom)

/-- Nonnegativity follows from the actual local profile factors. -/
theorem definition73ProductResidualProfile_nonneg
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    0 ≤ definition73ProductResidualProfile profiles residual :=
  Finset.prod_nonneg (fun atom _ => nonnegative atom (residual atom))

/-- Compact local supports give compact GLOBAL support, including the
empty atom carrier. No compactness assumption on the product is supplied. -/
theorem hasCompactSupport_definition73ProductResidualProfile
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (compact : ∀ atom, HasCompactSupport (profiles atom)) :
    HasCompactSupport (definition73ProductResidualProfile profiles) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi compact)
  intro residual member atom _
  apply subset_tsupport
  change profiles atom (residual atom) ≠ 0
  intro zero
  have productZero : definition73ProductResidualProfile profiles residual = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ atom) zero
  exact member productZero

/-- Unit mass is proved in the ORIGINAL atom-indexed product Lebesgue
volume from each local unit mass; there is no normalization by fiat. -/
theorem integral_definition73ProductResidualProfile_eq_one
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    (∫ residual, definition73ProductResidualProfile profiles residual
      ∂Measure.pi (fun _ : M.Atom => (volume : Measure (Definition73LocalPhaseTimeOutput d)))) = 1 := by
  unfold definition73ProductResidualProfile
  rw [integral_fintype_prod_eq_prod]
  simp only [unitMass, Finset.prod_const_one]

/-- The exact GLOBAL finite-dimensional dilation is the product of the
LOCAL dilations, with the original full residual dimension at each atom.
This algebraic identity retains every real scale and empty carrier. -/
theorem definition73ProductResidualProfile_scaled_eq
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ) (scale : ℝ)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
        definition73ProductResidualProfile profiles (scale • residual) =
      ∏ atom, (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
        profiles atom (scale • residual atom)) := by
  unfold definition73ProductResidualProfile
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Module.finrank_pi_fintype]
  rfl

/-- The existing independently defined full regular measure is the
compact-test limit for the CONSTRUCTED product profile. Global compactness,
unit mass and the precise full residual dimension are derived above. -/
theorem tendsto_integral_definition73FullRealProductResidual_compact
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
      ∫ input : Definition73RealAssociatedVariables d M,
        let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)
        (∏ atom, (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
          profiles atom (scale • definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon history.1 history.2 atom))) *
          (definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon history.1 history.2).toReal * Q input
        ∂definition73RealAssociatedLebesgueVolume d M)
      atTop (𝓝 (∫ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure
        full hpath presentations epsilon)) := by
  have original := tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
    schedule full hpath presentations hd positive Q continuousQ compactQ
    (definition73ProductResidualProfile profiles)
    (definition73ProductResidualProfile_nonneg profiles nonnegative)
    (hasCompactSupport_definition73ProductResidualProfile profiles compactProfiles)
    (integral_definition73ProductResidualProfile_eq_one profiles unitMass)
  simpa only [definition73ProductResidualProfile_scaled_eq] using original

end
end Boltzmann.Molecule
