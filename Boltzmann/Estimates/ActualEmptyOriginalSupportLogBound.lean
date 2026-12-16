module

public import Boltzmann.Molecule.Definition91ActualEmptyEndEssentialBound
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Original empty-end support and the logarithmic estimate

Locked source: arXiv:2408.07818v3,
Proposition9.1(4), (9.8)--(9.9), printed pages75--77, and the
constant convention on page14. The original all-star support is selected
at the literal empty edge. Its genuine ambient-AE bound is valid because
the actual source was proved equal to the original ambient measure.

The exact finite coefficient is the existing Euclidean ball constant
squared. Real position/velocity exponents remain unrounded. A second
consumer absorbs this fixed coefficient by an explicit epsilon threshold
depending only on dimension, before the test, bound and centers. Actual
source integrability is retained. This is the literal empty-end regular
source, not a singular collision AE statement or full chapter closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyOriginalSupportLogBound

open Classical MeasureTheory

noncomputable section

/-- Original all-star logarithmic support gives the explicit phase-volume
constant in the empty-end estimate, and actual-source integrability. -/
theorem integrable_and_abs_associatedIntegral_le_log_factor
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (B Cx Cv : ℝ) (centers : M.Edge → Position d) (hB : 0 ≤ B)
    {Q : Definition73RealAssociatedVariables d M → ℝ} (hQ : Measurable Q)
    (bound : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M, |Q input| ≤ B)
    (support : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M,
      Q input ≠ 0 → ∀ star : Definition73StarEdge M,
        ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) :
    Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * B *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 2 *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv)) := by
  let star : Definition73StarEdge M :=
    ⟨edge, (M.mem_starEdges edge).mpr (Or.inr (Or.inr empty))⟩
  have projected : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M,
      Q input ≠ 0 →
        (input.1 star).1 ∈ Metric.closedBall (centers edge) (|Real.log epsilon| ^ Cx) ∧
        (input.1 star).2 ∈ Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv) := by
    filter_upwards [support] with input supported
    intro nonzero
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using
      supported nonzero star
  have result := ActualEmptyEndEssentialBound.integrable_and_abs_associatedIntegral_le_of_ambient_ae
    schedule hpath presentations edge only empty zero epsilon B (centers edge)
    (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) hB hQ bound projected
  refine ⟨result.1, ?_⟩
  have positive : 0 < (epsilon ^ (d - 1))⁻¹ := inv_pos.mpr (pow_pos he _)
  rw [abs_of_pos positive,
    ActualSupportLogPowers.empty_support_factor_eq_log_power
      hd hlog epsilon B Cx Cv (centers edge)] at result
  exact result.2

/-- The fixed dimension-only volume coefficient is absorbed into one
additional REAL logarithmic power, with the epsilon exponent unchanged. -/
theorem integrable_and_abs_associatedIntegral_le_log_power
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp
      (-(max 1 ((Estimates.euclideanBallVolumeConstant d).toReal ^ 2))))
    (B Cx Cv : ℝ) (centers : M.Edge → Position d) (hB : 0 ≤ B)
    {Q : Definition73RealAssociatedVariables d M → ℝ} (hQ : Measurable Q)
    (bound : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M, |Q input| ≤ B)
    (support : ∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d M,
      Q input ≠ 0 → ∀ star : Definition73StarEdge M,
        ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) :
    Integrable Q (schedule.definition73FullRegularAssociatedMeasure
      (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * B *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := by
  let K := (Estimates.euclideanBallVolumeConstant d).toReal ^ 2
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have lower : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans lower)
  have result := integrable_and_abs_associatedIntegral_le_log_factor hd
    schedule hpath presentations edge only empty zero he hlog B Cx Cv centers hB hQ bound support
  exact ⟨result.1, result.2.trans
    (ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption he hB hsmall)⟩

end

end Boltzmann.Molecule.ActualEmptyOriginalSupportLogBound
