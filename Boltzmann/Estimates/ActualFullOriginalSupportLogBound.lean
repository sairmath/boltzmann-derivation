module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomBound
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Original full one-atom support implies the logarithmic source bound

Locked source: arXiv:2408.07818v3,
Proposition 9.1(3), equations (9.6)--(9.7), printed pages 75--77,
with the constant convention of printed page 14.

The input support is on EVERY original edge, with its own original
position center, and on the original strict real time domain D of (7.5).
Only the two original incoming slots are used in the numeric upper bound.
The actual atom's strict D window implies its closed layer interval;
the interval width is proved to be the SAME real tau. No layer-window
premise, equivalence of D with that interval, or time rounding is assumed.

The actual singular-source bound proves L1; it is not an L1 premise.
The original measurable real Q has a pointwise bound and support, not an
ambient-AE bound transferred to a collision source. All C/O kinds remain.
The first result retains 2*tau*sphereMass*c^3. The second enlarges only the
real logarithmic exponent by one at a threshold fixed by d and tau before
the input Q, its bound B or its position centers vary. The epsilon inverse
power is unchanged. No physical-indicator, unrestricted Delta, P9.7, or
Section 6 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOriginalSupportLogBound

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The complete original all-edge support and real D imply genuine
actual-source integrability and the explicit logarithmic majorant. The
support exponents Cx and Cv remain real, and the coefficient is explicit. -/
theorem integrable_and_abs_associatedIntegral_le_log_coefficient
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ edge : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * B *
          (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
          |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (input : Definition73RealAssociatedVariables d M)
      (nonzero : Q input ≠ 0) :
      input.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).1 ∈
        Metric.closedBall (centers first) (|Real.log epsilon| ^ Cx) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm second)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) := by
    obtain ⟨times, edges⟩ := support input nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using (edges first).1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualFullOneAtomBound.fullRegularAssociated_bound_of_original_support
    hd schedule hpath hfull presentations one bottom_shape he Q hQ B timeLower timeUpper
    (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (|Real.log epsilon| ^ Cv)
    (centers first) hB (Real.rpow_nonneg (abs_nonneg _) Cv)
    (Real.rpow_nonneg (abs_nonneg _) Cv) bound projected
  have interval_width : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [interval_width] at signed
  exact signed.trans_eq
    (ActualSupportLogPowers.full_support_factor_eq_log_power hd hlog epsilon B
      (tau.1 : ℝ) Cx Cv (centers first))

/-- Choose the explicit small-epsilon threshold after d and tau. The
original full-source bound then has coefficient one with one additional
REAL logarithmic power, and exactly the same inverse epsilon power. -/
theorem integrable_and_abs_associatedIntegral_le_log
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))))
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ edge : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * B *
          |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) := by
  let K := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have explicit := integrable_and_abs_associatedIntegral_le_log_coefficient
    hd schedule hpath hfull presentations one bottom_shape layers tau he hlog
    Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  exact ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption he hB hsmall

end

end Boltzmann.Molecule.ActualFullOriginalSupportLogBound
