module

public import Boltzmann.Estimates.ActualOneFixedTopCFirstBottomExternalPositionBound
public import Boltzmann.Estimates.NormalPositionLogCoefficient
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Actual fixed-top C first-bottom external-position logarithmic gains


Locked arXiv:2408.07818v3, Proposition 9.2(1), the third alternative
of (9.14) and its signed-time proof on printed pages 75--78.
The literal original TOP0 is fixed; original BOTTOM0 lies near an
arbitrary external center. The SAME measurable real Q is supported in
the original strict D and all original phase boxes.

The native translated-normal source estimate supplies source L1 before
the signed bound. Its exact coefficient is
sphereMass*(4*c_d+2^(d+1)*(4*(1+1/log2)+tau)).
As in the compiled serial-position consumer, the internal dyadic cutoff
and tube radius are BOTH epsilon^(1-upsilon); the existing numeric
provider uses epsilon^(1-upsilon) <= epsilon^upsilon. No epsilon
enlargement or new scalar proof is introduced.

The native C clock reflection is retained inside the source provider;
the original layer interval has exact real width tau. The center and
both support exponents remain arbitrary, including negative Cv. The
explicit dimension/tau-only threshold absorbs the coefficient into one
additional logarithm. No separate fixed-speed, source law, finite-source,
L1 or own-norm premise is added. No O branch, arbitrary-center measurability,
other position index, full Proposition 9.2 or Section 6 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopCFirstBottomExternalPositionLogGain

open MeasureTheory
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Original D, all-edge boxes and original BOTTOM0 proximity to any center
give actual fixed-TOP0 source L1 and the native normal coefficient. -/
theorem integrable_and_abs_normalizedIntegral_le_C_first_bottom_external_position_log_coefficient
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).1 - center‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
              (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))) *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 1) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).topEdgeAtSlot 0
  let second := (presentations atom).topEdgeAtSlot 1
  let firstBottom := (presentations atom).bottomEdgeAtSlot 0
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  let r := epsilon ^ (1 - upsilon)
  have hr : 0 < r := Real.rpow_pos_of_pos he _
  have exponent_nonnegative : 0 ≤ 1 - upsilon := by linarith [hupsilon.2]
  have hrOne : r ≤ 1 := Real.rpow_le_one he.le heOne exponent_nonnegative
  have projected (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc timeLower timeUpper ∧
      ‖(state.1 first).2‖ ≤ |Real.log epsilon| ^ Cv ∧
      ‖(state.1 second).2‖ ≤ |Real.log epsilon| ^ Cv ∧
      ‖(state.1 firstBottom).1 - center‖ ≤ r := by
    obtain ⟨times, edges, proximity⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, proximity⟩
    · exact (edges first).2
    · exact (edges second).2
  have low :=
    ActualOneFixedTopCFirstBottomExternalPositionBound.retainedFixedTop_bound_of_original_C_first_bottom_external_position_support
      hd schedule hpath presentations one top_shape fixed_shape hC he fixed Q hQ
      center B timeLower timeUpper (|Real.log epsilon| ^ Cv) r r
      hB (Real.rpow_nonneg (abs_nonneg _) Cv) hr.le hr hrOne bound projected
  have intervalMass : volume (Set.Icc timeLower timeUpper) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width]
  have numeric :=
    Estimates.NormalPositionLogCoefficient.normal_position_coefficient_toReal_le_log_gain
      hd he heOne hLogOne upsilon hupsilon B (tau.1 : ℝ) Cv hB
      (NNReal.coe_nonneg tau.1)
  refine ⟨low.2.1, low.2.2.trans ?_⟩
  simpa only [intervalMass] using numeric

/-- The threshold depends only on dimension and fixed real tau, before the
original fixed top tuple, support exponents, centers and test vary. -/
theorem integrable_and_abs_normalizedIntegral_le_C_first_bottom_external_position_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
        (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).1 - center‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  let K := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
        (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hLogOne : 1 ≤ |Real.log epsilon| := (le_max_left 1 K).trans max_le_log
  have explicit := integrable_and_abs_normalizedIntegral_le_C_first_bottom_external_position_log_coefficient
    hd schedule hpath presentations one top_shape fixed_shape hC layers tau he heOne hLogOne
    upsilon hupsilon fixed Cx Cv centers center Q hQ B hB bound support
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (B := epsilon ^ upsilon * B) (K := K)
    (p := ((d : ℝ) + 1) * max 0 Cv + 1)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, add_assoc,
    show (1 : ℝ) + 1 = 2 by norm_num] using absorbed

end

end Boltzmann.Molecule.ActualOneFixedTopCFirstBottomExternalPositionLogGain
