module

public import Boltzmann.Molecule.Definition92ActualFullExternalPositionGain
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Original full-source external-position gain at every canonical index

Locked arXiv:2408.07818v3, Proposition 9.2(2),
the external-position case of (9.16), and its proof after (9.21), complete
printed pages 75--78. The supplied index literally concatenates the two
original bottom slots and the two original top slots. Both actual atom
kinds and all four indices use the SAME original full molecule and Q.

The original angular source bound integrates the translated position ball,
retaining its exact radius epsilon^(1-upsilon), signed clock and both
incoming velocity volumes. Original D supplies its real interval of width
tau, and original ALL-edge support supplies both speed bounds. No original
position support is needed for the numerical coefficient: Cx and the
original centers remain in the input support but disappear from the bound.

The exact gain is epsilon^(d*(1-upsilon)), with coefficient
2*tau*sphereMass*c_d^3 and real log exponent (2*d+1)*Cv. Positive dimension
and 0<upsilon<1/2 imply the weaker epsilon^upsilon gain when epsilon<=1.
The fixed-d/tau threshold absorbs the coefficient into one extra log power.
There is no index-union factor, flag retagging, scattering-measure symmetry,
time division, source or L1 premise, or ambient-AE transfer. The original
single inverse epsilon power and genuine raw-source integrability remain.
This covers only the original full external-position family, not the
pair-position, weighted, unrestricted Delta, or complete P9.2/9.7 cases.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullExternalPositionLogGain

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem ball_rpow_volume {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (center : Position d) (p : ℝ) :
    (volume (Metric.closedBall center (L ^ p))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal * L ^ (p * (d : ℝ)) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_closedBall (Fin d) center (L ^ p), Fintype.card_fin]
  change ((ENNReal.ofReal (L ^ p)) ^ d *
    Estimates.euclideanBallVolumeConstant d).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le p),
    ← Real.rpow_mul_natCast hL.le p d]
  exact mul_comm _ _

private theorem external_position_factor_eq_power
    {d : ℕ} (hd : 0 < d) {epsilon L : ℝ} (he : 0 < epsilon) (hL : 0 < L)
    (B width upsilon Cv : ℝ) :
    (epsilon ^ (d - 1))⁻¹ * B * (2 * L ^ Cv) * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Position d) (epsilon ^ (1 - upsilon)))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (epsilon ^ (d - 1))⁻¹ * epsilon ^ ((d : ℝ) * (1 - upsilon)) * B *
        (2 * width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
        L ^ ((2 * (d : ℝ) + 1) * Cv) := by
  simp only [ball_rpow_volume hd he, ball_rpow_volume hd hL]
  have powerProduct : L ^ ((2 * (d : ℝ) + 1) * Cv) =
      L ^ Cv * L ^ (Cv * (d : ℝ)) * L ^ (Cv * (d : ℝ)) := by
    rw [show (2 * (d : ℝ) + 1) * Cv = (Cv + Cv * (d : ℝ)) + Cv * (d : ℝ) by ring]
    simp only [Real.rpow_add hL]
  rw [powerProduct,
    show (d : ℝ) * (1 - upsilon) = (1 - upsilon) * (d : ℝ) by ring]
  ring

/-- Every supplied original four-slot position gives the same exact
d-dimensional epsilon gain and genuine raw-source L1. The arbitrary real
Cx remains only in the unchanged original support, not in the bound. -/
theorem integrable_and_abs_associatedIntegral_le_external_position_coefficient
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
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ input, Q input ≠ 0 →
        input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        (∀ original : M.Edge,
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
            centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
            |Real.log epsilon| ^ Cv) ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * epsilon ^ ((d : ℝ) * (1 - upsilon)) * B *
          (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
          |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let first := presentation.bottomEdgeAtSlot 0
  let second := presentation.bottomEdgeAtSlot 1
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (input : Definition73RealAssociatedVariables d M)
      (nonzero : Q input ≠ 0) :
      input.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm second)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
        epsilon ^ (1 - upsilon) := by
    obtain ⟨times, edges, proximity⟩ := support input nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, proximity⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualFullExternalPositionGain.fullRegularAssociated_bound_of_original_external_position_support
    hd schedule hpath hfull presentations one bottom_shape i he Q hQ B timeLower timeUpper
    (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - upsilon)) xStar hB
    (Real.rpow_nonneg (abs_nonneg _) Cv) (Real.rpow_nonneg he.le (1 - upsilon)) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans_eq
    (external_position_factor_eq_power hd he hlog B (tau.1 : ℝ) upsilon Cv)

/-- The common fixed-d/tau threshold gives coefficient one at every supplied
canonical index, for either actual atom kind, retaining the original inverse
epsilon factor and adding only one real logarithmic power. -/
theorem integrable_and_abs_associatedIntegral_le_external_position_log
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
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ input, Q input ≠ 0 →
        input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        (∀ original : M.Edge,
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
            centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
            |Real.log epsilon| ^ Cv) ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv + 1) := by
  let K := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (NNReal.coe_nonneg tau.1))
      ENNReal.toReal_nonneg) (pow_nonneg ENNReal.toReal_nonneg 3)
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have hdReal : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d from hd)
  have oneMinusNonnegative : 0 ≤ 1 - upsilon := by linarith [hupsilon.2]
  have exponent : upsilon ≤ (d : ℝ) * (1 - upsilon) := by
    calc
      upsilon ≤ 1 - upsilon := by linarith [hupsilon.2]
      _ ≤ (d : ℝ) * (1 - upsilon) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hdReal oneMinusNonnegative
  have power_le : epsilon ^ ((d : ℝ) * (1 - upsilon)) ≤ epsilon ^ upsilon :=
    Real.rpow_le_rpow_of_exponent_ge he heOne exponent
  have explicit := integrable_and_abs_associatedIntegral_le_external_position_coefficient
    hd schedule hpath hfull presentations one bottom_shape i layers tau he hlog
    upsilon hupsilon Cx Cv centers xStar Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := d) (B := epsilon ^ upsilon * B) (K := K)
    (p := (2 * (d : ℝ) + 1) * Cv)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  calc
    _ ≤ (epsilon ^ (d - 1))⁻¹ * epsilon ^ upsilon * B * K *
        |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left power_le (inv_nonneg.mpr (pow_nonneg he.le _))) hB)
          hK) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) * K *
        |Real.log epsilon| ^ ((2 * (d : ℝ) + 1) * Cv) := by ring
    _ ≤ _ := absorbed

end

end Boltzmann.Molecule.ActualFullExternalPositionLogGain
