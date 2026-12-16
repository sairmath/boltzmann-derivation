module

public import Boltzmann.Molecule.Definition92ActualFullOCrossVelocityGain
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original full-source legal O cross-velocity logarithmic gain

Locked source: arXiv:2408.07818v3, Proposition 9.2(2), (9.16)--(9.17),
printed pages 75--78. The original full molecule and star/time Q remain.
The literal O14 OR O23 event is reduced by one actual-source cutoff, not
a sum over alternatives. Its actual incoming-pair estimate gives the
finite source norm and genuine raw L1, with no retagging of a fixed end.

Original D and ALL-edge support supply the same real layer width and
first-incoming-phase box. The exact gain is epsilon^(upsilon*(d+1)),
with coefficient tau*sphereMass*c_d^3 and real log power d*(Cx+Cv).
The single inverse epsilon factor is unchanged. At a threshold fixed by
d and tau the coefficient is absorbed into one additional log power.
There is no factor two. Cx and Cv remain arbitrary real numbers.

This covers only the two legal O cross-velocity alternatives for
measurable pointwise-controlled Q. Forbidden O serial pairs, unrestricted
Delta, ambient essential-supremum transfer, and full P9.2 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOCrossVelocityLogGain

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

private theorem incoming_factor_eq_power
    {d : ℕ} (hd : 0 < d) {epsilon L : ℝ} (he : 0 < epsilon) (hL : 0 < L)
    (B width upsilon Cx Cv : ℝ) (center : Position d) :
    (epsilon ^ (d - 1))⁻¹ * B * epsilon ^ upsilon * width *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (epsilon ^ upsilon))).toReal *
        (volume (Metric.closedBall center (L ^ Cx))).toReal *
        (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal =
      (epsilon ^ (d - 1))⁻¹ * epsilon ^ (upsilon * ((d : ℝ) + 1)) * B *
        (width * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
        L ^ ((d : ℝ) * (Cx + Cv)) := by
  rw [ball_rpow_volume hd he, ball_rpow_volume hd hL, ball_rpow_volume hd hL]
  rw [show upsilon * ((d : ℝ) + 1) = upsilon + upsilon * (d : ℝ) by ring,
    Real.rpow_add he,
    show (d : ℝ) * (Cx + Cv) = Cx * (d : ℝ) + Cv * (d : ℝ) by ring,
    Real.rpow_add hL]
  ring

/-- Original D and all-edge supports yield the exact legal O cross-velocity
gain and genuine raw-source L1, with the literal OR event and no factor two. -/
theorem integrable_and_abs_associatedIntegral_le_O_cross_velocity_coefficient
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon) (hlog : 0 < |Real.log epsilon|)
    (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv) ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1))).2‖ ≤
          epsilon ^ upsilon ∨
       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0))).2‖ ≤
          epsilon ^ upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * epsilon ^ (upsilon * ((d : ℝ) + 1)) * B *
          ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal ^ 3) *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv)) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first := (presentations atom).bottomEdgeAtSlot 0
  let second := (presentations atom).bottomEdgeAtSlot 1
  let firstOutput := (presentations atom).topEdgeAtSlot 0
  let secondOutput := (presentations atom).topEdgeAtSlot 1
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  have projected (input : Definition73RealAssociatedVariables d M)
      (nonzero : Q input ≠ 0) :
      input.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).1 ∈
        Metric.closedBall (centers first) (|Real.log epsilon| ^ Cx) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).2 ∈
        Metric.closedBall 0 (|Real.log epsilon| ^ Cv) ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm secondOutput)).2‖ ≤
          epsilon ^ upsilon ∨
       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm second)).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm firstOutput)).2‖ ≤
          epsilon ^ upsilon) := by
    obtain ⟨times, edges, proximity⟩ := support input nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, proximity⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using (edges first).1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
  have low := ActualFullOCrossVelocityGain.fullRegularAssociated_bound_of_original_O_cross_velocity_support
    hd schedule hpath hfull presentations one bottom_shape hO he Q hQ B timeLower timeUpper
    (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ upsilon)
    (centers first) hB (Real.rpow_nonneg he.le upsilon) bound projected
  have intervalWidth : (volume (Set.Icc timeLower timeUpper)).toReal = (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [intervalWidth] at signed
  exact signed.trans_eq
    (incoming_factor_eq_power hd he hlog B (tau.1 : ℝ) upsilon Cx Cv (centers first))

/-- At the fixed-d/tau threshold, the same original legal O disjunction has
coefficient one, with one extra log power and the original inverse epsilon. -/
theorem integrable_and_abs_associatedIntegral_le_O_cross_velocity_log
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv) ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1))).2‖ ≤
          epsilon ^ upsilon ∨
       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt
            (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0))).2‖ ≤
          epsilon ^ upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1) := by
  let K := (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (NNReal.coe_nonneg tau.1) ENNReal.toReal_nonneg)
    (pow_nonneg ENNReal.toReal_nonneg 3)
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hlog : 0 < |Real.log epsilon| :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans max_le_log)
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have exponent : upsilon ≤ upsilon * ((d : ℝ) + 1) := by
    nlinarith [mul_nonneg hupsilon.1.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have power_le : epsilon ^ (upsilon * ((d : ℝ) + 1)) ≤ epsilon ^ upsilon :=
    Real.rpow_le_rpow_of_exponent_ge he heOne exponent
  have explicit := integrable_and_abs_associatedIntegral_le_O_cross_velocity_coefficient
    hd schedule hpath hfull presentations one bottom_shape hO layers tau he hlog
    upsilon hupsilon Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := d) (B := epsilon ^ upsilon * B) (K := K) (p := (d : ℝ) * (Cx + Cv))
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  calc
    _ ≤ (epsilon ^ (d - 1))⁻¹ * epsilon ^ upsilon * B * K *
        |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left power_le (inv_nonneg.mpr (pow_nonneg he.le _))) hB)
          hK) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) * K *
        |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv)) := by ring
    _ ≤ _ := absorbed

end

end Boltzmann.Molecule.ActualFullOCrossVelocityLogGain
