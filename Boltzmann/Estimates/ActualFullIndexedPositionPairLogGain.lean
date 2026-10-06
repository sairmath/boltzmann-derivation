module

public import Boltzmann.Estimates.ActualFullIndexedPositionPairBound
public import Boltzmann.Estimates.UniformPositionPairLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original full-source indexed position-pair logarithmic gain

Locked arXiv:2408.07818v3, Proposition9.2(2),
the pair-position case of (9.16), complete printed75--78. The original
full source is integrated directly in its first-phase angular chart.
Signed-time dyadic slices, including the near-zero region, are already
bounded with the maximum of the three actual velocity-slice coefficients.
The common radius abs(epsilon)+rho is an explicit enlargement, including
for serial C pairs; no sharper-radius claim is made for this uniform bound.

Original strict D gives the same real width tau. ALL-edge support gives
the genuinely integrated first-position and first-speed volumes. The
additional log exponent d*(Cx+Cv) is exact, with arbitrary real Cx/Cv.
The inverse natural epsilon power is retained, and raw-source L1 is
derived, not assumed. Explicit O exclusions and dimension d>=2 remain.
This is not ambient essential-supremum transfer, unrestricted Delta,
other fixed orientations, weighted pairs or complete P9.2/9.7/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullIndexedPositionPairLogGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The fixed-d/tau coefficient includes the two outer phase volumes and
the maximum of the full, enlarged-normal and perpendicular slice bounds. -/
def uniformPositionPairLogConstant (d : ℕ) (tau : ℝ) : ℝ :=
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let k := 1 + 1 / Real.log 2
  c ^ 2 * max (sigma * c * (4 + (2 : ℝ) ^ d * (8 * k + 2 * tau)))
    (max (2 * (sigma * (4 * c + (2 : ℝ) ^ (d + 1) * (4 * k + tau))))
      (sigma * (4 * c + (2 : ℝ) ^ (2 * d - 1) * (8 * k + 2 * tau))))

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

/-- Original time-domain and all-edge support instantiate the actual
uniform pair-position source bound, with explicit coefficient and real powers. -/
theorem integrable_and_abs_associatedIntegral_le_indexed_position_pair_coefficient
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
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
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hLogOne : 1 ≤ |Real.log epsilon|)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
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
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          uniformPositionPairLogConstant d (tau.1 : ℝ) *
          |Real.log epsilon| ^
            ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 1) := by
  have hd : 0 < d := by omega
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let first := presentation.bottomEdgeAtSlot 0
  let second := presentation.bottomEdgeAtSlot 1
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let timeLower := (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let timeUpper := ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  let L := |Real.log epsilon|
  let r := epsilon ^ (1 - upsilon)
  have hL : 0 < L := zero_lt_one.trans_le hLogOne
  have hr : 0 < r := Real.rpow_pos_of_pos he _
  have hrOne : r ≤ 1 := Real.rpow_le_one he.le heOne (by linarith [hupsilon.2])
  have epsilon_le_r : epsilon ≤ r := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge he heOne
        (by linarith [hupsilon.1] : 1 - upsilon ≤ (1 : ℝ)))
  have hscale : |epsilon| + r ≤ 2 * r := by
    rw [abs_of_pos he]
    linarith
  have projected (input : Definition73RealAssociatedVariables d M)
      (nonzero : Q input ≠ 0) :
      input.2 atom ∈ Set.Icc timeLower timeUpper ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).1 ∈
        Metric.closedBall (centers first) (L ^ Cx) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm first)).2 ∈
        Metric.closedBall 0 (L ^ Cv) ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm second)).2 ∈
        Metric.closedBall 0 (L ^ Cv) ∧
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤ r := by
    obtain ⟨times, edges, proximity⟩ := support input nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp times).1 atom
    refine ⟨⟨window.1.le, window.2.le⟩, ?_, ?_, ?_, proximity⟩
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using (edges first).1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges first).2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (edges second).2
  have low := ActualFullIndexedPositionPairBound.fullRegularAssociated_bound_of_original_indexed_position_pair_support
    hd2 schedule hpath hfull presentations one bottom_shape i j hij hlegal he Q hQ
    B timeLower timeUpper (L ^ Cx) (L ^ Cv) r r (centers first)
    hB (Real.rpow_nonneg hL.le Cv) hr.le hr hrOne hscale bound projected
  have intervalWidth : volume (Set.Icc timeLower timeUpper) = ENNReal.ofReal (tau.1 : ℝ) := by
    have width : timeUpper - timeLower = (tau.1 : ℝ) := by
      dsimp only [timeUpper, timeLower]
      ring
    rw [Real.volume_Icc, width]
  have coefficient :=
    Estimates.UniformPositionPairLogCoefficient.uniform_position_pair_coefficient_toReal_le_log_gain
      hd2 he heOne hLogOne upsilon hupsilon B (tau.1 : ℝ) Cv hB (NNReal.coe_nonneg tau.1)
  refine ⟨low.2.1, low.2.2.trans ?_⟩
  rw [intervalWidth]
  have enlarged := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left coefficient (inv_nonneg.mpr (pow_nonneg he.le (d - 1))))
      (show 0 ≤ (volume (Metric.closedBall (centers first) (L ^ Cx))).toReal from
        ENNReal.toReal_nonneg))
    (show 0 ≤ (volume (Metric.closedBall (0 : Velocity d) (L ^ Cv))).toReal from
      ENNReal.toReal_nonneg)
  refine enlarged.trans_eq ?_
  rw [ball_rpow_volume hd hL, ball_rpow_volume hd hL]
  dsimp only [uniformPositionPairLogConstant]
  have power : L ^ ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 1) =
      L ^ (((d : ℝ) + 1) * max 0 Cv + 1) *
        L ^ (Cx * (d : ℝ)) * L ^ (Cv * (d : ℝ)) := by
    rw [show (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 1 =
      ((((d : ℝ) + 1) * max 0 Cv + 1) + Cx * (d : ℝ)) + Cv * (d : ℝ) by ring,
      Real.rpow_add hL, Real.rpow_add hL]
  rw [power]
  ring

/-- The fixed-d/tau threshold absorbs the explicit uniform position-pair
coefficient into one further logarithmic power, preserving the supplied pair. -/
theorem integrable_and_abs_associatedIntegral_le_indexed_position_pair_log
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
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
    (hsmall : epsilon ≤ Real.exp (-(max 1 (uniformPositionPairLogConstant d (tau.1 : ℝ)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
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
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^
            ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2) := by
  let K := uniformPositionPairLogConstant d (tau.1 : ℝ)
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 1 K ≤ |Real.log epsilon| :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have hLogOne : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans max_le_log
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  have explicit := integrable_and_abs_associatedIntegral_le_indexed_position_pair_coefficient
    hd2 schedule hpath hfull presentations one bottom_shape i j hij hlegal layers tau
    he heOne hLogOne upsilon hupsilon Cx Cv centers Q hQ B hB bound support
  refine ⟨explicit.1, explicit.2.trans ?_⟩
  have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := d) (B := epsilon ^ upsilon * B) (K := K)
    (p := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 1)
    he (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB) hsmall
  simpa only [show (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 1 + 1 =
    (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2 by ring] using absorbed

end

end Boltzmann.Molecule.ActualFullIndexedPositionPairLogGain
