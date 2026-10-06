module

public import Boltzmann.Estimates.ActualFortyFourIncomingMixedStrongCloseBound
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty
public import Boltzmann.Estimates.StrongCloseNormalizedVolume

/-!
# The printed strong-close gain on the actual incoming-mixed C/O whole-{44} source

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed78--79/83.
The literal two-atom/seven-edge incidence derives the no-empty condition;
it is not inferred from fullness. The original actual joint bound then
combines with the precise two-mark normalized pair volume exactly once.
For the printed dimension/upsilon/small-epsilon range the SAME original
signed test gains epsilon^upsilon, with derived source L1. The full real
support exponent and all constants remain visible: the crude fiber adds
one velocity-ball constant to the four endpoint-ball constants.

No time-gap, distinct-layer, gained-{33A} case, supplied source identity,
integrability or endpoint admissibility premise is used. This treats the
incoming-mixed C/O orientation of the actual regular joint source, not all possible
orientations, physical Delta or the complete Proposition9.3/Section6.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourIncomingMixedStrongCloseGain

open Classical MeasureTheory
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

private theorem coefficient_eq {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (Cstar B : ℝ) (hB : 0 ≤ B)
    (tau : PositiveLayerWidth) :
    (((ENNReal.ofReal (2 * L ^ Cstar) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))) *
      ENNReal.ofReal (tau.1 : ℝ)).toReal *
      ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar))) =
      (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
      L ^ ((3 * (d : ℝ) + 1) * Cstar) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have radius : 0 ≤ L ^ Cstar := Real.rpow_nonneg hL.le _
  have widthNonnegative : 0 ≤ (tau.1 : ℝ) := by exact_mod_cast tau.2.le
  have ball : (volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal * L ^ ((d : ℝ) * Cstar) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) (L ^ Cstar),
      Fintype.card_fin]
    change ((ENNReal.ofReal (L ^ Cstar)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal radius,
      ← Real.rpow_mul_natCast hL.le Cstar d, mul_comm Cstar (d : ℝ)]
    exact mul_comm _ _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) radius),
    ENNReal.toReal_ofReal widthNonnegative, ball]
  have powers : L ^ ((3 * (d : ℝ) + 1) * Cstar) =
      L ^ Cstar * L ^ ((d : ℝ) * Cstar) * L ^ (2 * (d : ℝ) * Cstar) := by
    rw [show (3 * (d : ℝ) + 1) * Cstar =
      (Cstar + (d : ℝ) * Cstar) + 2 * (d : ℝ) * Cstar by ring]
    simp only [Real.rpow_add hL]
  rw [powers]
  ring

/-- The actual original incoming-mixed C/O whole-{44} source gains the printed
epsilon power. Seven literal edges remove the no-empty assumption, and
the SAME real support exponent and full native coefficient are retained. -/
theorem integrable_and_abs_original_jointIntegral_le_upsilon
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (center : Position d) (Cstar upsilon B : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).topEdgeAtSlot 0),
        state.1 ((presentations G).bottomEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon))) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Integrable Q source ∧
      |factor * ∫ state, Q state ∂source| ≤
        (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
  have dimension : 0 < d := by omega
  have two : data.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    data.incidence wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts two seven bond bondForm uniqueBond
  have radius : 0 ≤ L ^ Cstar := Real.rpow_nonneg hL.le _
  have hB : 0 ≤ B := (abs_nonneg (Q (0, 0))).trans (bound (0, 0))
  have actual :=
    ActualFortyFourIncomingMixedStrongCloseBound.integrable_and_abs_original_jointIntegral_le_marked_pair_volume
      data wellFormed shape F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule hC hO dimension he tau center (L ^ Cstar)
      (epsilon ^ (1 - upsilon)) (L ^ Cstar) B radius Q hQ bound support pairSupport
  let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
  let K := (ENNReal.ofReal (2 * L ^ Cstar) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))) *
    ENNReal.ofReal (tau.1 : ℝ)
  let V := (volume : Measure (PhasePoint d × PhasePoint d))
    (pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)))
  refine ⟨actual.1, actual.2.2.trans ?_⟩
  change (ENNReal.ofReal ratio * (K * V)).toReal ≤ _
  calc
    _ = K.toReal * (ratio * V.toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (zpow_pos he _).le]
      ring
    _ ≤ K.toReal * ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar) * epsilon ^ upsilon) :=
      mul_le_mul_of_nonneg_left
        (StrongCloseNormalizedVolume.normalized_pair_volume_le
          hd hL he heOne center Cstar upsilon hupsilon) ENNReal.toReal_nonneg
    _ = _ := by
      rw [← mul_assoc]
      exact congrArg (fun a : ℝ => a * epsilon ^ upsilon)
        (coefficient_eq dimension hL Cstar B hB tau)

end

end Boltzmann.Molecule.ActualFortyFourIncomingMixedStrongCloseGain
