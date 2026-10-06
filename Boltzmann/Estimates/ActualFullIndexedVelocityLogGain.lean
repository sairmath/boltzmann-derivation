module

public import Boltzmann.Estimates.ActualFullIncomingVelocityLogGain
public import Boltzmann.Estimates.ActualFullOutgoingVelocityLogGain
public import Boltzmann.Estimates.ActualFullOCrossVelocityLogGain
public import Boltzmann.Estimates.ActualFullCSerialVelocityLogGain
public import Boltzmann.Estimates.ActualFullCCrossVelocityLogGain
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonically indexed original full-source velocity-pair logarithmic gain

Locked arXiv:2408.07818v3, original (9.1)/(9.6)
and the permitted velocity pairs in Proposition 9.2(2), (9.16)--(9.21),
complete printed pages 75--78. The indices literally concatenate the
original bottom slots and top slots with theorem-local Fin.append.
Every edge is read through the original full star-edge equivalence.

All distinct C pairs and permitted O pairs share one fixed-d/tau
threshold. The forbidden unordered O serial pairs {0,2} and {1,3} are
explicitly excluded. Reversed orders use norm_sub_rev. Each case applies
one existing actual full-source theorem to the SAME original Q; no
splitting, union-bound factor, end retagging, or source-law premise occurs.

The common logarithmic exponent is the maximum of the incoming/outgoing,
C serial, and C cross exponents. The threshold gives |log epsilon|>=1,
so real-power monotonicity works for arbitrary real Cx and Cv, including
negative values. Physical d>=2 is retained for the perpendicular case.
The original D, all-edge support, unnormalized measures and single inverse
epsilon factor remain. Genuine raw-source L1 is concluded, not assumed.
This covers this original full one-atom velocity-pair family, not other
fixed orientations, position/weighted cases, singular essential-supremum
transport, unrestricted Delta or complete Proposition 9.2/9.7/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullIndexedVelocityLogGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A single fixed-d/tau threshold and maximum real log exponent cover
every legal ordered pair of distinct original four-slot velocity indices.
The original full-source test and its genuine integrability are retained. -/
theorem integrable_and_abs_associatedIntegral_le_indexed_velocity_pair_log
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
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      epsilon ≤ Real.exp (-(max 1
        (max ((tau.1 : ℝ) * sigma * c ^ 3)
          ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)))))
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
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).2 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).2‖ ≤
          epsilon ^ upsilon) :
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^
            (max ((d : ℝ) * (Cx + Cv))
              (max ((d : ℝ) * (Cx + 2 * Cv))
                ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1) := by
  classical
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd2
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let ballCoefficient := (tau.1 : ℝ) * sigma * c ^ 3
  let crossCoefficient := (2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2
  have commonSmall : epsilon ≤ Real.exp (-(max 1
      (max ballCoefficient crossCoefficient))) := hsmall
  have small_of_le (K : ℝ) (hK : K ≤ max ballCoefficient crossCoefficient) :
      epsilon ≤ Real.exp (-(max 1 K)) :=
    commonSmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl hK)))
  have ballSmall : epsilon ≤ Real.exp (-(max 1 ballCoefficient)) :=
    small_of_le _ (le_max_left _ _)
  have crossSmall : epsilon ≤ Real.exp (-(max 1 crossCoefficient)) :=
    small_of_le _ (le_max_right _ _)
  have logarithm : Real.log epsilon ≤ -(max 1 (max ballCoefficient crossCoefficient)) :=
    (Real.log_le_iff_le_exp he).mpr commonSmall
  have max_le_log : max 1 (max ballCoefficient crossCoefficient) ≤
      |Real.log epsilon| :=
    (by linarith : max 1 (max ballCoefficient crossCoefficient) ≤
      -Real.log epsilon).trans (neg_le_abs _)
  have logOne : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans max_le_log
  let p := max ((d : ℝ) * (Cx + Cv))
    (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv))
  let event (first second : Fin 4) : Prop :=
    ∀ input, Q input ≠ 0 →
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge first))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge second))).2‖ ≤
        epsilon ^ upsilon
  let conclusion : Prop :=
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) * |Real.log epsilon| ^ (p + 1)
  change conclusion
  have promote (q : ℝ) (hq : q ≤ p)
      (known : Integrable Q
          (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
        |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
          (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
            |Real.log epsilon| ^ (q + 1)) : conclusion := by
    refine ⟨known.1, known.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le logOne (by linarith : q + 1 ≤ p + 1))
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg he.le _))
        (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB))
  have near : event i j := fun input nonzero ↦ (support input nonzero).2.2
  have reverse {first second : Fin 4} (proximity : event first second) :
      event second first := by
    intro input nonzero
    rw [norm_sub_rev]
    exact proximity input nonzero
  have incoming (proximity : event 0 1) : conclusion := by
    apply promote ((d : ℝ) * (Cx + Cv)) (le_max_left _ _)
    apply ActualFullIncomingVelocityLogGain.integrable_and_abs_associatedIntegral_le_incoming_velocity_log
      hd schedule hpath hfull presentations one bottom_shape layers tau he ballSmall
      upsilon hupsilon Cx Cv centers Q hQ B hB bound
    intro input nonzero
    exact ⟨(support input nonzero).1, (support input nonzero).2.1,
      proximity input nonzero⟩
  have outgoing (proximity : event 2 3) : conclusion := by
    apply promote ((d : ℝ) * (Cx + Cv)) (le_max_left _ _)
    apply ActualFullOutgoingVelocityLogGain.integrable_and_abs_associatedIntegral_le_outgoing_velocity_log
      hd schedule hpath hfull presentations one bottom_shape layers tau he ballSmall
      upsilon hupsilon Cx Cv centers Q hQ B hB bound
    intro input nonzero
    exact ⟨(support input nonzero).1, (support input nonzero).2.1,
      proximity input nonzero⟩
  have serial (hC : M.atomKind atom = .C)
      (proximity : event 0 2 ∨ event 1 3) : conclusion := by
    apply promote ((d : ℝ) * (Cx + 2 * Cv))
      ((le_max_left _ _).trans (le_max_right _ _))
    apply ActualFullCSerialVelocityLogGain.integrable_and_abs_associatedIntegral_le_C_serial_velocity_log
      hd schedule hpath hfull presentations one bottom_shape hC layers tau he ballSmall
      upsilon hupsilon Cx Cv centers Q hQ B hB bound
    intro input nonzero
    refine ⟨(support input nonzero).1, (support input nonzero).2.1, ?_⟩
    rcases proximity with first | second
    · exact Or.inl (first input nonzero)
    · exact Or.inr (second input nonzero)
  have cross (proximity : event 0 3 ∨ event 1 2) : conclusion := by
    cases kind : M.atomKind atom with
    | C =>
        apply promote ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)
          ((le_max_right _ _).trans (le_max_right _ _))
        apply ActualFullCCrossVelocityLogGain.integrable_and_abs_associatedIntegral_le_C_cross_velocity_log
          hd2 schedule hpath hfull presentations one bottom_shape kind layers tau he crossSmall
          upsilon hupsilon Cx Cv centers Q hQ B hB bound
        intro input nonzero
        refine ⟨(support input nonzero).1, (support input nonzero).2.1, ?_⟩
        rcases proximity with first | second
        · exact Or.inl (first input nonzero)
        · exact Or.inr (second input nonzero)
    | O =>
        apply promote ((d : ℝ) * (Cx + Cv)) (le_max_left _ _)
        apply ActualFullOCrossVelocityLogGain.integrable_and_abs_associatedIntegral_le_O_cross_velocity_log
          hd schedule hpath hfull presentations one bottom_shape kind layers tau he ballSmall
          upsilon hupsilon Cx Cv centers Q hQ B hB bound
        intro input nonzero
        refine ⟨(support input nonzero).1, (support input nonzero).2.1, ?_⟩
        rcases proximity with first | second
        · exact Or.inl (first input nonzero)
        · exact Or.inr (second input nonzero)
  cases kind : M.atomKind atom with
  | C =>
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact incoming near
      · exact serial kind (Or.inl near)
      · exact cross (Or.inl near)
      · exact incoming (reverse near)
      · exact False.elim (hij rfl)
      · exact cross (Or.inr near)
      · exact serial kind (Or.inr near)
      · exact serial kind (Or.inl (reverse near))
      · exact cross (Or.inr (reverse near))
      · exact False.elim (hij rfl)
      · exact outgoing near
      · exact cross (Or.inl (reverse near))
      · exact serial kind (Or.inr (reverse near))
      · exact outgoing (reverse near)
      · exact False.elim (hij rfl)
  | O =>
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact incoming near
      · exact False.elim ((hlegal kind).1 rfl)
      · exact cross (Or.inl near)
      · exact incoming (reverse near)
      · exact False.elim (hij rfl)
      · exact cross (Or.inr near)
      · exact False.elim ((hlegal kind).2 rfl)
      · exact False.elim ((hlegal kind).1 (Finset.pair_comm 2 0))
      · exact cross (Or.inr (reverse near))
      · exact False.elim (hij rfl)
      · exact outgoing near
      · exact cross (Or.inl (reverse near))
      · exact False.elim ((hlegal kind).2 (Finset.pair_comm 3 1))
      · exact outgoing (reverse near)
      · exact False.elim (hij rfl)

end

end Boltzmann.Molecule.ActualFullIndexedVelocityLogGain
