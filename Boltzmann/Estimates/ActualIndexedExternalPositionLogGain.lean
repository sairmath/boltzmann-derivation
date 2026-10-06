module

public import Boltzmann.Estimates.ActualBottomPositionLogGain
public import Boltzmann.Estimates.ActualNormalPositionLogGain
public import Boltzmann.Estimates.ActualPerpendicularPositionLogGain
public import Boltzmann.Estimates.ActualOOutputPositionLogGain
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonically indexed original external-position logarithmic gain

Locked arXiv:2408.07818v3, Proposition 9.2(1),
the external-position case of (9.14)--(9.15), printed pages 75--78.
The reader is the theorem-local literal Fin.append of the original two
bottom slots and two top slots. Zero-based index 0 is excluded; for an
O atom index 2 is also excluded, exactly as in the printed restrictions.

Each permitted case applies ONE existing original-source estimate to the
SAME Q, fixed tuple, full original time domain D, all-edge support and
external center. C indices 1/2/3 use the bottom/normal/perpendicular
estimates; O indices 1/3 use the bottom/O-output estimates. There is no
union estimate, coefficient multiplication, retagging, or all-state
collision identity. Actual unscaled source L1 is derived in every case.

The common fixed-d/tau threshold uses precisely the maximum of the
full, normal and perpendicular coefficients already used for indexed
position pairs, with no extra normal factor. The physical condition d>=2
is retained for the perpendicular case; Cx and Cv remain arbitrary REAL
numbers. Other fixed orientations, ambient essential-supremum transfer,
unrestricted Delta, weighted assembly and complete P9.2 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIndexedExternalPositionLogGain

open MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- At one common fixed-d/tau threshold, every permitted canonical
external-position event gives the same original retained-source bound,
without replacing Q or imposing any bound on the supplied fixed tuple. -/
theorem integrable_and_abs_normalizedIntegral_le_indexed_external_position_log
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (i : Fin 4) (hi : i ≠ 0)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O → i ≠ 2)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let fullCoefficient := sigma * c *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let normalCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
      let perpendicularCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (2 * d - 1) *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      epsilon ≤ Real.exp (-(max 1
        (max fullCoefficient (max normalCoefficient perpendicularCoefficient)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ state, Q state ≠ 0 →
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        (∀ original : M.Edge,
          ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
        ‖(state.1 (edge i)).1 - center‖ ≤ epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  classical
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd2
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let fullCoefficient := sigma * c *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let normalCoefficient := sigma *
    (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let perpendicularCoefficient := sigma *
    (4 * c + (2 : ℝ) ^ (2 * d - 1) *
      (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  have commonSmall : epsilon ≤ Real.exp (-(max 1
      (max fullCoefficient (max normalCoefficient perpendicularCoefficient)))) := hsmall
  have small_of_le (K : ℝ)
      (hK : K ≤ max fullCoefficient (max normalCoefficient perpendicularCoefficient)) :
      epsilon ≤ Real.exp (-(max 1 K)) :=
    commonSmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl hK)))
  have fullSmall : epsilon ≤ Real.exp (-(max 1 fullCoefficient)) :=
    small_of_le _ (le_max_left _ _)
  have normalSmall : epsilon ≤ Real.exp (-(max 1 normalCoefficient)) :=
    small_of_le _ ((le_max_left _ _).trans (le_max_right _ _))
  have perpendicularSmall : epsilon ≤ Real.exp (-(max 1 perpendicularCoefficient)) :=
    small_of_le _ ((le_max_right _ _).trans (le_max_right _ _))
  fin_cases i
  · exact False.elim (hi rfl)
  · apply ActualBottomPositionLogGain.integrable_and_abs_normalizedIntegral_le_bottom_position_log
      hd schedule hpath presentations one bottom_shape fixed_shape layers tau he fullSmall
      upsilon hupsilon fixed Cx Cv centers center Q hQ B hB bound
    intro state nonzero
    exact ⟨(support state nonzero).1, (support state nonzero).2.1,
      (support state nonzero).2.2⟩
  · cases kind : M.atomKind atom with
    | C =>
        apply ActualNormalPositionLogGain.integrable_and_abs_normalizedIntegral_le_normal_position_log
          hd schedule hpath presentations one bottom_shape fixed_shape kind layers tau he normalSmall
          upsilon hupsilon fixed Cx Cv centers center Q hQ B hB bound
        intro state nonzero
        exact ⟨(support state nonzero).1, (support state nonzero).2.1,
          (support state nonzero).2.2⟩
    | O => exact False.elim (hlegal kind rfl)
  · cases kind : M.atomKind atom with
    | C =>
        apply ActualPerpendicularPositionLogGain.integrable_and_abs_normalizedIntegral_le_perpendicular_position_log
          hd2 schedule hpath presentations one bottom_shape fixed_shape kind layers tau he
          perpendicularSmall upsilon hupsilon fixed Cx Cv centers center Q hQ B hB bound
        intro state nonzero
        exact ⟨(support state nonzero).1, (support state nonzero).2.1,
          (support state nonzero).2.2⟩
    | O =>
        apply ActualOOutputPositionLogGain.integrable_and_abs_normalizedIntegral_le_O_output_position_log
          hd schedule hpath presentations one bottom_shape fixed_shape kind layers tau he fullSmall
          upsilon hupsilon fixed Cx Cv centers center Q hQ B hB bound
        intro state nonzero
        exact ⟨(support state nonzero).1, (support state nonzero).2.1,
          (support state nonzero).2.2⟩

end

end Boltzmann.Molecule.ActualIndexedExternalPositionLogGain
