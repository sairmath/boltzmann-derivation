module

public import Boltzmann.Estimates.ActualPositionPairLogGain
public import Boltzmann.Estimates.ActualCPositionPairLogGain
public import Boltzmann.Estimates.ActualOCrossPositionPairLogGain
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonically indexed original position-pair logarithmic gain

Locked arXiv:2408.07818v3, original (9.1)/(9.5)
and the allowed position pairs of Proposition 9.2(1), printed pages
75--78. The four indices are literally the existing two bottom slots
followed by the existing two top slots of the same original atom.
The reader is theorem-local `Fin.append`; no new coordinate carrier or
renaming of original edges is introduced.

Every distinct C pair is covered. For O, the unordered zero-based pairs
{0,2} and {1,3} are explicitly excluded, as in the printed serial-pair
exclusion. Reversed orders use only symmetry of the position distance.
Each case applies one existing estimate to the SAME Q and fixed tuple;
there is no splitting of Q, union bound or doubled coefficient.

The common threshold is the maximum of the full, normal and perpendicular
coefficients, so it is uniform in the indices and atom kind at fixed d
and tau. Physical d>=2 is retained for the C perpendicular case. The
original full D, all-edge support, arbitrary real Cx/Cv and signed times
remain, and genuine raw-source L1 is concluded, not assumed. This is the
literal one-fixed-bottom setting with the existing bottom-shape premise;
other fixed orientations, ambient essential-supremum transfer,
unrestricted Delta and complete Proposition 9.2 are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIndexedPositionPairLogGain

open MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- One common fixed-d/tau threshold gives the same original-source bound
for every allowed ordered pair of distinct canonical four-slot indices.
The O exclusions are unordered and do not impose a choice of orientation. -/
theorem integrable_and_abs_normalizedIntegral_le_indexed_position_pair_log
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
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3})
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
        ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤
          epsilon ^ (1 - upsilon)) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  classical
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd2
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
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
  let event (first second : Fin 4) : Prop :=
    ∀ state, Q state ≠ 0 →
      ‖(state.1 (edge first)).1 - (state.1 (edge second)).1‖ ≤
        epsilon ^ (1 - upsilon)
  let conclusion : Prop :=
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2)
  change conclusion
  have near : event i j := fun state nonzero ↦ (support state nonzero).2.2
  have reverse {first second : Fin 4} (proximity : event first second) :
      event second first := by
    intro state nonzero
    rw [norm_sub_rev]
    exact proximity state nonzero
  have incoming (proximity : event 0 1) : conclusion := by
    apply ActualPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_incoming_position_pair_log
      hd schedule hpath presentations one bottom_shape fixed_shape layers tau he fullSmall
      upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound
    intro state nonzero
    exact ⟨(support state nonzero).1, (support state nonzero).2.1,
      proximity state nonzero⟩
  have outgoing (proximity : event 2 3) : conclusion := by
    apply ActualPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_outgoing_position_pair_log
      hd schedule hpath presentations one bottom_shape fixed_shape layers tau he fullSmall
      upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound
    intro state nonzero
    exact ⟨(support state nonzero).1, (support state nonzero).2.1,
      proximity state nonzero⟩
  have serial (hC : M.atomKind atom = .C)
      (proximity : event 0 2 ∨ event 1 3) : conclusion := by
    apply ActualCPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_C_serial_position_pair_log
      hd schedule hpath presentations one bottom_shape fixed_shape hC layers tau he normalSmall
      upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound
    intro state nonzero
    refine ⟨(support state nonzero).1, (support state nonzero).2.1, ?_⟩
    rcases proximity with first | second
    · exact Or.inl (first state nonzero)
    · exact Or.inr (second state nonzero)
  have cross (proximity : event 0 3 ∨ event 1 2) : conclusion := by
    cases kind : M.atomKind atom with
    | C =>
        apply ActualCPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_C_cross_position_pair_log
          hd2 schedule hpath presentations one bottom_shape fixed_shape kind layers tau he
          perpendicularSmall upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound
        intro state nonzero
        refine ⟨(support state nonzero).1, (support state nonzero).2.1, ?_⟩
        rcases proximity with first | second
        · exact Or.inl (first state nonzero)
        · exact Or.inr (second state nonzero)
    | O =>
        apply ActualOCrossPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_O_cross_position_pair_log
          hd schedule hpath presentations one bottom_shape fixed_shape kind layers tau he
          fullSmall upsilon hupsilon fixed Cx Cv centers Q hQ B hB bound
        intro state nonzero
        refine ⟨(support state nonzero).1, (support state nonzero).2.1, ?_⟩
        rcases proximity with first | second
        · exact Or.inl (first state nonzero)
        · exact Or.inr (second state nonzero)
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

end Boltzmann.Molecule.ActualIndexedPositionPairLogGain
