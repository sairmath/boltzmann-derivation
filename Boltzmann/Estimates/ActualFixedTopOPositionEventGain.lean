module

public import Boltzmann.Estimates.ActualOneFixedTopTopPositionPairLogGain
public import Boltzmann.Molecule.ActualFixedTopPositionPairSupport
public import Boltzmann.Molecule.ActualOCompositeWeakEvent

/-!
# Literal O-legal position-event gain on the actual fixed-top source


Locked Proposition9.2(1)/(9.14)--(9.15), complete printed75--78.
The original position witness may vary with the state. Both unordered
serial pairs are excluded exactly as in the paper. Actual O POSITION
identities identify all four legal coordinate gaps with the top gap
at EVERY fixed tuple. A measurable top-pair cutoff equals the SAME
selected Q on that source; the actual top-position log estimate derives
L1 and the unchanged coefficient-one bound without finite-sum loss.

Original TOP0, strict D, all original phase boxes, signed clocks,
normalization and native source are retained. Dimension d>0, free
0<upsilon<1/2, negative real Cv and the fixed-d/tau threshold remain.
No pair is chosen globally, no ambient-AE trace is used, and no source
law, readback equality, finite mass or input-L1 premise is supplied.
No own-norm, other alternative, unrestricted Delta, full P9.2 or
Section6 conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopOPositionEventGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

private theorem legal_position_pair_implies_four
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (r : ℝ)
    (member : ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ r) :
    ‖(state.1 (p.bottomEdgeAtSlot 0)).1 - (state.1 (p.bottomEdgeAtSlot 1)).1‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 0)).1 - (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ r ∨
    ‖(state.1 (p.bottomEdgeAtSlot 1)).1 - (state.1 (p.topEdgeAtSlot 0)).1‖ ≤ r ∨
    ‖(state.1 (p.topEdgeAtSlot 0)).1 - (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ r := by
  classical
  obtain ⟨edge, edge', incident, incident', legal, near⟩ := member
  obtain ⟨different, nonserial0, nonserial1⟩ := legal
  rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
    rfl | rfl | rfl | rfl <;>
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge' incident' with
      rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (different rfl)
    | exact False.elim (nonserial0 rfl)
    | exact False.elim (nonserial1 rfl)
    | exact False.elim (nonserial0 (Finset.pair_comm _ _))
    | exact False.elim (nonserial1 (Finset.pair_comm _ _))
    | exact Or.inl near
    | exact Or.inr (Or.inl near)
    | exact Or.inr (Or.inr (Or.inl near))
    | exact Or.inr (Or.inr (Or.inr near))
    | exact Or.inl ((norm_sub_rev _ _).le.trans near)
    | exact Or.inr (Or.inl ((norm_sub_rev _ _).le.trans near))
    | exact Or.inr (Or.inr (Or.inl ((norm_sub_rev _ _).le.trans near)))
    | exact Or.inr (Or.inr (Or.inr ((norm_sub_rev _ _).le.trans near)))

/-- Every original O-legal close position pair is controlled by the top pair
on the actual source, with no finite-sum loss or excluded serial pair. -/
theorem integrable_and_abs_normalizedIntegral_le_O_weak_position_event_log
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let p := presentations atom
    let E : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
    let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Integrable (E.indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, E.indicator Q state ∂source| ≤ epsilon ^ upsilon * B *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
  let weak : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
  let selected := weak.indicator Q
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (p.topEdgeAtSlot 0)).1 -
      (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ epsilon ^ (1 - upsilon)}
  let cutoff := target.indicator selected
  have measurableWeak : MeasurableSet weak := by
    simp only [weak, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).1 - (state.1 edge').1‖) from by fun_prop)
            measurable_const)))
  have measurableTarget : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurableSelected : Measurable selected := hQ.indicator measurableWeak
  have measurableCutoff : Measurable cutoff := measurableSelected.indicator measurableTarget
  have selectedBound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |selected state| ≤ B := by
    by_cases member : state ∈ weak
    · simpa only [selected, Set.indicator_of_mem member] using bound state
    · simpa only [selected, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoffBound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using selectedBound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have sourceEqual : cutoff =ᵐ[source] selected := by
    filter_upwards [ActualFixedTopPositionPairSupport.retainedFixedTopKernel_ae_O_nonserial_position_pairs
      schedule hpath presentations he fixed atom hO] with state same
    by_cases zero : selected state = 0
    · simp [cutoff, Set.indicator_apply, zero]
    · have weakMember : state ∈ weak := by
        by_contra outside
        exact zero (Set.indicator_of_notMem outside Q)
      have member : state ∈ target := by
        rcases legal_position_pair_implies_four p state (epsilon ^ (1 - upsilon)) weakMember with
          bottom | firstCross | secondCross | top
        · exact same.2.2.symm.trans_le bottom
        · exact same.2.1.symm.trans_le ((norm_sub_rev _ _).le.trans firstCross)
        · exact same.1.symm.trans_le ((norm_sub_rev _ _).le.trans secondCross)
        · exact top
      exact Set.indicator_of_mem member selected
  have cutoffSupport (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 (p.topEdgeAtSlot 0)).1 -
        (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ epsilon ^ (1 - upsilon) := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside selected)
    have selectedNonzero : selected state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    have weakMember : state ∈ weak := by
      by_contra outside
      exact selectedNonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [selected, Set.indicator_of_mem weakMember] using selectedNonzero
    exact ⟨(support state original).1, (support state original).2, member⟩
  have low := ActualOneFixedTopTopPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_top_position_pair_log
    hd schedule hpath presentations one top_shape fixed_shape layers tau he hsmall
    upsilon hupsilon fixed Cx Cv centers cutoff measurableCutoff B hB cutoffBound cutoffSupport
  have sameIntegral : (∫ state, cutoff state ∂source) =
      ∫ state, selected state ∂source := integral_congr_ae sourceEqual
  refine ⟨low.1.congr sourceEqual, ?_⟩
  change |definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, selected state ∂source| ≤ _
  rw [← sameIntegral]
  exact low.2

end

end Boltzmann.Molecule.ActualFixedTopOPositionEventGain
