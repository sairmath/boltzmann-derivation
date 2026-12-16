module

public import Boltzmann.Estimates.ActualOneFixedTopExternalPositionLogGain
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.OriginalWeakVelocityEvent

/-!
# Literal O external-position event on the actual fixed-TOP0 source


Locked arXiv:2408.07818v3, Proposition9.2(1), the third alternative of
(9.14), (9.15), and the position proof on printed pages 75--78.
An original incident edge near the arbitrary external center is allowed
to depend on the state. Original TOP0 and its serial BOTTOM0 are excluded
exactly; the remaining possible witnesses are BOTTOM1 and TOP1.

The actual retained-fixed-top contact law gives literal equality of
incoming and outgoing O phase pairs at EACH supplied fixed tuple.
Projecting the second POSITION makes the two legal proximity conditions
identical on that source. Top-slot injectivity and the original top-end
incidence law prove that TOP1 is a legal witness without any supplied
slot-distinctness premise. Four-slot coverage gives the converse. Thus
the original event indicator times the SAME Q equals the TOP1-near
indicator times Q source-AE, not merely an upper bound by two pieces.

The compiled actual TOP1 external-position logarithmic estimate supplies
source L1 and its coefficient-one full-tube bound with no finite-sum loss.
Original strict D, all original phase boxes, signed clocks, native measures,
fixed labels and associated epsilon normalization are unchanged. Dimension
d>0, free 0<upsilon<1/2, arbitrary center and real Cv (including negative Cv)
retain the exact dimension/tau-only threshold and exponent.

No extra near-support, source/readback identity, source-finiteness, input
L1, ambient-AE trace or numerical coefficient premise is added. No excluded
BOTTOM0 estimate, own-norm endpoint, other alternative, full Proposition9.2
or Section6 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopOExternalPositionEventGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The literal O-legal original external-position existential is exactly
the TOP1 proximity event on every actual fixed-top source, with no sum loss. -/
theorem integrable_and_abs_normalizedIntegral_le_O_external_position_event_log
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
    (center : Position d)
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
      {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge ≠ p.topEdgeAtSlot 0 ∧ edge ≠ p.bottomEdgeAtSlot 0 ∧
        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
    let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Integrable (E.indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, E.indicator Q state ∂source| ≤ epsilon ^ upsilon * B *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  have kindO : M.atomKind atom = .O := hO
  let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
  let weak : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge ≠ p.topEdgeAtSlot 0 ∧ edge ≠ p.bottomEdgeAtSlot 0 ∧
      ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
  let selected := weak.indicator Q
  let target : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (p.topEdgeAtSlot 1)).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
  let cutoff := target.indicator Q
  have measurableTarget : MeasurableSet target := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have measurableCutoff : Measurable cutoff := hQ.indicator measurableTarget
  have topIncidence : M.EdgeAtAtomOnSide atom .top (p.topEdgeAtSlot 1) :=
    p.topEdgeAtSlot_incidence 1
  have incident : p.topEdgeAtSlot 1 ∈ M.edgesAtAtom atom :=
    M.mem_edgesAtAtom_of_edgeAtAtomOnSide topIncidence
  have notTop : p.topEdgeAtSlot 1 ≠ p.topEdgeAtSlot 0 := by
    intro same
    have sameSlot : (1 : Fin 2) = 0 := p.topEdgeAtSlot_injective hpath same
    norm_num at sameSlot
  have topEnd : M.IsTopEnd (p.topEdgeAtSlot 1) :=
    (top_shape _).mpr (Or.inr rfl)
  have nonempty : M.edgeForm (p.topEdgeAtSlot 1) ≠ .emptyEnd := by
    intro empty
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .top topIncidence
  have notBottom : p.topEdgeAtSlot 1 ≠ p.bottomEdgeAtSlot 0 := by
    intro same
    have bottomIncidence : M.EdgeAtAtomOnSide atom .bottom (p.topEdgeAtSlot 1) :=
      same.symm ▸ p.bottomEdgeAtSlot_incidence 0
    exact hpath.not_edgeAtAtomOnSide_bottom_of_topEnd topEnd nonempty atom bottomIncidence
  have sourceEqual : cutoff =ᵐ[source] selected := by
    filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
      schedule hpath presentations he fixed] with state regular
    have output : (presentations atom).outgoingPhasePair state.1 =
        (presentations atom).incomingPhasePair state.1 := by
      simpa only [kindO, definition73SerialOutput] using (regular atom).2.2
    have secondPosition :
        (state.1 (p.topEdgeAtSlot 1)).1 = (state.1 (p.bottomEdgeAtSlot 1)).1 :=
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.1) output
    have sameEvent : state ∈ weak ↔ state ∈ target := by
      constructor
      · rintro ⟨edge, atAtom, excludedTop, excludedBottom, near⟩
        rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge atAtom with
          rfl | rfl | rfl | rfl
        · exact False.elim (excludedBottom rfl)
        · change ‖(state.1 (p.topEdgeAtSlot 1)).1 - center‖ ≤ epsilon ^ (1 - upsilon)
          rw [secondPosition]
          exact near
        · exact False.elim (excludedTop rfl)
        · exact near
      · intro near
        exact ⟨p.topEdgeAtSlot 1, incident, notTop, notBottom, near⟩
    change target.indicator Q state = weak.indicator Q state
    by_cases member : state ∈ target
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem (sameEvent.mpr member)]
    · have outside : state ∉ weak := fun memberWeak => member (sameEvent.mp memberWeak)
      rw [Set.indicator_of_notMem member, Set.indicator_of_notMem outside]
  have cutoffBound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |cutoff state| ≤ B := by
    by_cases member : state ∈ target
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simpa only [cutoff, Set.indicator_of_notMem member, abs_zero] using hB
  have cutoffSupport (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ‖(state.1 (p.topEdgeAtSlot 1)).1 - center‖ ≤ epsilon ^ (1 - upsilon) := by
    have member : state ∈ target := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [cutoff, Set.indicator_of_mem member] using nonzero
    exact ⟨(support state original).1, (support state original).2, member⟩
  have low :=
    ActualOneFixedTopExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_top_position_log
      hd schedule hpath presentations one top_shape fixed_shape layers tau he hsmall
      upsilon hupsilon fixed Cx Cv centers center cutoff measurableCutoff B hB
      cutoffBound cutoffSupport
  have sameIntegral : (∫ state, cutoff state ∂source) =
      ∫ state, selected state ∂source := integral_congr_ae sourceEqual
  refine ⟨low.1.congr sourceEqual, ?_⟩
  change |definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, selected state ∂source| ≤ _
  rw [← sameIntegral]
  exact low.2

end

end Boltzmann.Molecule.ActualFixedTopOExternalPositionEventGain
