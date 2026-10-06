module

public import Boltzmann.Estimates.ActualFixedTopWeakVelocityNormGain

/-!
# Supported original fixed-top velocity tests use their SAME sharp own norm


Locked Proposition9.2(1), the velocity alternative of (9.14), its
estimate (9.15), and the velocity cases (9.21), printed75--78.
The actual original fixed edge is TOP0. The continuous compact base Q
is cut only by original strict D, and its support inside D satisfies
the literal original incident-edge velocity event and all phase boxes.
C allows every distinct incident pair. O excludes both unordered serial
pairs via the existing literal legalPair predicate.

The support hypothesis proves EVERYWHERE that the extra velocity-event
indicator of sharpQ equals sharpQ itself. Rewriting the actual selected
source theorem removes that indicator from the integral and its L1
conclusion, while keeping the SAME sharp input's OWN native ambient norm.
No ambient-AE restriction, source identity, finite-source, L1, numerical
bound, fixed-speed or global choice of a weak pair is assumed.

C retains dimension at least two, the finite-union threshold and the
maximum of complete real velocity exponents plus one logarithm.
O retains positive dimension and its stronger single-relative logarithm.
All original labels, phase boxes, free upsilon, negative Cv and fixed-tau
threshold dependence are unchanged. This is the velocity-supported
continuous compact sharp-input subclass, not all alternatives of (9.14),
arbitrary measurable physical Q, unrestricted Delta or full P9.2/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopSupportedWeakVelocityNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Original C velocity support makes the selected sharp input literally
unchanged, yielding the actual unselected fixed-top output bound. -/
theorem measurable_C_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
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
    (hsmall : epsilon ≤ Real.exp (-ActualWeakVelocityUnionGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ∃ edge edge' : M.Edge,
        edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∧
        edge' ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∧
        edge ≠ edge' ∧ ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let P := max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1))
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable sharpQ (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by

  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let event := OriginalWeakVelocityEvent.event (d := d)
    (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) (epsilon ^ upsilon)
  have eventEq : event.indicator sharpQ = sharpQ := by
    funext state
    by_cases member : state ∈ event
    · exact Set.indicator_of_mem member sharpQ
    · have zero : sharpQ state = 0 := by
        by_contra nonzero
        have timeMember : state ∈ timeEvent := by
          by_contra outside
          exact nonzero (Set.indicator_of_notMem outside Q)
        have original : Q state ≠ 0 := by
          simpa only [sharpQ, Set.indicator_of_mem timeMember] using nonzero
        exact member (support state original timeMember).2
      rw [Set.indicator_of_notMem member sharpQ, zero]
  have estimate := ActualFixedTopWeakVelocityNormGain.measurable_C_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hC layers tau he hsmall
    upsilon hupsilon Cx Cv centers Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

/-- Original O-legal velocity support removes the extra indicator without
admitting either excluded serial pair or weakening the relative gain. -/
theorem measurable_O_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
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
      ((tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ∃ edge edge' : M.Edge,
        edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∧
        edge' ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∧
        ActualOCompositeWeakEvent.legalPair (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) edge edge' ∧
        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let gain := epsilon ^ upsilon * |Real.log epsilon|
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable sharpQ (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by

  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ ActualOCompositeWeakEvent.legalPair p edge edge' ∧
      ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon}
  have eventEq : event.indicator sharpQ = sharpQ := by
    funext state
    by_cases member : state ∈ event
    · exact Set.indicator_of_mem member sharpQ
    · have zero : sharpQ state = 0 := by
        by_contra nonzero
        have timeMember : state ∈ timeEvent := by
          by_contra outside
          exact nonzero (Set.indicator_of_notMem outside Q)
        have original : Q state ≠ 0 := by
          simpa only [sharpQ, Set.indicator_of_mem timeMember] using nonzero
        exact member (support state original timeMember).2
      rw [Set.indicator_of_notMem member sharpQ, zero]
  have estimate := ActualFixedTopWeakVelocityNormGain.measurable_O_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hO layers tau he hsmall
    upsilon hupsilon Cx Cv centers Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, p, atom, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

end

end Boltzmann.Molecule.ActualFixedTopSupportedWeakVelocityNormGain
