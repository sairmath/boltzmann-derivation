module

public import Boltzmann.Estimates.ActualCompositeSharpAmbientNormGain

/-!
# The original supported test in the one-C-atom estimate


Locked Proposition9.2(1)/(9.14)--(9.15), printed77--78. If the original
continuous compact test already obeys the full time domain, all phase
boxes and the literal composite-event support, both indicators in the
proved sharp-test bound are exactly redundant EVERYWHERE. The output
therefore integrates the original Q itself and the right side uses its
OWN ambient essential norm, with no replacement test or bound constant.
This remains the continuous compact subclass and actual retained-bottom
regular source, not an arbitrary measurable trace or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCompositeSupportedAmbientNormGain

open MeasureTheory RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Literal original support makes the two proved indicator restrictions
identities, so the gain controls the actual integral of Q itself. -/
theorem measurable_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (tstar : ℝ) (center : Position d) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      state ∈ ActualCompositeWeakEvent.event
        (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
        (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) tstar center) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, Q state ∂source fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
        (((d : ℝ) + 1) * max 0 Cv + 2))
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp Q ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable Q (source fixed) ∧
        |output fixed| ≤ gain * lpNorm Q ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedBottomPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm Q ∞ rawAmbient := by
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let event := ActualCompositeWeakEvent.event p
    (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) tstar center
  have sharpEq : timeEvent.indicator Q = Q := by
    funext state
    by_cases member : state ∈ timeEvent
    · exact Set.indicator_of_mem member Q
    · have zero : Q state = 0 := by
        by_contra nonzero
        exact member (support state nonzero).1
      rw [Set.indicator_of_notMem member Q, zero]
  have eventEq : event.indicator Q = Q := by
    funext state
    by_cases member : state ∈ event
    · exact Set.indicator_of_mem member Q
    · have zero : Q state = 0 := by
        by_contra nonzero
        exact member (support state nonzero).2.2
      rw [Set.indicator_of_notMem member Q, zero]
  have gain := ActualCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
    hd schedule hpath presentations one bottom_shape fixed_shape hC layers tau he hsmall
    upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ
    (fun state nonzero _ => (support state nonzero).2.1)
  dsimp only at gain
  change timeEvent.indicator Q = Q at sharpEq
  dsimp only [timeEvent] at sharpEq
  dsimp only [event, p] at eventEq
  simpa only [sharpEq, eventEq] using gain

end

end Boltzmann.Molecule.ActualCompositeSupportedAmbientNormGain
