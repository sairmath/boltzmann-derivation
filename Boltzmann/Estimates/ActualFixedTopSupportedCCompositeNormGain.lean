module

public import Boltzmann.Estimates.ActualFixedTopCCompositeSharpAmbientNormGain

/-!
# All-four-alternative C support and the SAME sharp input norm


Locked Proposition9.2(1), (9.14)--(9.15), printed75--78. The original
continuous compact base Q is cut by strict D. Its support inside D
satisfies the ORIGINAL fixed-TOP0 four-alternative C event, with a
state-dependent choice of alternative or incident edges. This proves
EVERYWHERE that the extra event indicator fixes that same sharp input.

The actual fixed-TOP0 composite own-norm theorem then derives unselected
source L1 at EVERY fixed tuple, globally measurable normalized output
and the native essential bound by the SAME sharp input's ambient norm.
The original source, signed clocks, labels, phase boxes, arbitrary time
and position centers, free upsilon and complete REAL exponent maximum
remain. The existing dimension/tau max11 threshold is unchanged.

No numerical B, supplied L1, source law, finite source or ambient-AE
singular trace is assumed. This is the continuous compact sharp-input
subclass, not an O theorem, arbitrary physical Q, unrestricted Delta,
profile identity or complete Proposition9.2/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopSupportedCCompositeNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Original four-alternative C support removes the extra
indicator everywhere, keeping the unselected output and SAME sharp norm. -/
theorem measurable_output_and_ambient_norm_gain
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
    (hsmall : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (tstar : ℝ) (center : Position d) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      (let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
       |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
        state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
        (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
        (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)))) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
        (((d : ℝ) + 1) * max 0 Cv + 3))
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable sharpQ (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
      state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
      (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
      (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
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
  have estimate := ActualFixedTopCCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hC layers tau he hsmall
    upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, atom, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

end

end Boltzmann.Molecule.ActualFixedTopSupportedCCompositeNormGain
