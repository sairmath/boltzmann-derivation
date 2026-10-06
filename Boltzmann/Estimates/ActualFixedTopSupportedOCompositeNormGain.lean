module

public import Boltzmann.Estimates.ActualFixedTopOCompositeSharpAmbientNormGain

/-!
# Literal O-composite support and the SAME sharp input norm


Locked Proposition9.2(1), (9.14)--(9.15), printed75--78. The original
continuous compact base Q is cut by strict D. Its support inside D lies
in the ORIGINAL fixed-TOP0 O composite event, with a state-dependent
alternative and original incident-edge witnesses. Both pair alternatives
exclude the two unordered serial pairs; the external alternative excludes
TOP0 AND BOTTOM0. This proves EVERYWHERE that the extra event indicator
fixes the SAME sharp test, without restricting any ambient AE identity.

The actual O-composite own-norm consumer then derives unselected source
L1 at EVERY fixed tuple, globally measurable normalized output and its
native essential bound by that unselected sharp test's OWN ambient norm.
Positive dimension, the existing max10 dimension/tau threshold, free
upsilon, signed clocks, original boxes, arbitrary centers and the complete
REAL exponent maximum (including negative Cv) are unchanged.

No numerical B, supplied L1, source law or finite-source premise is added.
This is the continuous compact sharp-input subclass, not an excluded O
serial pair, arbitrary physical Q, unrestricted Delta/profile identity
or complete Proposition9.2/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopSupportedOCompositeNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Original four-alternative O-legal support removes the extra
indicator everywhere, keeping the unselected output and SAME sharp norm. -/
theorem measurable_output_and_ambient_norm_gain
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
    (hsmall : epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau))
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
        (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧
          ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
        (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
        (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧
          ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)))) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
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
      (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧
        ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
      (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
        edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
      (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧
        ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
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
  have estimate := ActualFixedTopOCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hO layers tau he hsmall
    upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, atom, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

end

end Boltzmann.Molecule.ActualFixedTopSupportedOCompositeNormGain
