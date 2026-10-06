module

public import Boltzmann.Estimates.ActualFixedTopOExternalPositionNormGain

/-!
# Original O external-position-supported sharp input and its SAME own norm


Locked P9.2(1), third alternative of (9.14) and (9.15), printed75--78.
The SAME continuous compact original Q is cut by strict D. On its nonzero
support inside D, an original incident edge other than fixed TOP0 AND
its serial BOTTOM0 is within epsilon^(1-upsilon) of an arbitrary center.
The witness may depend on the state; no global edge is chosen.

This support proves EVERYWHERE event.indicator(sharpQ)=sharpQ. The
actual O external-event own-norm theorem therefore gives unselected
source L1 at every fixed TOP0, globally measurable output and the native
essential bound, using the SAME sharp input's own ambient norm.
Positive dimension, exact full-tube threshold, signed clocks, original
phase boxes, normalization, arbitrary center, free upsilon, negative Cv
and the no-sum-loss exponent (d+1)*max(0,Cv)+2 remain unchanged.

No numerical B, source law, input L1, finite-source or ambient-AE trace
premise is added. This is the continuous compact sharp-input subclass,
not an excluded-edge estimate, all (9.14) alternatives, arbitrary
physical Q, an unrestricted Delta/profile law or full P9.2/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopSupportedOExternalPositionNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Original O-legal external-position support removes the indicator
everywhere, retaining the unselected output and SAME sharp input norm. -/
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
    (hsmall : epsilon ≤ Real.exp (-(max 1
      ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal *
        (4 + (2 : ℝ) ^ d *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      ∃ edge : M.Edge,
        edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∧
        edge ≠ (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∧
        edge ≠ (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∧
        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let gain := epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 2)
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
    {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
      edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
      ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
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
  have estimate := ActualFixedTopOExternalPositionNormGain.measurable_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hO layers tau he hsmall
    upsilon hupsilon Cx Cv centers center Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, atom, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

end

end Boltzmann.Molecule.ActualFixedTopSupportedOExternalPositionNormGain
