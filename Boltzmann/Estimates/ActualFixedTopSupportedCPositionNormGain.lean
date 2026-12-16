module

public import Boltzmann.Estimates.ActualFixedTopCPositionNormGain

/-!
# Supported original C position tests and their SAME sharp own norm


Locked Proposition 9.2(1), the fourth alternative of (9.14) and (9.15),
complete printed pages 75--78. Original continuous compact Q is cut only
by strict D. On its nonzero support inside D, all original phase boxes
hold and a DISTINCT ORIGINAL incident position pair is close. The pair
may vary with the state; no global witness or extra slot distinctness
is assumed.

This support proves EVERYWHERE that the position-event indicator of
sharpQ equals sharpQ itself. Rewriting the actual C event theorem removes
the selected indicator from the output and source L1 while retaining the
SAME sharp test's OWN native ambient norm. Dimension at least two, fixed
TOP0, the maximum-of-three-coefficients threshold with 6, free upsilon,
negative Cv and the exact exponent (d+1)*max(0,Cv)+3 are unchanged.

No source law, numerical B, L1, finite-source or ambient-AE trace premise
is supplied. This is the position-supported continuous compact sharp-input
subclass, not an O result, all alternatives of (9.14), arbitrary measurable
physical Q, a profile law, unrestricted Delta or full P9.2/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopSupportedCPositionNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Original distinct-edge C position support removes the extra indicator
pointwise, giving the unselected fixed-top output its SAME sharp own norm. -/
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
    (hsmall : epsilon ≤ Real.exp (-(max 6
      (max
        ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
            (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ))))
        (max
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
              (2 : ℝ) ^ (2 * d - 1) *
                (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ))))
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal *
            (4 + (2 : ℝ) ^ d *
              (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))))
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
        edge ≠ edge' ∧ ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, sharpQ state ∂source fixed
    let gain := epsilon ^ upsilon *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)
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
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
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
  have estimate := ActualFixedTopCPositionNormGain.measurable_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hC layers tau he hsmall
    upsilon hupsilon Cx Cv centers Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, atom, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

end

end Boltzmann.Molecule.ActualFixedTopSupportedCPositionNormGain
