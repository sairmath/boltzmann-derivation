module

public import Boltzmann.Estimates.ActualFixedTopCExternalPositionNormGain

/-!
# Original C external-position-supported sharp input and its SAME own norm


Locked P9.2(1), third alternative of (9.14) and (9.15), printed75--78.
The SAME continuous compact original Q is cut by strict D. On its nonzero
support inside D, an original incident edge other than fixed TOP0 is
within epsilon^(1-upsilon) of an arbitrary external center. This original
edge may depend on the state; no global witness is supplied.

The support proves EVERYWHERE event.indicator(sharpQ)=sharpQ. The actual
C external-event own-norm theorem therefore yields unselected source L1
at every fixed TOP0, globally measurable output and native essential
bounds, using the SAME sharp input's own ambient norm. Exact max3
threshold, signed clocks, all phase boxes, normalization, arbitrary
center, free upsilon, negative Cv and exponent (d+1)*max(0,Cv)+3 remain.

No input L1, numerical B, source law or ambient-AE singular trace premise
is added. This is the stated continuous compact sharp-input subclass,
not O, all (9.14) alternatives, arbitrary physical Q, an unrestricted
Delta/profile identity or complete P9.2/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopSupportedCExternalPositionNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Original nonfixed-edge external-position support removes the extra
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
    (hsmall : epsilon ≤ Real.exp (-(max 3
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
        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) :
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
    {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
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
  have estimate := ActualFixedTopCExternalPositionNormGain.measurable_output_and_ambient_norm_gain
    hd schedule hpath presentations one top_shape fixed_shape hC layers tau he hsmall
    upsilon hupsilon Cx Cv centers center Q continuousQ compactQ
    (fun state nonzero times => (support state nonzero times).1)
  dsimp only at estimate
  dsimp only [event, atom, sharpQ, timeEvent] at eventEq
  simpa only [eventEq] using estimate

end

end Boltzmann.Molecule.ActualFixedTopSupportedCExternalPositionNormGain
