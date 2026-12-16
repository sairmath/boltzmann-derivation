module

public import Boltzmann.Molecule.ActualMixedTerminalReadback
public import Boltzmann.Molecule.ActualMixedParameterGraphMajorant
public import Boltzmann.Estimates.ActualSelectedVelocityImage
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin

/-!
# The existing velocity image on the SAME mixed parameter graph

Fix the actual terminal-named normal family and all original-end radii
before choosing Y. Every time/partner tuple is quantified afterward. The
existing mixed graph identifies its supplied parameters with the original
state reader; actual terminal readback then gives the SAME factory F and
the SAME C reflection normal, while O supplies its full copying law.

The image and unchanged volume bound come from the existing factory, not
a new cover. Actual unselected elementary-or-empty classification and the
original end/all-edge velocity cutoffs remain explicit. No Y-support or
factory-matching premise, source-AE transfer, density cancellation, kernel
permutation, cutoff producer or arbitrary-tree coverage is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedGraphVelocityImage

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedParameterReader ActualMixedParameterCoordinates ActualMixedTerminalReadback
open ActualMixedParameterGraphMajorant ActualTerminalNamedAngularSource
open ActualTerminalAllEdgeOrigin
open scoped ENNReal BigOperators

noncomputable section

private theorem glue_restrict (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase :=
  (definition73StarFixedPhaseMeasurableEquiv d M).apply_symm_apply phase

/-- The actual factory image covers the supplied partners on the SAME
mixed graph. Normals and original radii precede Y; times, partners, original
presentations, diameter and the complete original state follow it. The two
cutoff premises are original-coordinate bounds, not selected-port bounds.
No dimension or diameter positivity is needed for this pointwise use. -/
theorem exists_parameter_image_of_readbackGraph
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection)
    (witness : IncomingWitness selection choices orientations) (full : data.IsFull) :
    let selected := selectedTerminalComponents selection
    ∀ (d : ℕ) (omega : ↥selected → HardSphere.CollisionNormal d)
      (Cv L : ℝ), 3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
      (∀ terminal : TerminalComponent tree, terminal ∉ selected →
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) →
      ∀ (X : ↥data.incidence.endEdges → ℝ), (∀ e, 1 ≤ X e) →
        let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
          (Fintype.equivFin (Fin d × ↥selected)).trans
            (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
        ∃ Y : Set (EuclideanSpace ℝ (Fin (d * selected.card))), MeasurableSet Y ∧
          volume Y ≤ ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ data.incidence.atomCount *
              L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
              ∏ e : ↥data.incidence.endEdges, X e ^ d) ∧
          ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
            (epsilon : ℝ) (time : ↥selected → ℝ) (partner : ↥selected → Velocity d)
            (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
            let theta := (terminalCoordinates selection d).symm
              (fun terminal => (time terminal, (omega terminal, partner terminal)))
            (parameterProjection selection d theta, state) ∈
              readbackGraph selection choices orientations full d epsilon presentations →
            (∀ original : ↥data.incidence.endEdges,
              ‖(state.1 original.val).2‖ ≤ X original) →
            (∀ original : data.incidence.Edge, ‖(state.1 original).2‖ ≤ L ^ Cv) →
            WithLp.toLp 2 (fun i => partner (outputName.symm i).2
              (outputName.symm i).1) ∈ Y := by
  intro selected
  obtain ⟨atom, p, side, H, F, _R, _one, _fixed, slots, _free, _injectF, _injectR,
    _disjoint, images⟩ :=
    ActualSelectedVelocityImage.exists_actual_selected_velocity_image tree selected
      (selectedTerminalComponents_pieceIsThree selection)
  intro d omega Cv L large threshold shapes X radiusOne outputName
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    images d (fun terminal => (omega terminal : Velocity d))
      (fun terminal => HardSphere.CollisionNormal.norm_coe (omega terminal))
      Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon time partner state theta graph endBound allEdgeBound
  have regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon := graph.1
  have parameterEq : parameterProjection selection d theta =
      parameterReader selection choices orientations full d epsilon state := graph.2
  have projection (terminal : ↥selected) :
      parameterCoordinates selection d (parameterProjection selection d theta)
          ((selectedAtomTerminalEquiv selection).symm terminal) =
        (time terminal, (partner terminal,
          if data.incidence.atomKind
            ((selectedAtomTerminalEquiv selection).symm terminal).val = .C then
            (omega terminal : Velocity d) else 0)) := by
    have projected := parameterCoordinates_parameterProjection selection d theta
      ((selectedAtomTerminalEquiv selection).symm terminal)
    dsimp only at projected
    rw [(selectedAtomTerminalEquiv selection).apply_symm_apply] at projected
    have named : terminalCoordinates selection d theta terminal =
        (time terminal, (omega terminal, partner terminal)) :=
      congrFun ((terminalCoordinates selection d).apply_symm_apply
        (fun terminal => (time terminal, (omega terminal, partner terminal)))) terminal
    rw [named] at projected
    exact projected
  have factory (terminal : ↥selected) := terminal_F_and_collision_of_regular
    selection choices orientations witness full terminal (atom terminal) (p terminal)
    (side terminal) (H terminal) (F terminal) (slots terminal).1 (slots terminal).2.1
    d epsilon state presentations regular
  have partnerRead (terminal : ↥selected) :
      ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal.val).1
          (F terminal).val).2 = partner terminal := by
    have actual := (factory terminal).1
    rw [← parameterEq, projection terminal] at actual
    exact actual
  have glue := glue_restrict d data.incidence state.1
  have memberY := includes presentations epsilon
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
    (by simpa only [glue] using regular)
    (by
      intro terminal kind
      have actual := (factory terminal).2.1 kind
      have originalKind : data.incidence.atomKind
          ((selectedAtomTerminalEquiv selection).symm terminal).val = .C :=
        (selectedTerminalAtom_kind selection terminal (atom terminal)).symm.trans kind
      rw [← parameterEq, projection terminal, ite_eq_left originalKind] at actual
      exact actual)
    (by
      intro terminal kind
      have copies := (factory terminal).2.2 kind
      exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies,
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies⟩)
    (by simpa only [glue] using endBound)
    (by
      intro terminal _outside edge
      rw [terminalState_phase_eq_original tree terminal edge d
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2), glue]
      exact allEdgeBound (terminalOriginalEdge tree terminal edge))
  have coordinates :
      (fun i : Fin (d * selected.card) =>
        ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2)
          (outputName.symm i).2.val).1 (F (outputName.symm i).2).val).2
            (outputName.symm i).1) =
      (fun i : Fin (d * selected.card) => partner (outputName.symm i).2
        (outputName.symm i).1) := by
    funext i
    exact congrArg (fun velocity : Velocity d => velocity (outputName.symm i).1)
      (partnerRead (outputName.symm i).2)
  have flattened := congrArg (WithLp.toLp 2) coordinates
  rw [← flattened]
  exact memberY

end

end Boltzmann.Molecule.ActualMixedGraphVelocityImage
