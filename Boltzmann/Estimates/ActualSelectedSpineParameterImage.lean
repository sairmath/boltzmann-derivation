module

public import Boltzmann.Estimates.ActualSelectedSpineVelocityImage
public import Boltzmann.Molecule.ActualSelectedTerminalPartnerReadback
public import Boltzmann.Molecule.ActualSelectedSpineGraphMajorant

/-!
# The actual selected parameter partners lie in the SAME factory image

Choose the actual selected-terminal factory geometry ONCE. After fixing
the normal family and original radii/cutoff constants, retain its SAME
measurable Y and unchanged volume bound. That Y then covers EVERY angular
time/partner tuple whose observation lies in the EXISTING readbackGraph
and satisfies the ORIGINAL end and all-edge velocity cutoffs.

Pointwise finite F readback and graph parameter equality identify the two
flattened vectors. There is no Y-support premise, new graph, source-AE
transfer, new deweighting, product-volume theorem or general-C extension.
In particular Y is not allowed to depend on theta's times or velocities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineParameterImage

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNativeFreeSpine
open ActualSelectedFreeSpineAngular ActualSelectedSpineParameterReader
open ActualSelectedSpineTerminalMap ActualSelectedParameterCoordinates
open ActualSelectedSpineVelocityImage ActualSelectedTerminalPartnerReadback
open ActualSelectedSpineGraphMajorant ActualCutTreeRegularContact
open scoped ENNReal BigOperators

noncomputable section

private theorem glue_restrict (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase :=
  (definition73StarFixedPhaseMeasurableEquiv d M).apply_symm_apply phase

/-- Fixed normal angles precede Y, while ALL time/partner tuples are
quantified afterward. Original bounds, constants, radius product and actual
unselected elementary-or-empty classification are exactly those of the
existing selected velocity-image factory. The existing graph's regularity
and parameter equality supply finite F readback pointwise. -/
theorem exists_parameter_image_of_readbackGraph
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (orientations : Orientations mask)
    (witness : IncomingWitness mask choices orientations) :
    let selected := selectedTerminalComponents mask
    ∀ (d : ℕ) (omega : ↥selected → Velocity d), (∀ t, ‖omega t‖ = 1) →
      ∀ (Cv L : ℝ), 3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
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
              (epsilon : ℝ) (theta : Angles mask d) (b : ℝ≥0∞)
              (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
              (parameterProjection mask d theta, (b, state)) ∈
                readbackGraph mask orientations d presentations epsilon →
              (∀ original : ↥data.incidence.endEdges,
                ‖(state.1 original.val).2‖ ≤ X original) →
              (∀ original : data.incidence.Edge, ‖(state.1 original).2‖ ≤ L ^ Cv) →
              WithLp.toLp 2 (fun i =>
                (parameterCoordinates mask d (parameterProjection mask d theta)
                  ((selectedAtomTerminalEquiv mask).symm (outputName.symm i).2)).2
                    (outputName.symm i).1) ∈ Y := by
  intro selected
  obtain ⟨atom, p, side, H, F, R, _one, _fixed, slots, _free, _injectF, _injectR,
    _disjoint, images⟩ := exists_actual_selected_spine_velocity_image mask
  intro d omega unit Cv L large threshold shapes X radiusOne outputName
  obtain ⟨Y, measurableY, volumeY, includes⟩ :=
    images d omega unit Cv L large threshold shapes X radiusOne
  refine ⟨Y, measurableY, volumeY, ?_⟩
  intro presentations epsilon theta b state graph endBound allEdgeBound
  have regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon := graph.1
  have parameterEq : parameterProjection mask d theta =
      parameterReader mask orientations d state := graph.2.1
  have glue := glue_restrict d data.incidence state.1
  have memberY := includes presentations epsilon
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
    (by simpa only [glue] using regular)
    (by simpa only [glue] using endBound)
    (by simpa only [glue] using allEdgeBound)
  have read (t : ↥selected) :
      ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) t.val).1
          (F t).val).2 =
        (parameterCoordinates mask d (parameterProjection mask d theta)
          ((selectedAtomTerminalEquiv mask).symm t)).2 := by
    have actual := terminal_F_eq_parameterCoordinates_of_regular mask choices orientations witness
      atom p side H F (fun t => ⟨(slots t).1, (slots t).2.1⟩)
      d epsilon state presentations regular t
    rw [← parameterEq] at actual
    exact actual
  have coordinates :
      (fun i : Fin (d * selected.card) =>
        ((terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
          (definition73RestrictStarPhase d data.incidence state.1, state.2)
          (outputName.symm i).2.val).1 (F (outputName.symm i).2).val).2
            (outputName.symm i).1) =
      (fun i : Fin (d * selected.card) =>
        (parameterCoordinates mask d (parameterProjection mask d theta)
          ((selectedAtomTerminalEquiv mask).symm (outputName.symm i).2)).2
            (outputName.symm i).1) := by
    funext i
    exact congrArg (fun velocity : Velocity d => velocity (outputName.symm i).1)
      (read (outputName.symm i).2)
  have flattened := congrArg (WithLp.toLp 2) coordinates
  rw [← flattened]
  exact memberY

end

end Boltzmann.Molecule.ActualSelectedSpineParameterImage
