module

public import Boltzmann.Estimates.Prop1217ActualTwoAncestorCompatibility
public import Boltzmann.Molecule.Definition818ActualTerminalPrefixBoundary

/-!
# Remove an actual Two terminal and reconstruct its exact joint source

The outer marginal retains the original fixed tuple and every OTHER
literal terminal input, including future and empty components. The Two
terminal's own input is absent. Its native boundary is read only from
the genuine strictly earlier subtype inside that complement, using the
existing causal prefix reader and the SAME actual tree.

The original joint law of this complement and the complete Two state is
exactly the complementary marginal followed by the independently built
native Two kernel. No original-state coordinate remains in the context
to supply the omitted Two input. Every measurable joint observable is
retained; no independence or normalization of the complementary marginal
is asserted. Its identification with other native child laws remains open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualCutTreeRegularContact
open ActualTerminalPrefixBoundary
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual ancestor joint law disintegrates along a Two terminal's
native kernel over the literal marginal with that terminal removed. -/
theorem q1217_actual_two_complement_disintegration
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let nativeSchedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂nativeSchedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          let Context := Definition73FixedPhaseConfiguration d data.incidence ×
            ((other : {part : TerminalComponent tree // part ≠ terminal}) →
              Definition73RealAssociatedVariables d (terminalData tree other.val).incidence)
          let erase := fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
            (definition73RestrictFixedPhase d data.incidence original.1,
              fun other : {part : TerminalComponent tree // part ≠ terminal} =>
                terminalMeasurableEquiv tree d
                  (definition73RestrictStarPhase d data.incidence original.1, original.2) other.val)
          let boundary := fun context : Context =>
            terminalPrefixFixedParameters tree d terminal context.1
              (fun earlier => context.2 ⟨earlier.val,
                fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩)
          let read := fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
            terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
              (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal
          ∃ measurableBoundary : Measurable boundary,
            ∀ (schedule : data.incidence.Definition73AtomLinearization)
              (originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily),
              let joint := schedule.definition73ScheduledRegularJointMeasure (d := d)
                originalPresentations epsilon
              joint.map (fun original => (erase original, read original)) =
                joint.map erase ⊗ₘ source.comap boundary measurableBoundary := by
  obtain ⟨p, produce⟩ := q1217_actual_two_ancestor_compatibility tree terminal shape
  refine ⟨p, ?_⟩
  intro d hd epsilon he
  obtain ⟨source, finite, joint, compatibility⟩ := produce d hd epsilon he
  refine ⟨source, finite, joint, ?_⟩
  intro Context erase boundary read
  letI : IsSFiniteKernel source := finite
  have measurableOriginalInput : Measurable
      (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        (definition73RestrictStarPhase d data.incidence original.1, original.2)) :=
    ((measurable_definition73RestrictStarPhase d data.incidence).comp measurable_fst).prodMk
      measurable_snd
  have measurableInputs : Measurable
      (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        terminalMeasurableEquiv tree d
          (definition73RestrictStarPhase d data.incidence original.1, original.2)) :=
    (terminalMeasurableEquiv tree d).measurable.comp measurableOriginalInput
  have measurableFixed : Measurable
      (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        definition73RestrictFixedPhase d data.incidence original.1) :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have measurableErase : Measurable erase := by
    refine measurableFixed.prodMk ?_
    apply measurable_pi_lambda
    intro other
    exact (measurable_pi_apply other.val).comp measurableInputs
  have measurablePast : Measurable (fun context : Context =>
      fun earlier : {part : TerminalComponent tree //
          terminalEquivFin tree part < terminalEquivFin tree terminal} =>
        context.2 ⟨earlier.val,
          fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩) := by
    apply measurable_pi_lambda
    intro earlier
    exact (measurable_pi_apply (⟨earlier.val,
      fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩ :
      {part : TerminalComponent tree // part ≠ terminal})).comp measurable_snd
  have measurableBoundary : Measurable boundary :=
    (measurable_terminalPrefixFixedParameters tree d terminal).comp
      (measurable_fst.prodMk measurablePast)
  have boundaryOriginal (original : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      boundary (erase original) =
        terminalFixedParameters tree d
          (definition73RestrictFixedPhase d data.incidence original.1)
          (terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2)) terminal :=
    terminalPrefixFixedParameters_restrict tree d terminal _ _
  have measurableCurrent : Measurable
      (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        terminalMeasurableEquiv tree d
          (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal) :=
    (measurable_pi_apply terminal).comp measurableInputs
  have readFormula (original : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      read original =
        (definition73GlueFixedPhase d (terminalData tree terminal).incidence
          (boundary (erase original))
          (terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal).1,
          (terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal).2) := by
    rw [boundaryOriginal]
    rfl
  have measurableRead : Measurable read := by
    have formula : read = fun original =>
        (definition73GlueFixedPhase d (terminalData tree terminal).incidence
          (boundary (erase original))
          (terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal).1,
          (terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal).2) :=
      funext readFormula
    rw [formula]
    exact ((definition73StarFixedPhaseMeasurableEquiv d (terminalData tree terminal).incidence).measurable.comp
      (measurableCurrent.fst.prodMk (measurableBoundary.comp measurableErase))).prodMk
        measurableCurrent.snd
  refine ⟨measurableBoundary, ?_⟩
  intro schedule originalPresentations jointSource
  letI := schedule.sFinite_definition73ScheduledRegularJointMeasure (d := d)
    originalPresentations epsilon
  let kernel := source.comap boundary measurableBoundary
  have measurableGraph := measurableErase.prodMk measurableRead
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have innerMeasurable : Measurable (fun context : Context =>
      ∫⁻ native, Q (context, native) ∂kernel context) := hQ.lintegral_kernel_prod_right'
  rw [lintegral_map hQ measurableGraph, Measure.lintegral_compProd hQ,
    lintegral_map innerMeasurable measurableErase]
  apply lintegral_congr_ae
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wf.linePathWellFormed originalPresentations epsilon] with original regular
  have mass := (compatibility originalPresentations).1 original regular
  rw [Kernel.comap_apply, boundaryOriginal, mass]
  exact (lintegral_dirac' _ (hQ.comp (measurable_const.prodMk measurable_id))).symm

end

end Boltzmann.HardSphere
