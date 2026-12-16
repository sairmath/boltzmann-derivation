module

public import Boltzmann.Estimates.Prop1217ActualTwoNativeBoundaryMass
public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.Definition73RawPresentationIndependence

/-!
# A true Two terminal kernel on its actual correlated ancestor boundary

The same actual tree supplies terminal state, integrated coordinates and
causal fixed parameters. Native presentations chosen by the Two geometry
need not equal the inherited family: genuine raw-kernel invariance and
unit Dirac evaluation prove pointwise contact transfer between them.

The independently constructed native kernel at that SAME boundary is the
Dirac at the actual terminal state on every original regular state. Under
the actual original scheduled joint measure, inserting this kernel keeps
the joint law of the ENTIRE original state and terminal state unchanged.
The test may couple all past, current, future and empty-edge coordinates.
This is an exact Two compatibility result, not a factorization of the
remaining fixed subtree or a source law for Three/Four/33A terminals.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualCutTreeRegularContact
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem contact_change_family {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, state ∈ (first atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, state ∈ (second atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have supported : ∀ᵐ output ∂(second atom).definition73RawAtomStateKernel epsilon state,
      output ∈ (second atom).definition73RegularContactStateSet epsilon :=
    (schedule.ae_definition73RawAtomStateKernel_self_support
      hpath second epsilon atom state).mono (fun _ h => h.2)
  rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomStateKernel_eq_of_presentation
      hpath (first atom) (second atom) epsilon,
    (first atom).definition73RawAtomStateKernel_eq_dirac_of_mem_regularContactStateSet
      epsilon state (regular atom)] at supported
  exact (ae_dirac_iff ((second atom).measurableSet_definition73RegularContactStateSet epsilon)).mp
    supported

private theorem terminal_factory
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            ∀ state : Definition73AllEdgeRealAssociatedVariables d target.incidence,
              (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
                source (definition73RestrictFixedPhase d target.incidence state.1) =
                  Measure.dirac state := by
  induction tree with
  | leaf data wf =>
      intro terminal shape
      obtain ⟨p, produce⟩ := q1217_actual_two_native_boundary_mass data wf terminal
        (terminalWellFormed (.leaf data wf) terminal).parentAcyclic.definition73AtomLinearization shape
      refine ⟨p, ?_⟩
      intro d hd epsilon he
      obtain ⟨source, finite, joint, mass, _bound⟩ := produce d hd epsilon he
      exact ⟨source, finite, joint, mass⟩
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal shape
      cases terminal with
      | inl value => exact ihFree value shape
      | inr value => exact ihFixed value shape

/-- The actual Two terminal kernel preserves its full coupling with the
original ancestor joint law, at the SAME causal anchored fixed tuple. -/
theorem q1217_actual_two_ancestor_compatibility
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
          let read := fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
            terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
              (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal
          let boundary := fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
            terminalFixedParameters tree d
              (definition73RestrictFixedPhase d data.incidence original.1)
              (terminalMeasurableEquiv tree d
                (definition73RestrictStarPhase d data.incidence original.1, original.2)) terminal
          ∀ originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily,
            (∀ original,
              (∀ atom, original ∈
                (originalPresentations atom).definition73RegularContactStateSet epsilon) →
              source (boundary original) = Measure.dirac (read original)) ∧
            ∀ (schedule : data.incidence.Definition73AtomLinearization)
              (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞),
              Measurable Q →
                (∫⁻ original, ∫⁻ native, Q (original, native) ∂source (boundary original)
                  ∂schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
                ∫⁻ original, Q (original, read original)
                  ∂schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon := by
  obtain ⟨p, produce⟩ := terminal_factory tree terminal shape
  refine ⟨p, ?_⟩
  intro d hd epsilon he
  obtain ⟨source, finite, joint, mass⟩ := produce d hd epsilon he
  refine ⟨source, finite, joint, ?_⟩
  intro read boundary originalPresentations
  have boundaryRead (original : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      definition73RestrictFixedPhase d (terminalData tree terminal).incidence
        (read original).1 = boundary original := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d _ _ _ edge
  have atOriginal (original : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (regular : ∀ atom, original ∈
        (originalPresentations atom).definition73RegularContactStateSet epsilon) :
      source (boundary original) = Measure.dirac (read original) := by
    have inherited := terminal_regularContact_of_allEdge tree d
      originalPresentations epsilon original regular terminal
    have native := contact_change_family
      (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
      (terminalWellFormed tree terminal).linePathWellFormed
      (terminalPresentations tree originalPresentations terminal) p epsilon (read original) inherited
    rw [← boundaryRead original]
    exact mass (read original) native
  refine ⟨atOriginal, ?_⟩
  intro schedule Q hQ
  apply lintegral_congr_ae
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wf.linePathWellFormed originalPresentations epsilon] with original regular
  rw [atOriginal original regular]
  exact lintegral_dirac' _ (hQ.comp (measurable_const.prodMk measurable_id))

end

end Boltzmann.HardSphere
