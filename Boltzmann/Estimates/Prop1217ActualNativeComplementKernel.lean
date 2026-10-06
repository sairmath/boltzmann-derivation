module

public import Boltzmann.Estimates.Prop1217ActualThreeKernelSource
public import Boltzmann.Molecule.Definition818ActualTerminalPrefixBoundary

/-!
# Genuine correlated complement kernel with the current terminal removed

The actual original rest is pushed to original fixed coordinates and ALL
other terminal integrated coordinates. The current terminal's input is
absent; future and empty terminals remain. The literal strict-prefix
boundary reader is measurable and, in each genuine native fiber, recovers
that native state's fixed tuple from the complement alone.

The kernel is constructed from the real rest source and is S-finite. Its
test formula is exact, with unchanged mass. No independent fixed-tail law
or replacement of original fixed parameters is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualTerminalPrefixBoundary
open ActualTerminalAtomPartition ActualCutTreeRegularContact BackwardPrefixSuccessor
open FixedTopLiveLineSurface RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual rest has a constructed complement kernel with the current
terminal REMOVED. Its SAME native boundary is recovered from the literal
earlier terminal inputs inside every genuine native fiber. -/
theorem q1217_actual_native_complement_kernel
    {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (nativeP : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (direct : Direct (terminalPresentations tree chosen terminal atom) (nativeP atom))
    {epsilon : ℝ} (he : 0 < epsilon) :
    let Native := Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence
    let Context := Definition73FixedPhaseConfiguration d data.incidence ×
      ((other : {part : TerminalComponent tree // part ≠ terminal}) →
        Definition73RealAssociatedVariables d (terminalData tree other.val).incidence)
    let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
    let owners := actualBottomOwnerPair schedule chosen index
    let Rest := Spectators d owners.2 owners.1
    let erase := fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (definition73RestrictFixedPhase d data.incidence original.1,
        fun other : {part : TerminalComponent tree // part ≠ terminal} =>
          terminalMeasurableEquiv tree d
            (definition73RestrictStarPhase d data.incidence original.1, original.2) other.val)
    let boundary := fun context : Context =>
      terminalPrefixFixedParameters tree d terminal context.1
        (fun earlier => context.2 ⟨earlier.val,
          fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩)
    ∃ _measurableErase : Measurable erase, ∃ _measurableBoundary : Measurable boundary,
      let complement := (q1217ActualNativeRestKernel
        tree schedule terminal atom chosen nativeP epsilon).map erase
      IsSFiniteKernel complement ∧
      (∀ point : Rest × Native,
        complement point = (q1217ActualNativeRestKernel tree schedule terminal atom chosen nativeP
          epsilon point).map erase) ∧
      (∀ (spectators : Rest) (native : Native),
        (∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon) →
          ∀ᵐ context ∂complement (spectators, native),
            boundary context = definition73RestrictFixedPhase d
              (terminalData tree terminal).incidence native.1) ∧
      ∀ (Q : Context × Native → ℝ≥0∞), Measurable Q →
        ∀ (spectators : Rest) (native : Native),
          (∫⁻ context, Q (context, native) ∂complement (spectators, native)) =
            ∫⁻ original, Q (erase original, native) ∂q1217ActualNativeRestKernel
              tree schedule terminal atom chosen nativeP epsilon (spectators, native) := by
  intro Native Context index owners Rest erase boundary
  have hinput : Measurable
      (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        (definition73RestrictStarPhase d data.incidence original.1, original.2)) :=
    ((measurable_definition73RestrictStarPhase d data.incidence).comp measurable_fst).prodMk
      measurable_snd
  have hinputs := (terminalMeasurableEquiv tree d).measurable.comp hinput
  have hfixed : Measurable
      (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        definition73RestrictFixedPhase d data.incidence original.1) :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have herase : Measurable erase := by
    refine hfixed.prodMk ?_
    apply measurable_pi_lambda
    intro other
    exact (measurable_pi_apply other.val).comp hinputs
  have hpast : Measurable (fun context : Context =>
      fun earlier : {part : TerminalComponent tree //
          terminalEquivFin tree part < terminalEquivFin tree terminal} =>
        context.2 ⟨earlier.val,
          fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩) := by
    apply measurable_pi_lambda
    intro earlier
    exact (measurable_pi_apply (⟨earlier.val,
      fun equal => (ne_of_lt earlier.property) (congrArg (terminalEquivFin tree) equal)⟩ :
      {part : TerminalComponent tree // part ≠ terminal})).comp measurable_snd
  have hboundary : Measurable boundary :=
    (measurable_terminalPrefixFixedParameters tree d terminal).comp
      (measurable_fst.prodMk hpast)
  have boundaryOriginal (original : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      boundary (erase original) = terminalFixedParameters tree d
        (definition73RestrictFixedPhase d data.incidence original.1)
        (terminalMeasurableEquiv tree d
          (definition73RestrictStarPhase d data.incidence original.1, original.2)) terminal :=
    terminalPrefixFixedParameters_restrict tree d terminal _ _
  have readFixed (original : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      definition73RestrictFixedPhase d (terminalData tree terminal).incidence
        (terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
          (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal).1 =
        boundary (erase original) := by
    rw [boundaryOriginal]
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d _ _ _ edge
  letI := q1217_actual_native_rest_kernel_sfinite (d := d)
    tree schedule terminal atom chosen nativeP epsilon
  refine ⟨herase, hboundary, ?_⟩
  intro complement
  refine ⟨by dsimp only [complement]; infer_instance, ?_, ?_, ?_⟩
  · intro point
    exact Kernel.map_apply _ herase point
  · intro spectators native contact
    rw [Kernel.map_apply _ herase]
    apply (ae_map_iff herase.aemeasurable
      (measurableSet_eq_fun hboundary measurable_const)).mpr
    filter_upwards [q1217_actual_native_rest_kernel_support tree schedule terminal atom chosen
      nativeP one direct he spectators native contact] with original facts
    have fixedEq := congrArg (fun state : Native =>
      definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1) facts.2
    exact (readFixed original).symm.trans fixedEq
  · intro Q hQ spectators native
    have htest : Measurable (fun context : Context => Q (context, native)) :=
      hQ.comp (measurable_id.prodMk measurable_const)
    rw [Kernel.map_apply _ herase, lintegral_map htest herase]

end

end Boltzmann.HardSphere
