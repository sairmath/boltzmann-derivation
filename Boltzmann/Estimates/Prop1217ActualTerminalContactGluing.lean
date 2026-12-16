module

public import Boltzmann.Estimates.Prop1217ActualNativeContactGluing

/-!
# Reassemble actual terminal contacts in the original molecule

The same actual terminal coordinate chart and causal fixed parameters
are used in both directions. One-cut contact gluing handles a mixed C/O
node; complete component covariance handles every leaf, including empty
components. Thus terminal contacts suffice to recover original contacts,
without adding an affected-diagonal premise at any recursive node.
This is pointwise compatibility, not native source normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualCutTreeRegularContact
open ActualComponentProfileDensity ActualComponentCarrierPartition
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral GeneralCutFreeFixedParameters
open RawIncidence.OvSegment.GeneralCutOriginalFactors

noncomputable section

/-- Genuine terminal contact is equivalent to genuine original contact
at the existing causal boundary, for the complete literal actual tree. -/
theorem q1217_actual_terminal_contact_iff
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ atom : data.incidence.Atom,
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
          (p atom).definition73RegularContactStateSet epsilon) ↔
      ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
        terminalState tree d originalFixed input terminal ∈
          (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon := by
  induction tree with
  | leaf data wf =>
      intro p epsilon originalFixed input
      refine ⟨terminal_regularContact_of_original (.leaf data wf) d p epsilon originalFixed input, ?_⟩
      intro contacts atom
      obtain ⟨⟨component, nativeAtom⟩, rfl⟩ := (atomSigmaEquiv data wf).surjective atom
      apply ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wf {component}).definition73RegularContactStateSet_pullback_iff
        (componentPresentations data wf p component nativeAtom)
        (p (atomSigmaEquiv data wf ⟨component, nativeAtom⟩))
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
        epsilon).mp
      rw [pullback_glue]
      exact contacts component nativeAtom
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro p epsilon originalFixed input
      refine ⟨terminal_regularContact_of_original (.cut selection free fixed)
        d p epsilon originalFixed input, ?_⟩
      intro contacts
      apply (q1217_actual_cut_contact_iff data wf selection p d epsilon originalFixed input).mpr
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection p
      have freeContact := (ihFree
        (generalCutOutputBranchPresentationFamily data wf selection true whole) epsilon
        (generalCutFreeFixedParameters data wf selection d originalFixed)
        (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1).mpr
        (fun terminal atom => contacts (Sum.inl terminal) atom)
      have fixedContact := (ihFixed
        (generalCutOutputBranchPresentationFamily data wf selection false whole) epsilon
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1))
        (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2).mpr
        (by
          intro terminal atom
          have contact := contacts (Sum.inr terminal) atom
          rw [terminalState_inr] at contact
          exact contact)
      intro side atom
      cases side with
      | false =>
          simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original] using fixedContact atom
      | true =>
          simpa only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original,
            generalCutOutputFixedParameters_anchored_free] using freeContact atom

end

end Boltzmann.HardSphere
