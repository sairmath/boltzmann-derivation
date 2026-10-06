module

public import Boltzmann.Molecule.Section14TerminalWitnessReadback

/-!
# The actual terminal port reads its original goodness variable

On the original regular-contact support, every actual terminal incident
port has exactly its decoded original phase. The one-cut diagonal comes
from those contact equations; complete-component restriction is literal.
This is the pointwise input needed to carry Section 14's original good
witnesses into the SAME terminal tests, not a source-composition law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalWitnessReadback
open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualComponentProfileDensity
open ComponentRestrictionConstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutFreeFixedParameters
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
noncomputable section

private theorem component_phase {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (port : target.incidence.Port) :
    (R.pullbackAllEdgeRealAssociatedState state).1 (target.incidence.portEdge port) =
      state.1 (source.incidence.portEdge (R.portEquiv.symm port).val) := by
  have same : (R.portEquiv.symm port).edge = R.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply R.edgeEquiv.injective
    rw [← R.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (fun edge => state.1 edge.val) same.symm

section Cut
variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
  (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)
  (input : Definition73RealAssociatedVariables d data.incidence)
  (regular : ∀ atom : data.incidence.Atom,
    (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
      (presentations atom).definition73RegularContactStateSet epsilon)

include presentations epsilon regular

private theorem cut_phase (side : Bool)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    (generalCutOutputParameterizedState data wf selection d side
      (generalCutAnchoredParameters data wf selection d fixed
        (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1)
      (generalCutOutputIntegratedInput data wf selection d side
        (generalCutRealAssociatedMeasurableEquiv wf.linePathWellFormed wf.parentAcyclic selection d input))).1
      ((generalCutOutputData data wf selection side).incidence.portEdge port) =
    definition73GlueFixedPhase d data.incidence fixed input.1
      (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side port).val) := by
  rw [← generalCutAnchoredOutputState_eq_phaseReader]
  rw [generalCutOutputState, component_phase]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic selection d
    (definition73GlueFixedPhase d data.incidence fixed input.1)
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection d
      presentations epsilon _ regular) _

private theorem cut_contact (side : Bool) :
    ∀ atom : (generalCutOutputData data wf selection side).incidence.Atom,
      generalCutOutputParameterizedState data wf selection d side
        (generalCutAnchoredParameters data wf selection d fixed
          (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1)
        (generalCutOutputIntegratedInput data wf selection d side
          (generalCutRealAssociatedMeasurableEquiv wf.linePathWellFormed wf.parentAcyclic selection d input)) ∈
        (generalCutOutputBranchPresentationFamily data wf selection side
          (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations)
          atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have whole := generalCutOriginalState_regularContact wf.linePathWellFormed wf.parentAcyclic selection d
    presentations epsilon (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) regular
  have result := ((generalCutOutputRealization data wf selection side).definition73RegularContactStateSet_pullback_iff
    (generalCutOutputBranchPresentationFamily data wf selection side
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations) atom)
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations
      (generalCutOutputAtomEquiv data wf selection side atom).val)
    (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
      (definition73GlueFixedPhase d data.incidence fixed input.1), input.2) epsilon).mpr (whole _)
  change generalCutOutputState data wf selection side _ ∈ _ at result
  rwa [generalCutAnchoredOutputState_eq_phaseReader] at result
end Cut

/-- Every terminal incident port carries its literal original phase on
original regular-contact support, with the original fixed tuple retained. -/
theorem terminal_port_phase {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ atom : data.incidence.Atom,
        (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon) →
      ∀ (terminal : TerminalComponent tree) (port : (terminalData tree terminal).incidence.Port),
        (terminalState tree d fixed input terminal).1 ((terminalData tree terminal).incidence.portEdge port) =
          definition73GlueFixedPhase d data.incidence fixed input.1
            (data.incidence.portEdge (originalPort tree terminal port)) := by
  induction tree with
  | leaf data wf =>
      intro presentations epsilon fixed input regular terminal port
      have result := component_phase (canonicalComponentRestrictionRealization wf {terminal})
        (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) port
      have same := congrArg
        (fun state : Definition73AllEdgeRealAssociatedVariables d
          (componentRestrictionData data wf {terminal}).incidence =>
            state.1 ((componentRestrictionData data wf {terminal}).incidence.portEdge port))
        (pullback_glue data wf d fixed input terminal)
      exact same.symm.trans result
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations epsilon boundary input regular terminal port
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic selection presentations
      cases terminal with
      | inl terminal =>
          rw [terminalState_inl]
          have contact := cut_contact data wf selection d presentations epsilon boundary input regular true
          simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original, generalCutOutputFixedParameters_anchored_free] at contact
          refine (ihFree (generalCutOutputBranchPresentationFamily data wf selection true whole) epsilon
            (generalCutFreeFixedParameters data wf selection d boundary)
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1 contact terminal port).trans ?_
          have result := cut_phase data wf selection d presentations epsilon boundary input regular true
            (originalPort free terminal port)
          simpa only [originalPort, generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original, generalCutOutputFixedParameters_anchored_free] using result
      | inr terminal =>
          rw [terminalState_inr]
          have contact := cut_contact data wf selection d presentations epsilon boundary input regular false
          simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original] at contact
          refine (ihFixed (generalCutOutputBranchPresentationFamily data wf selection false whole) epsilon
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d boundary
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1))
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2 contact terminal port).trans ?_
          have result := cut_phase data wf selection d presentations epsilon boundary input regular false
            (originalPort fixed terminal port)
          simpa only [originalPort, generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
            generalCutWholeOutputMeasurableEquiv_original] using result

end
end Boltzmann.Molecule.Section14TerminalWitnessReadback
