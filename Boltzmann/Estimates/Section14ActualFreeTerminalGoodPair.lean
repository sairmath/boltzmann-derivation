module

public import Boltzmann.Estimates.Section14ActualFreeGoodPair
public import Boltzmann.Estimates.Section14ActualComponentGoodPair
public import Boltzmann.Molecule.ActualNestedParameterizedStates
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# The selected original good 33A piece reaches its actual tree terminal

Combine the actual free-output and complete-component good-pair readers.
The existing first-free-state and component gluing identities identify
that composite reader with terminalState of the SAME cut tree, including
its original fixed parameters. Any actual fixed continuation is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualComponentProfileDensity ActualNestedParameterizedStates
open ComponentRestrictionConstruction GeneralCutOutputRegular GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutOutputVolume
open OvSegment.GeneralCutOriginalFactors
noncomputable section

private theorem free_terminal_read
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (fixed : CutTree (generalCutOutputData data wf A false)
      (generalCutOutputData_wellFormed data wf A false))
    (component : (generalCutOutputData data wf A true).incidence.MoleculeComponent)
    (d : ℕ) (state : Definition94Variables d data.incidence) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    let R := canonicalComponentRestrictionRealization freeWf {component}
    terminalState (.cut A (.leaf free freeWf) fixed) d
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2) (Sum.inl component) =
      R.pullbackAllEdgeRealAssociatedState (generalCutOutputState data wf A true
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)) := by
  intro free freeWf R
  have glue : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1) = state.1 := by
    exact congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)).apply_symm_apply
          ⟨state.1, fun _ => rfl⟩)
  have first := firstFreeState_eq_glued data wf A d
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  rw [glue] at first
  have part := pullback_glue free freeWf d
    (generalCutFreeFixedParameters data wf A d (definition73RestrictFixedPhase d data.incidence state.1))
    (generalCutOutputRealAssociatedMeasurableEquiv data wf A d
      (definition73RestrictStarPhase d data.incidence state.1, state.2)).1 component
  exact part.symm.trans (congrArg R.pullbackAllEdgeRealAssociatedState first.symm)

/-- Every atom-bearing free terminal of the actual cut tree inherits the
selected original good pair on its exact terminalState image support. -/
theorem section14_actual_free_terminal_good_thirtyThreeA
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (fixed : CutTree (generalCutOutputData data wf A false)
      (generalCutOutputData_wellFormed data wf A false))
    (component : (generalCutOutputData data wf A true).incidence.MoleculeComponent)
    {d : ℕ} (epsilon : ℝ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d data.incidence))
    (contacts : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    let tree := CutTree.cut A (.leaf free freeWf) fixed
    let target := terminalData tree (Sum.inl component)
    let read := fun state : Definition94Variables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) (Sum.inl component)
    Nonempty target.incidence.Atom →
    (GoodnessContext.mk epsilon support data.links data.layers).IsGoodThirtyThreeA
      ((CutComponent.remainderOf data.incidence Finset.univ).piece A) →
    (GoodnessContext.mk epsilon (read '' support) target.links target.layers).IsGoodThirtyThreeA
      ((CutComponent.remainderOf target.incidence Finset.univ).piece Finset.univ) := by
  intro free freeWf tree target read nonempty good
  let freeRead := fun state : Definition94Variables d data.incidence =>
    generalCutOutputState data wf A true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have freeGood := section14_actual_free_good_thirtyThreeA data wf regular A epsilon presentations support contacts good
  have nativeGood := section14_actual_component_good_thirtyThreeA R
    (generalCutOutputData_isRegular data wf A regular true) nonempty epsilon (freeRead '' support) freeGood
  have same (state : Definition94Variables d data.incidence) :
      read state = R.pullbackAllEdgeRealAssociatedState (freeRead state) :=
    free_terminal_read data wf A fixed component d state
  have readers : R.pullbackAllEdgeRealAssociatedState ∘ freeRead = read := funext fun state => (same state).symm
  have images : R.pullbackAllEdgeRealAssociatedState '' (freeRead '' support) = read '' support := by
    rw [Set.image_image]
    exact congrArg (fun f => f '' support) readers
  exact images ▸ nativeGood

end
end Boltzmann.HardSphere
