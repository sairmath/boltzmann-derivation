module

public import Boltzmann.Molecule.ActualNestedParameterizedStates

/-!
# The fixed child's inherited parameters retain the parent-free anchors

This is the missing fixed-side application of the existing one-cut anchored
state theorem. Unlike a cut in the first free child, the inherited fixed
tuple now depends on the SAME first-free outer assignment. Both second
outputs are evaluated using that tuple and the actual second free anchors.
No boundary alignment, source, diagonal or every-fixed classical law is
assumed. This pointwise reader serves the fixed-child source/profile
consumer; the existing epsilon and clock laws are not rederived here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildParameterizedState

open Classical
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseVolume

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "ChildData" => generalCutOutputData data wf selection false
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection false
local notation "Child" => MoleculeData.incidence ChildData

/-- Both fixed-child outputs use the actual dependent parent-free boundary,
not a fresh supplied tuple. All original fixed coordinates remain present. -/
theorem fixedChildOutputState_eq_parameterized (d : ℕ)
    (childSelection : Finset (Child).Atom)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) (side : Bool) :
    let parentInput := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input
    let parentAnchors := generalCutAnchoredParameters data wf selection d originalFixed parentInput.1
    let inherited := generalCutOutputFixedParameters data wf selection d false parentAnchors
    let childInput := generalCutOutputRealAssociatedMeasurableEquiv
      ChildData ChildWF childSelection d parentInput.2
    generalCutOutputState ChildData ChildWF childSelection side
        (generalCutOriginalState (ChildWF).linePathWellFormed
          (ChildWF).parentAcyclic childSelection
          (generalCutOutputState data wf selection false
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
              (definition73GlueFixedPhase d M originalFixed input.1, input.2)))) =
      generalCutOutputParameterizedState ChildData ChildWF childSelection d side
        (generalCutAnchoredParameters ChildData ChildWF childSelection d inherited childInput.1)
        (generalCutOutputIntegratedInput ChildData ChildWF childSelection d side
          (generalCutRealAssociatedMeasurableEquiv (ChildWF).linePathWellFormed
            (ChildWF).parentAcyclic childSelection d parentInput.2)) := by
  intro parentInput parentAnchors inherited childInput
  have firstRead := generalCutAnchoredOutputState_eq_phaseReader
    data wf selection d originalFixed input false
  simp only [generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at firstRead
  change generalCutOutputState data wf selection false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
        (definition73GlueFixedPhase d M originalFixed input.1, input.2)) =
    (definition73GlueFixedPhase d Child inherited parentInput.2.1,
      parentInput.2.2) at firstRead
  rw [firstRead]
  simpa only [generalCutOriginalState, MoleculeData.GeneralCutData.generalCutData] using
    generalCutAnchoredOutputState_eq_phaseReader ChildData ChildWF childSelection d
      inherited parentInput.2 side

end

end Boltzmann.Molecule.ActualFixedChildParameterizedState
