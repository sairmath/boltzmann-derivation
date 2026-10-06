module

public import Boltzmann.Molecule.SmallCutGeometry
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery
public import Boltzmann.Molecule.Definition814TerminalCutTopCoordinates
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters
public import Boltzmann.Molecule.Definition73NonfullFixedCoordinateTransfer

/-!
# Literal retained-cut boundary and raw/associated coordinate bridges

The actual output fixed-top boundary, expanded to all fixed edges using
derived child topness, is exactly the existing anchored output boundary.
The free boundary is independent of the supplied outer raw state.

For arbitrary actual associated child inputs, the two anchored raw states
are proved to be the ACTUAL readers of the original glued state obtained
from the existing inverse output chart. Their raw recovery is therefore
that same complete original state. No reader-image, compatibility, source,
AE, positivity, all-C, fullness, or measure-transport premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRetainedCutCoordinateBridge

open Classical
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open SmallCutGeometry NonfullFixedCoordinateTransfer GeneralCutFreeFixedParameters
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutPhaseVolume

noncomputable section

/-- At EVERY actual free raw state, expanding the native output boundary
to all fixed coordinates is the literal existing anchored boundary. Child
topness is derived from the original small/no-empty/top-only geometry. -/
theorem outputFixedTopFromFreeState_allFixed
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (selection : Finset data.incidence.Atom) (d : ℕ) (side : Bool)
    (fixed : FixedTopPhase d data.incidence)
    (outer : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    fixedTopToAllFixed (generalCutOutputData data wf selection side)
        (output_fixedEndsAreTop data wf small noEmpty fixedAreTop selection side)
        (outputFixedTopFromFreeState data wf selection side fixedAreTop fixed outer) =
      generalCutOutputFixedParameters data wf selection d side
        (generalCutAnchoredParameters data wf selection d
          (fixedTopToAllFixed data fixedAreTop fixed)
          (definition73RestrictStarPhase d
            (generalCutOutputData data wf selection true).incidence outer.1, outer.2)) :=
  rfl

/-- The free-child fixed tuple is the SAME inherited original boundary
for every outer state, including the zero raw state used by native descent. -/
theorem outputFixedTopFromFreeState_allFixed_free
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (fixed : FixedTopPhase d data.incidence)
    (outer : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    fixedTopToAllFixed (generalCutOutputData data wf selection true)
        (output_fixedEndsAreTop data wf small noEmpty fixedAreTop selection true)
        (outputFixedTopFromFreeState data wf selection true fixedAreTop fixed outer) =
      generalCutFreeFixedParameters data wf selection d
        (fixedTopToAllFixed data fixedAreTop fixed) := by
  rw [outputFixedTopFromFreeState_allFixed data wf small noEmpty fixedAreTop
      selection d true fixed outer,
    generalCutOutputFixedParameters_anchored_free]

/-- The actual associated child pair reconstructs the SAME complete
original raw state. Both child raw states are proved to be literal output
readers of this glued original, rather than assumed to belong to its image.
This pure coordinate statement needs no smallness or fixed-orientation
hypothesis; the retained consumer supplies its original all-fixed tuple. -/
theorem recoverOriginalCutPair_associated
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeInput : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (fixedInput : Definition73RealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence) :
    recoverOriginalCutPair data wf selection d
        ((nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := (generalCutOutputData data wf selection true).incidence)).symm
            (freeInput, generalCutFreeFixedParameters data wf selection d originalFixed),
          (nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := (generalCutOutputData data wf selection false).incidence)).symm
            (fixedInput, generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d originalFixed freeInput))) =
      (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
        ((generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).symm
          (freeInput, fixedInput), originalFixed) := by
  let input := (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).symm
    (freeInput, fixedInput)
  let source := (nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)).symm
    (input, originalFixed)
  have decoded : generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input =
      (freeInput, fixedInput) :=
    (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).apply_symm_apply
      (freeInput, fixedInput)
  have freeRead : generalCutOutputState data wf selection true
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection source) =
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (generalCutOutputData data wf selection true).incidence)).symm
        (freeInput, generalCutFreeFixedParameters data wf selection d originalFixed) := by
    have read := generalCutAnchoredOutputState_eq_phaseReader
      data wf selection d originalFixed input true
    dsimp only [generalCutOutputIntegratedInput] at read
    rw [generalCutWholeOutputMeasurableEquiv_original, decoded] at read
    simp only [generalCutOutputParameterizedState,
      generalCutOutputFixedParameters_anchored_free] at read
    convert read using 1 <;> rfl
  have fixedRead : generalCutOutputState data wf selection false
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection source) =
      (nonfullFixedCoordinateMeasurableEquiv (d := d)
        (M := (generalCutOutputData data wf selection false).incidence)).symm
        (fixedInput, generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed freeInput)) := by
    have read := generalCutAnchoredOutputState_eq_phaseReader
      data wf selection d originalFixed input false
    dsimp only [generalCutOutputIntegratedInput] at read
    rw [generalCutWholeOutputMeasurableEquiv_original, decoded] at read
    simp only [generalCutOutputParameterizedState] at read
    convert read using 1 <;> rfl
  have pairRead : generalCutJointOutputState data wf selection
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection source) =
      ((nonfullFixedCoordinateMeasurableEquiv (d := d)
          (M := (generalCutOutputData data wf selection true).incidence)).symm
          (freeInput, generalCutFreeFixedParameters data wf selection d originalFixed),
        (nonfullFixedCoordinateMeasurableEquiv (d := d)
          (M := (generalCutOutputData data wf selection false).incidence)).symm
          (fixedInput, generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed freeInput))) :=
    Prod.ext freeRead fixedRead
  rw [← pairRead]
  exact recoverOriginalCutPair_read data wf selection d source

end

end Boltzmann.Molecule.ActualRetainedCutCoordinateBridge
