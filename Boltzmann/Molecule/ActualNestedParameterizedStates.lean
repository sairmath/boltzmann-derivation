module

public import Boltzmann.Molecule.ActualFullKernelProfileLimit
public import Boltzmann.Molecule.Definition812GeneralCutFreeFixedParameters

/-!
# Literal nested output states at their actual derived fixed parameters

Proposition 8.14 / Remark 8.15, printed pp.72--74. Apply the existing
one-cut anchored reader twice. The first free output has precisely its
inherited original fixed tuple; its second cut consequently uses that
tuple, not an independently supplied child boundary. FF and FX share the
same derived child anchors, and the first-fixed output keeps the full
original parent anchors. All actual star/time charts and empty ends remain.

These are pointwise equalities on EVERY original input. No diagonal,
source-AE, integrability, all-C, positivity, or source compatibility
hypothesis is needed. Arbitrary extended-nonnegative local profiles can
therefore be substituted, including the exact three common-scale profiles
in ActualFullKernelProfileLimit. The singleton-lowest printed-bottom
prescription is not identified with the implemented incoming-bond anchor.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedParameterizedStates

open Classical MeasureTheory
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "FreeData" => generalCutOutputData data wellFormed selection true
local notation "FreeWF" => generalCutOutputData_wellFormed data wellFormed selection true
local notation "Free" => MoleculeData.incidence FreeData

/-- The actual first free all-edge state is glued from the literal free
star/time chart and the inherited fixed tuple. The latter is derived from
the original tuple and has no dependence on the sampled free coordinates. -/
theorem firstFreeState_eq_glued (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    generalCutOutputState data wellFormed selection true
        (generalCutOriginalState hp ha selection
          (definition73GlueFixedPhase d M originalFixed input.1, input.2)) =
      (definition73GlueFixedPhase d Free
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
        (generalCutOutputRealAssociatedMeasurableEquiv
          data wellFormed selection d input).1.1,
        (generalCutOutputRealAssociatedMeasurableEquiv
          data wellFormed selection d input).1.2) := by
  have actual := generalCutAnchoredOutputState_eq_phaseReader
    data wellFormed selection d originalFixed input true
  simp only [generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original,
    generalCutOutputParameterizedState,
    generalCutOutputFixedParameters_anchored_free] at actual
  simpa only [generalCutOriginalState,
    MoleculeData.GeneralCutData.generalCutData] using actual

/-- Both actual second outputs use the same actual child anchors, obtained
from the inherited parent-free fixed tuple and the child's free chart.
No boundary compatibility or pointwise diagonal is supplied by the caller. -/
theorem nestedOutputState_eq_parameterized (d : ℕ)
    (childSelection : Finset (Free).Atom)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) (side : Bool) :
    let parentInput := (generalCutOutputRealAssociatedMeasurableEquiv
      data wellFormed selection d input).1
    let inherited := generalCutFreeFixedParameters
      data wellFormed selection d originalFixed
    generalCutOutputState FreeData FreeWF childSelection side
        (generalCutOriginalState (FreeWF).linePathWellFormed
          (FreeWF).parentAcyclic childSelection
          (generalCutOutputState data wellFormed selection true
            (generalCutOriginalState hp ha selection
              (definition73GlueFixedPhase d M originalFixed input.1, input.2)))) =
      generalCutOutputParameterizedState FreeData FreeWF childSelection d side
        (generalCutAnchoredParameters FreeData FreeWF childSelection d inherited
          (generalCutOutputRealAssociatedMeasurableEquiv
            FreeData FreeWF childSelection d parentInput).1)
        (generalCutOutputIntegratedInput FreeData FreeWF childSelection d side
          (generalCutRealAssociatedMeasurableEquiv (FreeWF).linePathWellFormed
            (FreeWF).parentAcyclic childSelection d parentInput)) := by
  dsimp only
  rw [firstFreeState_eq_glued]
  simpa only [generalCutOriginalState, MoleculeData.GeneralCutData.generalCutData] using
    generalCutAnchoredOutputState_eq_phaseReader FreeData FreeWF childSelection d
      (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
      (generalCutOutputRealAssociatedMeasurableEquiv
        data wellFormed selection d input).1 side

/-- The actual FF fixed tuple is precisely the composition of the TWO
inherited-free readers. Even its identification is proved from the real
state, rather than assumed as a recursive parameter-alignment premise. -/
theorem nestedFreeFixed_eq_comp (d : ℕ)
    (childSelection : Finset (Free).Atom)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    definition73RestrictFixedPhase d
        (generalCutOutputData FreeData FreeWF childSelection true).incidence
        (generalCutOutputState FreeData FreeWF childSelection true
          (generalCutOriginalState (FreeWF).linePathWellFormed
            (FreeWF).parentAcyclic childSelection
            (generalCutOutputState data wellFormed selection true
              (generalCutOriginalState hp ha selection
                (definition73GlueFixedPhase d M originalFixed input.1, input.2))))).1 =
      generalCutFreeFixedParameters FreeData FreeWF childSelection d
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed) := by
  rw [nestedOutputState_eq_parameterized]
  simp only [generalCutOutputParameterizedState,
    generalCutOutputFixedParameters_anchored_free]
  funext edge
  exact definition73GlueFixedPhase_apply_fixed d _ _ _ edge

/-- Exact three-profile adapter for the original nested output formula.
Child profiles may be the inherited/masked common-scale profiles, and the
first-fixed factor keeps its independent original residual profiles. No
factor is split, permuted, or replaced by a product-test assumption. -/
theorem nestedProfileFluxProduct_eq_parameterized (d : ℕ)
    (childSelection : Finset (Free).Atom)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (childProfiles : (Free).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (firstProfiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞) :
    let whole := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
    let childWhole := generalCutOriginalBranchPresentationFamily
      (FreeWF).linePathWellFormed (FreeWF).parentAcyclic childSelection free
    let firstState := generalCutOriginalState hp ha selection
      (definition73GlueFixedPhase d M originalFixed input.1, input.2)
    let freeState := generalCutOutputState data wellFormed selection true firstState
    let childState := generalCutOriginalState
      (FreeWF).linePathWellFormed (FreeWF).parentAcyclic childSelection freeState
    let parentInput := generalCutOutputRealAssociatedMeasurableEquiv
      data wellFormed selection d input
    let childInput := generalCutOutputRealAssociatedMeasurableEquiv
      FreeData FreeWF childSelection d parentInput.1
    let parentAnchors := generalCutAnchoredParameters
      data wellFormed selection d originalFixed parentInput.1
    let childAnchors := generalCutAnchoredParameters FreeData FreeWF childSelection d
      (generalCutFreeFixedParameters data wellFormed selection d originalFixed) childInput.1
    (definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
        epsilon (fun atom => childProfiles
          (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
        (generalCutOutputState FreeData FreeWF childSelection true childState) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
        epsilon (fun atom => childProfiles
          (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
        (generalCutOutputState FreeData FreeWF childSelection false childState)) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
        epsilon (fun atom => firstProfiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (generalCutOutputState data wellFormed selection false firstState) =
    (definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
        epsilon (fun atom => childProfiles
          (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
        (generalCutOutputParameterizedState FreeData FreeWF childSelection d true
          childAnchors childInput.1) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
        epsilon (fun atom => childProfiles
          (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
        (generalCutOutputParameterizedState FreeData FreeWF childSelection d false
          childAnchors childInput.2)) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
        epsilon (fun atom => firstProfiles
          (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (generalCutOutputParameterizedState data wellFormed selection d false
          parentAnchors parentInput.2) := by
  intro whole free childWhole firstState freeState childState
    parentInput childInput parentAnchors childAnchors
  have freeRead := nestedOutputState_eq_parameterized data wellFormed selection d
    childSelection originalFixed input true
  have fixedRead := nestedOutputState_eq_parameterized data wellFormed selection d
    childSelection originalFixed input false
  have firstRead := generalCutAnchoredOutputState_eq_phaseReader
    data wellFormed selection d originalFixed input false
  simp only [generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at freeRead fixedRead firstRead
  change generalCutOutputState data wellFormed selection false
    (generalCutOriginalState hp ha selection
      (definition73GlueFixedPhase d M originalFixed input.1, input.2)) = _ at firstRead
  dsimp only [childState, freeState, firstState]
  rw [freeRead, fixedRead, firstRead]

end

end Boltzmann.Molecule.ActualNestedParameterizedStates
