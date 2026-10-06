module

public import Boltzmann.Molecule.ActualNestedParameterizedStates
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Original normalization and signed clocks for the three actual outputs

Proposition 8.14, equations (8.2)--(8.6), printed pp.72--74. The two
already proved actual cut partitions give the exact original integer-power
epsilon factor and the Jacobian-one signed-clock chart for FF, FX, X.
Empty atom/edge carriers and all original or newly copied fixed ends are
retained. No dimension lower bound is needed for these algebraic identities.

The final pointwise profile formula consumes C1907's actual parameterized
states. Each output receives its OWN original prefactor, while child and
parent anchors remain the derived dependent tuples. This is not an equality
between ordinary profile-density kernels and native singular bond kernels,
nor a new source L1 or limit theorem. Clock reindexing alone does not split
the original strict domain or authorize Fubini on nonintegrable tests.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedParameterizedNormalization

open Classical MeasureTheory
open ActualNestedParameterizedStates GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputNormalization
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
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
local notation "X" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

variable (childSelection : Finset
  (generalCutOutputData data wellFormed selection true).incidence.Atom)

local notation "FF" => MoleculeData.incidence
  (generalCutOutputData FreeData FreeWF childSelection true)
local notation "FX" => MoleculeData.incidence
  (generalCutOutputData FreeData FreeWF childSelection false)

include childSelection

/-- Two actual partitions, in exactly FF/FX/X order, preserve the complete
original scalar prefactor. Epsilon nonzero is the exact zpow premise. -/
theorem associatedEpsilonFactor_three (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    (definition73AssociatedEpsilonFactor d FF epsilon *
      definition73AssociatedEpsilonFactor d FX epsilon) *
        definition73AssociatedEpsilonFactor d X epsilon =
      definition73AssociatedEpsilonFactor d M epsilon := by
  rw [generalCutOutput_associatedEpsilonFactor_mul
    FreeData FreeWF childSelection d nonzero]
  exact generalCutOutput_associatedEpsilonFactor_mul data wellFormed selection d nonzero

/-- The positive-diameter version is exactly compatible with the existing
extended-nonnegative normalization of the actual profile measures. -/
theorem ofReal_associatedEpsilonFactor_three (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) :
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d FF epsilon) *
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d FX epsilon)) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d X epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) := by
  have ff : 0 ≤ definition73AssociatedEpsilonFactor d FF epsilon :=
    (zpow_pos positive _).le
  have fx : 0 ≤ definition73AssociatedEpsilonFactor d FX epsilon :=
    (zpow_pos positive _).le
  rw [← ENNReal.ofReal_mul ff, ← ENNReal.ofReal_mul (mul_nonneg ff fx),
    associatedEpsilonFactor_three data wellFormed selection childSelection d positive.ne']

/-- Each independent output factor carries its own normalization. Values
may be infinite; no subtraction, division or finiteness assumption occurs. -/
theorem normalized_three_product (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) (free middle fixed : ℝ≥0∞) :
    ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d FF epsilon) * free) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d FX epsilon) * middle)) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d X epsilon) * fixed) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ((free * middle) * fixed) := by
  calc
    _ = ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d FF epsilon) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d FX epsilon)) *
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d X epsilon)) *
              ((free * middle) * fixed) := by ac_rfl
    _ = _ := by rw [ofReal_associatedEpsilonFactor_three
      data wellFormed selection childSelection d positive]

/-- Literal composition of the two existing signed atom-clock charts.
No clock is translated, clamped, deleted or turned into a fixed parameter. -/
def nestedClockEquiv :
    Definition73RealAtomTimes M ≃ᵐ
      ((Definition73RealAtomTimes FF × Definition73RealAtomTimes FX) ×
        Definition73RealAtomTimes X) :=
  (generalCutOutputTimeMeasurableEquiv data wellFormed selection).trans
    (MeasurableEquiv.prodCongr
      (generalCutOutputTimeMeasurableEquiv FreeData FreeWF childSelection)
      (MeasurableEquiv.refl (Definition73RealAtomTimes X)))

/-- Native signed-clock volume has no further constant or Jacobian. This
is a joint product-volume identity, not a strict-domain factorization. -/
theorem measurePreserving_nestedClockEquiv :
    MeasurePreserving (nestedClockEquiv data wellFormed selection childSelection)
      (volume : Measure (Definition73RealAtomTimes M))
      (((volume : Measure (Definition73RealAtomTimes FF)).prod
        (volume : Measure (Definition73RealAtomTimes FX))).prod
          (volume : Measure (Definition73RealAtomTimes X))) := by
  exact ((measurePreserving_generalCutOutputTimeMeasurableEquiv
    FreeData FreeWF childSelection).prod
      (MeasurePreserving.id (volume : Measure (Definition73RealAtomTimes X)))).comp
        (measurePreserving_generalCutOutputTimeMeasurableEquiv data wellFormed selection)

/-- The clock-only chart agrees with the actual star/time charts used in
C1907, on every original phase/time input; no dummy phase is chosen. -/
theorem nestedClockEquiv_eq_parameterized_clocks (d : ℕ)
    (input : Definition73RealAssociatedVariables d M) :
    let parentInput := generalCutOutputRealAssociatedMeasurableEquiv
      data wellFormed selection d input
    let childInput := generalCutOutputRealAssociatedMeasurableEquiv
      FreeData FreeWF childSelection d parentInput.1
    nestedClockEquiv data wellFormed selection childSelection input.2 =
      ((childInput.1.2, childInput.2.2), parentInput.2.2) := rfl

/-- Every SAME joint clock test transports through the native chart.
There is no exchange of integration order or independent child test. -/
theorem integral_nestedClockEquiv
    (F : ((Definition73RealAtomTimes FF × Definition73RealAtomTimes FX) ×
      Definition73RealAtomTimes X) → ℝ) :
    (∫ clocks : Definition73RealAtomTimes M,
      F (nestedClockEquiv data wellFormed selection childSelection clocks)) =
      ∫ clocks : (Definition73RealAtomTimes FF × Definition73RealAtomTimes FX) ×
        Definition73RealAtomTimes X, F clocks := by
  exact (measurePreserving_nestedClockEquiv data wellFormed selection childSelection).integral_comp
    (nestedClockEquiv data wellFormed selection childSelection).measurableEmbedding F

/-- The exact original three-profile product, with its original prefactor,
is the product of the independently normalized actual output profiles at
the actual derived child and parent anchors. -/
theorem normalized_nestedProfileFluxProduct_eq_parameterized (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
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
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      ((definition73AllEdgeProfileFluxProduct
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
          (generalCutOutputState data wellFormed selection false firstState)) =
    ((ENNReal.ofReal (definition73AssociatedEpsilonFactor d FF epsilon) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
          epsilon (fun atom => childProfiles
            (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
          (generalCutOutputParameterizedState FreeData FreeWF childSelection d true
            childAnchors childInput.1)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d FX epsilon) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
          epsilon (fun atom => childProfiles
            (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
          (generalCutOutputParameterizedState FreeData FreeWF childSelection d false
            childAnchors childInput.2))) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d X epsilon) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
          epsilon (fun atom => firstProfiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
          (generalCutOutputParameterizedState data wellFormed selection d false
            parentAnchors parentInput.2)) := by
  intro whole free childWhole firstState freeState childState
    parentInput childInput parentAnchors childAnchors
  have states := nestedProfileFluxProduct_eq_parameterized data wellFormed selection d
    childSelection originalFixed input presentations epsilon childProfiles firstProfiles
  rw [states]
  exact (normalized_three_product data wellFormed selection childSelection d positive _ _ _).symm

end

end Boltzmann.Molecule.ActualNestedParameterizedNormalization
