module

public import Boltzmann.Molecule.Definition814AllCCutRawReadback
public import Boltzmann.Molecule.Definition812GeneralCutAnchoredIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Original all-C profiles on the actual general-cut output carriers

The selected atom set is arbitrary. Original all-C segments make the
affected-bond diagonal pointwise automatic, so the actual anchored whole
state retains every original local profile and printed incoming flux.
The existing exact volume chart then gives free-outer/fixed-inner ordinary
integration on `generalCutOutputData`, not an identification with toy outputs.

All original fixed values, including mixed bottom/top values, are retained;
new fixed values depend on the SAME actual free state. Arbitrary signed
clocks, empty carriers and the same full Q survive. The signed theorem
derives paired L1 from original L1, without separate output assumptions.
This is regularized ordinary integration, not native singular composition,
unrestricted Delta or general Proposition 8.14 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllCGeneralCutProfileIntegral

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOrderedIntegral MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutPhaseVolume RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors AllCCutRawReadback
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

include allC

private theorem originalWholeProfile (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (input : Definition73RealAssociatedVariables d M) :
    definition73AllEdgeProfileFluxProduct
        (generalCutOriginalBranchPresentationFamily hp ha selection presentations) epsilon profiles
        (generalCutWholeParameterizedState data wellFormed selection d
          (generalCutAnchoredParameters data wellFormed selection d originalFixed)
          (generalCutRealAssociatedMeasurableEquiv hp ha selection d input)) =
      definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (definition73GlueFixedPhase d M originalFixed input.1, input.2) := by
  rw [generalCutAnchoredState_eq_phaseReader_glued]
  exact generalCutOriginal_profileFluxProduct hp ha selection presentations epsilon profiles
    (definition73GlueFixedPhase d M originalFixed input.1, input.2)
    (originalAffectedBondDiagonal_of_allC hp selection allC _)

private theorem originalOutputProfile (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (input : Definition73RealAssociatedVariables d M) :
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
        (generalCutOutputParameterizedState data wellFormed selection d true
          (parameters (chart input).1) (chart input).1) *
      definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
        (generalCutOutputParameterizedState data wellFormed selection d false
          (parameters (chart input).1) (chart input).2) =
      definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (definition73GlueFixedPhase d M originalFixed input.1, input.2) := by
  dsimp only
  have freeRead := generalCutAnchoredOutputState_eq_phaseReader
    data wellFormed selection d originalFixed input true
  have fixedRead := generalCutAnchoredOutputState_eq_phaseReader
    data wellFormed selection d originalFixed input false
  simp only [generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at freeRead fixedRead
  rw [← freeRead, ← fixedRead]
  exact (generalCutOutputs_profileFluxProduct_mul data wellFormed selection
    (generalCutOriginalBranchPresentationFamily hp ha selection presentations) epsilon profiles
    (generalCutOriginalState hp ha selection
      (definition73GlueFixedPhase d M originalFixed input.1, input.2))).trans
    (generalCutOriginal_profileFluxProduct hp ha selection presentations epsilon profiles
      (definition73GlueFixedPhase d M originalFixed input.1, input.2)
      (originalAffectedBondDiagonal_of_allC hp selection allC _))

/-- Original source profiles equal ordered profiles on the ACTUAL general
outputs for every selected all-C set and every original fixed tuple.
No terminality, fullness, contact or fixed-orientation premise is added. -/
theorem lintegral_allC_generalCut_profileFlux_ordered (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (Q : Definition73RealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    (∫⁻ input, Q input * definition73AllEdgeProfileFluxProduct presentations epsilon profiles
      (definition73GlueFixedPhase d M originalFixed input.1, input.2)
      ∂definition73RealAssociatedLebesgueVolume d M) =
      ∫⁻ outer, definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
          (generalCutOutputParameterizedState data wellFormed selection d true (parameters outer) outer) *
        ∫⁻ inner, Q (chart.symm (outer, inner)) *
          definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
            (generalCutOutputParameterizedState data wellFormed selection d false (parameters outer) inner)
          ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := by
  dsimp only
  let originalChart := generalCutRealAssociatedMeasurableEquiv hp ha selection d
  let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
  let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
  let wholeDensity := fun input : Definition73RealAssociatedVariables d Whole =>
    Q (originalChart.symm input) * definition73AllEdgeProfileFluxProduct original epsilon profiles
      (generalCutWholeParameterizedState data wellFormed selection d parameters input)
  have same (input : Definition73RealAssociatedVariables d M) :
      wholeDensity (originalChart input) = Q input *
        definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (definition73GlueFixedPhase d M originalFixed input.1, input.2) := by
    dsimp only [wholeDensity]
    rw [originalChart.symm_apply_apply,
      originalWholeProfile data wellFormed selection allC]
  have inverse (pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed) :
      originalChart.symm
        ((generalCutWholeOutputMeasurableEquiv data wellFormed selection d).symm pair) =
      (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).symm pair := by
    change originalChart.symm (originalChart
      ((generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).symm pair)) = _
    exact originalChart.symm_apply_apply _
  calc
    _ = ∫⁻ input, wholeDensity (originalChart input)
        ∂definition73RealAssociatedLebesgueVolume d M :=
      lintegral_congr fun input => (same input).symm
    _ = ∫⁻ input, wholeDensity input
        ∂definition73RealAssociatedLebesgueVolume d Whole :=
      (measurePreserving_generalCutRealAssociatedMeasurableEquiv hp ha selection d).lintegral_comp_emb
        originalChart.measurableEmbedding wholeDensity
    _ = _ := by
      have ordered := lintegral_generalCutAnchoredOutput_profileFlux_ordered
        data wellFormed selection d originalFixed original epsilon profiles measurableProfiles
        (fun input => Q (originalChart.symm input)) (hQ.comp originalChart.symm.measurable)
      convert ordered using 1 <;> simp only [wholeDensity, inverse, original, parameters]
      rfl

set_option maxHeartbeats 800000 in
/-- Paired native-coordinate L1 is DERIVED from original L1 before signed
Fubini. No measurability premise beyond that L1, no individual-factor L1,
and no independent fixed-boundary or singular-source premise is retained. -/
theorem integrable_and_integral_allC_generalCut_profileFlux_ordered (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : (M).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (sourceL1 : Integrable (fun input => Q input *
      (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (definition73GlueFixedPhase d M originalFixed input.1, input.2)).toReal)
      (definition73RealAssociatedLebesgueVolume d M)) :
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    let left := fun outer : Definition73RealAssociatedVariables d Free =>
      (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
        (generalCutOutputParameterizedState data wellFormed selection d true (parameters outer) outer)).toReal
    let right := fun pair : Definition73RealAssociatedVariables d Free ×
        Definition73RealAssociatedVariables d Fixed =>
      (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
        (generalCutOutputParameterizedState data wellFormed selection d false (parameters pair.1) pair.2)).toReal
    Integrable (fun pair => left pair.1 * (Q (chart.symm pair) * right pair))
      ((definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed)) ∧
    (∫ input, Q input * (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
      (definition73GlueFixedPhase d M originalFixed input.1, input.2)).toReal
      ∂definition73RealAssociatedLebesgueVolume d M) =
      ∫ outer, left outer * ∫ inner, Q (chart.symm (outer, inner)) * right (outer, inner)
        ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := by
  dsimp only
  let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
  let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
  let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
  let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
  let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
  let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
  let left := fun outer : Definition73RealAssociatedVariables d Free =>
    (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
      (generalCutOutputParameterizedState data wellFormed selection d true (parameters outer) outer)).toReal
  let right := fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
    (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
      (generalCutOutputParameterizedState data wellFormed selection d false (parameters pair.1) pair.2)).toReal
  let density := fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
    left pair.1 * (Q (chart.symm pair) * right pair)
  have same (input : Definition73RealAssociatedVariables d M) :
      density (chart input) = Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (definition73GlueFixedPhase d M originalFixed input.1, input.2)).toReal := by
    have factors := congrArg ENNReal.toReal
      (originalOutputProfile data wellFormed selection allC d originalFixed
        presentations epsilon profiles input)
    rw [ENNReal.toReal_mul] at factors
    change left (chart input).1 * right (chart input) = _ at factors
    change left (chart input).1 * (Q (chart.symm (chart input)) * right (chart input)) = _
    rw [chart.symm_apply_apply]
    calc
      _ = Q input * (left (chart input).1 * right (chart input)) := by ring
      _ = _ := congrArg (fun value : ℝ => Q input * value) factors
  have pullL1 : Integrable (density ∘ chart)
      (definition73RealAssociatedLebesgueVolume d M) := by
    simpa only [Function.comp_def, same] using sourceL1
  have pairedL1 := (measurePreserving_generalCutOutputRealAssociatedMeasurableEquiv
    data wellFormed selection d).integrable_comp_emb chart.measurableEmbedding |>.mp pullL1
  refine ⟨pairedL1, ?_⟩
  calc
    _ = ∫ input, density (chart input) ∂definition73RealAssociatedLebesgueVolume d M :=
      integral_congr_ae (Filter.Eventually.of_forall fun input => (same input).symm)
    _ = ∫ pair, density pair ∂(definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed) :=
      (measurePreserving_generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d).integral_comp
        chart.measurableEmbedding density
    _ = ∫ outer, ∫ inner, density (outer, inner)
        ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free := integral_prod density pairedL1
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun outer =>
        integral_const_mul (left outer) (fun inner => Q (chart.symm (outer, inner)) * right (outer, inner))

end
end Boltzmann.Molecule.AllCGeneralCutProfileIntegral
