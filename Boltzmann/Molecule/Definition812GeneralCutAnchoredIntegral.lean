module

public import Boltzmann.Molecule.Definition812GeneralCutOrderedIntegral
public import Boltzmann.Molecule.Definition812GeneralCutAnchorFree

/-!
# Ordered profile integrals with the actual constructed free anchor

The whole-cut fixed block is now CONSTRUCTED from the actual outer free
phase coordinates and the supplied original fixed parameters. Its
measurability is proved, not retained as an input. Every newly created
fixed copy reads its same-class actual free-output anchor; inherited
fixed parameters are left unchanged.

The resulting free-outer/fixed-inner lower-integral identity retains the
SAME global measurable Q through the inverse exact coordinate chart. A
whole strict-domain indicator and cross-component initial-link weights
may remain inside that Q; no product or split-domain assertion is made.

The endpoint-complete implemented anchor uses a genuine incoming original
bond in the singleton-lowest case. This module does not identify that
coordinate with the paper's external bottom edge. It proves an ordinary
regularized profile/flux identity for the ACTUAL whole-cut state, not the
pre-cut singular contact-measure identity of Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutAnchoredIntegral

open Classical MeasureTheory GeneralCutData GeneralCutComponents
open GeneralCutOutputCarriers GeneralCutOutputVolume GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutPhaseReader
open GeneralCutAnchorFree GeneralCutOrderedCoordinates GeneralCutOrderedIntegral
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- All whole-cut fixed parameters, derived from the actual outer free
phases and the independently supplied original fixed parameters. -/
def generalCutAnchoredParameters (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (outer : Definition73RealAssociatedVariables d Free) :
    Definition73FixedPhaseConfiguration d Whole :=
  generalCutFixedPhaseFromFree data wellFormed selection d originalFixed outer.1

/-- The parameter map is genuinely measurable by the already proved
actual free-coordinate reader. There is no supplied map or measurability
certificate in the downstream integral theorem. -/
theorem measurable_generalCutAnchoredParameters (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (generalCutAnchoredParameters data wellFormed selection d originalFixed) :=
  (measurable_generalCutFixedPhaseFromFree
    data wellFormed selection d originalFixed).comp measurable_fst

/-- The original-to-whole map followed by the whole-to-outputs map is
exactly the existing original-to-outputs map, not an incidence relabeling. -/
theorem generalCutWholeOutputMeasurableEquiv_original (d : ℕ)
    (input : Definition73RealAssociatedVariables d M) :
    generalCutWholeOutputMeasurableEquiv data wellFormed selection d
      (generalCutRealAssociatedMeasurableEquiv hp ha selection d input) =
        generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input := by
  change generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    ((generalCutRealAssociatedMeasurableEquiv hp ha selection d).symm
      (generalCutRealAssociatedMeasurableEquiv hp ha selection d input)) = _
  rw [MeasurableEquiv.symm_apply_apply]

/-- The anchored whole-cut all-edge state agrees literally with the
existing constructed phase reader on arbitrary original assignments.
This equality does not require a diagonal or contact condition; such
conditions are only needed for subsequent pre-cut port-factor transport. -/
theorem generalCutAnchoredState_eq_phaseReader (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d M)
    (times : Definition73RealAtomTimes M) :
    generalCutWholeParameterizedState data wellFormed selection d
      (generalCutAnchoredParameters data wellFormed selection d
        (definition73RestrictFixedPhase d M source))
      (generalCutRealAssociatedMeasurableEquiv hp ha selection d
        (definition73RestrictStarPhase d M source, times)) =
      (generalCutPhaseReader hp ha selection d source, times) := by
  unfold generalCutWholeParameterizedState
  rw [generalCutWholeOutputMeasurableEquiv_original]
  apply Prod.ext
  · change definition73GlueFixedPhase d Whole
      (generalCutFixedPhaseFromFree data wellFormed selection d
        (definition73RestrictFixedPhase d M source)
        (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
          (definition73RestrictStarPhase d M source)).1)
      (generalCutStarPhaseMeasurableEquiv hp ha selection d
        (definition73RestrictStarPhase d M source)) = _
    rw [generalCutFixedPhaseFromFree_eq]
    rfl
  · rfl

/-- In particular, the state used in the ordered integral retains every
supplied original fixed parameter and the original signed atom clocks. -/
theorem generalCutAnchoredState_eq_phaseReader_glued (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) :
    generalCutWholeParameterizedState data wellFormed selection d
      (generalCutAnchoredParameters data wellFormed selection d originalFixed)
      (generalCutRealAssociatedMeasurableEquiv hp ha selection d input) =
      (generalCutPhaseReader hp ha selection d
        (definition73GlueFixedPhase d M originalFixed input.1), input.2) := by
  have fixed : definition73RestrictFixedPhase d M
      (definition73GlueFixedPhase d M originalFixed input.1) = originalFixed := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d M originalFixed input.1 edge
  have star : definition73RestrictStarPhase d M
      (definition73GlueFixedPhase d M originalFixed input.1) = input.1 := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d M originalFixed input.1 edge
  simpa only [fixed, star] using
    generalCutAnchoredState_eq_phaseReader data wellFormed selection d
      (definition73GlueFixedPhase d M originalFixed input.1) input.2

/-- The literal standalone state pulled from that same phase reader is
the standalone parameterized state with the DERIVED outer anchor block.
Both sides use the exact original-to-output coordinate map. -/
theorem generalCutAnchoredOutputState_eq_phaseReader (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (input : Definition73RealAssociatedVariables d M) (side : Bool) :
    generalCutOutputState data wellFormed selection side
      (generalCutPhaseReader hp ha selection d
        (definition73GlueFixedPhase d M originalFixed input.1), input.2) =
      generalCutOutputParameterizedState data wellFormed selection d side
        (generalCutAnchoredParameters data wellFormed selection d originalFixed
          (generalCutOutputRealAssociatedMeasurableEquiv
            data wellFormed selection d input).1)
        (generalCutOutputIntegratedInput data wellFormed selection d side
          (generalCutRealAssociatedMeasurableEquiv hp ha selection d input)) := by
  apply Eq.trans (congrArg (generalCutOutputState data wellFormed selection side)
    (generalCutAnchoredState_eq_phaseReader_glued
      data wellFormed selection d originalFixed input).symm)
  unfold generalCutWholeParameterizedState
  rw [generalCutWholeOutputMeasurableEquiv_original]
  exact generalCutOutputState_eq_parameterized data wellFormed selection d side _ _

/-- Actual anchored free-outer/fixed-inner profile-flux integration.
The former arbitrary parameter map and its measurability premise have
both been removed. The SAME global Q, all inherited fixed parameters,
signed clocks, empty carriers and possibly infinite lower integrals are
retained. No regularity, contact, diagonal or split-Q hypothesis is added. -/
theorem lintegral_generalCutAnchoredOutput_profileFlux_ordered (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (original : (Whole).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (Q : Definition73RealAssociatedVariables d Whole → ℝ≥0∞) (hQ : Measurable Q) :
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutWholeOutputMeasurableEquiv data wellFormed selection d
    (∫⁻ input, Q input * definition73AllEdgeProfileFluxProduct original epsilon profiles
      (generalCutWholeParameterizedState data wellFormed selection d parameters input)
      ∂definition73RealAssociatedLebesgueVolume d Whole) =
      ∫⁻ outer, definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
          (generalCutOutputParameterizedState data wellFormed selection d true (parameters outer) outer) *
        ∫⁻ inner, Q (chart.symm (outer, inner)) *
          definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
            (generalCutOutputParameterizedState data wellFormed selection d false (parameters outer) inner)
          ∂definition73RealAssociatedLebesgueVolume d Fixed
        ∂definition73RealAssociatedLebesgueVolume d Free :=
  lintegral_generalCutWholeOutput_profileFlux_ordered data wellFormed selection d
    (generalCutAnchoredParameters data wellFormed selection d originalFixed)
    (measurable_generalCutAnchoredParameters data wellFormed selection d originalFixed)
    original epsilon profiles measurableProfiles Q hQ

end
end Boltzmann.Molecule.MoleculeData.GeneralCutAnchoredIntegral
