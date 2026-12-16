module

public import Boltzmann.Molecule.ActualTerminalDistributionRealization
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability
public import Boltzmann.Molecule.Definition73FixedProfileFluxKernel

/-!
# Joint measurability of the actual complete-terminal real profile test

The actual terminalProfilePairing integrand is measurable in ALL original
fixed phases, source phase blocks and signed clocks. The proof uses the
joint causal fixed reader and the literal inherited masked profiles, not
an almost-everywhere source equality or separate fixed-fiber measurability.
Every real scale is allowed. Canonical normed bumps discharge the two
profile-measurability inputs by their proved continuity; no new analytical
premise is needed by that caller. This is not an integrability or limit law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPairingMeasurability

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalClassStarSource ActualTerminalOrderedJointPairing
open ActualTerminalNormalization ActualTreeConsumedMasks ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability
open MaskedVectorRemainder FixedProfileFluxKernel NonfullFixedCoordinateTransfer
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

private theorem measurable_inherited_profiles
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ atom branch, Measurable (vectors atom branch))
    (hr : ∀ atom, Measurable (radial atom))
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom) :
    Measurable (inheritedTerminalProfiles tree d presentations vectors radial terminal atom) := by
  have same : inheritedTerminalProfiles tree d presentations vectors radial terminal atom =
      terminalProfiles tree d
        (maskedResidualProfiles (treeConsumedMask tree presentations) vectors radial)
        terminal atom := by
    funext point
    exact inheritedTerminalProfiles_eq tree d presentations vectors radial terminal atom point
  rw [same]
  exact measurable_terminalProfiles tree d _
    (measurable_maskedResidualProfiles (treeConsumedMask tree presentations)
      vectors radial hv hr) terminal atom

private theorem measurable_terminal_state
    (tree : CutTree data wf) (terminal : TerminalComponent tree) :
    Measurable (fun input : OriginalInput tree d =>
      terminalState tree d input.1.2
        (starReader tree d input.1.1, input.2) terminal) := by
  let inputs : OriginalInput tree d →
      ((part : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree part).incidence) :=
    fun input => terminalMeasurableEquiv tree d (starReader tree d input.1.1, input.2)
  have hBlocks : Measurable (fun input : OriginalInput tree d => input.1.1) :=
    measurable_fst.comp measurable_fst
  have hFixed : Measurable (fun input : OriginalInput tree d => input.1.2) :=
    measurable_snd.comp measurable_fst
  have hTimes : Measurable (fun input : OriginalInput tree d => input.2) :=
    measurable_snd
  have hStar : Measurable (fun input : OriginalInput tree d =>
      starReader tree d input.1.1) :=
    (starPhaseEquiv tree d).measurable.comp hBlocks
  have hSource : Measurable (fun input : OriginalInput tree d =>
      (starReader tree d input.1.1, input.2)) := hStar.prodMk hTimes
  have hInputs : Measurable inputs :=
    (terminalMeasurableEquiv tree d).measurable.comp hSource
  have hBoundary : Measurable (fun input : OriginalInput tree d =>
      terminalFixedParameters tree d input.1.2 (inputs input) terminal) :=
    (measurable_terminalFixedParameters_apply tree d terminal).comp
      (hFixed.prodMk hInputs)
  have hLocal : Measurable (fun input : OriginalInput tree d => inputs input terminal) :=
    (measurable_pi_apply terminal).comp hInputs
  have hPhases : Measurable (fun input : OriginalInput tree d =>
      definition73GlueFixedPhase d (terminalData tree terminal).incidence
        (terminalFixedParameters tree d input.1.2 (inputs input) terminal)
        (inputs input terminal).1) :=
    (definition73StarFixedPhaseMeasurableEquiv d
      (terminalData tree terminal).incidence).measurable.comp
        (hLocal.fst.prodMk hBoundary)
  have hState : Measurable (fun input : OriginalInput tree d =>
      (definition73GlueFixedPhase d (terminalData tree terminal).incidence
        (terminalFixedParameters tree d input.1.2 (inputs input) terminal)
        (inputs input terminal).1, (inputs input terminal).2)) :=
    hPhases.prodMk hLocal.snd
  simpa only [terminalState, inputs] using hState

private theorem measurable_terminal_factor
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ atom branch, Measurable (vectors atom branch))
    (hr : ∀ atom, Measurable (radial atom))
    (terminal : TerminalComponent tree) :
    Measurable (fun input : OriginalInput tree d =>
      definition73AllEdgeProfileFluxProduct
        (terminalPresentations tree presentations terminal) epsilon
        (inheritedTerminalProfiles tree d presentations vectors radial terminal)
        (terminalState tree d input.1.2
          (starReader tree d input.1.1, input.2) terminal)) := by
  have density : Measurable (definition73AllEdgeProfileFluxProduct
      (terminalPresentations tree presentations terminal) epsilon
      (inheritedTerminalProfiles tree d presentations vectors radial terminal)) :=
    measurable_definition73AllEdgeProfileFluxProduct
    (terminalPresentations tree presentations terminal) epsilon
    (inheritedTerminalProfiles tree d presentations vectors radial terminal)
    (measurable_inherited_profiles tree presentations vectors radial hv hr terminal)
  exact density.comp (measurable_terminal_state tree terminal)

private theorem measurable_normalized_product
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ atom branch, Measurable (vectors atom branch))
    (hr : ∀ atom, Measurable (radial atom)) :
    Measurable (fun input : OriginalInput tree d =>
      normalizedTerminalOutputProduct tree d presentations epsilon vectors radial
        input.1.2 (starReader tree d input.1.1, input.2)) := by
  unfold normalizedTerminalOutputProduct
  exact Finset.measurable_prod _ (fun terminal _ =>
    measurable_const.mul
      (measurable_terminal_factor tree presentations epsilon vectors radial hv hr terminal))

private theorem measurable_original_state (tree : CutTree data wf) :
    Measurable (fun input : OriginalInput tree d =>
      (allEdgeReader tree d input.1.2 input.1.1, input.2)) := by
  have hStar : Measurable (fun input : OriginalInput tree d =>
      starReader tree d input.1.1) :=
    (starPhaseEquiv tree d).measurable.comp (measurable_fst.comp measurable_fst)
  have hEdges := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
    (hStar.prodMk (measurable_snd.comp measurable_fst))
  exact hEdges.prodMk (measurable_snd :
    Measurable (fun input : OriginalInput tree d => input.2))

/-- The exact real test inside terminalProfilePairing is jointly measurable
on the complete original input, for every real scale. Canonical vector/radial
normed bumps supply hv/hr internally by continuous_normed.measurable. -/
theorem measurable_terminalProfilePairing_integrand
    (tree : CutTree data wf)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (hv : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (hr : ∀ atom, Measurable (radialProfiles atom))
    (hQ : Measurable Q) (scale : ℝ) :
    let scaledVectors := fun atom branch point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
    let scaledRadial := fun atom radius => ENNReal.ofReal
      (scale * radialProfiles atom (scale * radius))
    Measurable (fun input : OriginalInput tree d =>
      (normalizedTerminalOutputProduct tree d presentations epsilon scaledVectors scaledRadial
        input.1.2 (starReader tree d input.1.1, input.2)).toReal *
      Q (nonfullFixedCoordinateMeasurableEquiv
        (allEdgeReader tree d input.1.2 input.1.1, input.2))) := by
  intro scaledVectors scaledRadial
  have hVectors (atom : data.incidence.Atom) (branch : Bool) :
      Measurable (scaledVectors atom branch) := by
    have dilation : Continuous (fun point : PhasePoint d => scale • point) :=
      continuous_const_smul scale
    exact (measurable_const.mul ((hv atom branch).comp dilation.measurable)).ennreal_ofReal
  have hRadial (atom : data.incidence.Atom) : Measurable (scaledRadial atom) := by
    have dilation : Measurable (fun radius : ℝ => scale * radius) :=
      measurable_const.mul measurable_id
    exact (measurable_const.mul ((hr atom).comp dilation)).ennreal_ofReal
  exact (measurable_normalized_product tree presentations epsilon
    scaledVectors scaledRadial hVectors hRadial).ennreal_toReal.mul
      (hQ.comp (nonfullFixedCoordinateMeasurableEquiv.measurable.comp
        (measurable_original_state tree)))

end
end Boltzmann.Molecule.ActualTerminalPairingMeasurability
