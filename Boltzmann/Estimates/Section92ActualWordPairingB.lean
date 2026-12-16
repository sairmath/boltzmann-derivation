module

public import Boltzmann.Estimates.Section92ActualWordReadbackB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The remaining operator and the leaf pairing on the extended co-spine

The `{33B}`-carrying analog of `unweighted`, `selectedFlux` and
`wordPairing` (of `MixedFixedRootCompositionReorderStatement` and
`MixedFixedRootCompositionReorderWordStatement`). The base leaf and every
kept leaf integrate exactly as in Stage A at the copied boundary of the
CURRENT free state with their own epsilon factors; a `thirtyThreeB` leaf
integrates by its Case-3 step kernel at the CURRENT free state with its
own epsilon factor, exactly as a kept leaf (the (9.23) restriction factor
stays at the identity level, already discharged there by GAIN's
LowerNoWeakExportCore). A selected leaf restores the SAME state from its
angle and records its cross section in the scalar slot; a `thirtyThreeB`
node records nothing, exactly as the angular spine skips it. No
`NoThirtyThreeB` is assumed; no integral identity or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordPairingB

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB
open ActualProfileCutTree ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualGeneralFreeFullness ActualODeletionPrefixClockBlock
open ActualMixedParameterReader ActualNormalThreeAngularChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open scoped ENNReal BigOperators

noncomputable section

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-- **The remaining operator of the extended (9.66) at fixed selected
angles**: as in Stage A, and every `{33B}` leaf integrated by its Case-3
step kernel at the CURRENT free state with its own epsilon factor. -/
def unweightedB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (choices : ChoicesB spine) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (theta : AnglesB spine d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ℝ≥0∞ :=
  match spine with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, W (1, state) ∂actualSource data wf d epsilon
  | .kept selection step _free next =>
      unweightedB next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out _ wf selection false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂step.kernel full d epsilon obs.2)
  | .thirtyThreeB selection leaf _free next =>
      unweightedB next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon theta
        (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (Out _ wf selection false).incidence epsilon) *
          ∫⁻ output, W (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2)
  | .normalSelect deletion _shape _free next =>
      unweightedB next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun obs => W (flux deletion choices.1 obs.2 theta.1 * obs.1,
          restore deletion choices.1 epsilon obs.2 theta.1))
  | .collisionSelect path site kind shape _free next =>
      unweightedB next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun obs => W (ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            obs.2 theta.1 * obs.1,
          ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon obs.2 theta.1))

/-- The recursive cross-section product read on a complete original state
of the extended co-spine: each selected head uses its canonical incoming
flux, every other tail reads the actual free-output state. -/
def selectedFluxB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  match spine with
  | .leaf _ _ => 1
  | .kept selection _ _ next => selectedFluxB next d epsilon (freeReader _ wf selection d state)
  | .thirtyThreeB selection _ _ next =>
      selectedFluxB next d epsilon (freeReader _ wf selection d state)
  | .normalSelect deletion _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            state.1) *
        selectedFluxB next d epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
  | .collisionSelect path site _ _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily path site).incomingPhasePair state.1) *
        selectedFluxB next d epsilon (freeReader _ path (Finset.univ.erase site) d state)

/-! ## The leaf pairing on the extended co-spine -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The remaining operator of the extended (9.66) for one word leaf.**
The extended refined co-spine on the target; its output target state is
read back as an ORIGINAL source state by the actual deletion clock
restoration, inside the leaf's original cell. -/
def wordPairingB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence →
      ℝ≥0∞) : ℝ≥0∞ :=
  unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices (targetFullCore output leaf)
    d epsilon theta
    (fun obs => restoredObservable (output.word.trace leaf.1) sourceSchedule sourcePresentations
      epsilon ((allEdgeCellCore output leaf).indicator (fun state => W (obs.1, state))) obs.2)

end

end Boltzmann.Estimates.Section92ActualWordPairingB
