module

public import Boltzmann.Estimates.ActualNormalORetainedClockBox
public import Boltzmann.Estimates.ActualUniformSpatialSectors

/-!
# Two retained original clock windows in one actual word

The first O step preserves the second window on its own free reader.
The second O step then consumes that SAME window. Thus the two original
coefficients multiply without replacing either clock or reinserting any
epsilon normalization. This is the two-O local product in (9.77), not a
classification of all good atoms or a sharp bound for an arbitrary word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualTwoClockBoxGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent
open ActualNormalORetainedClockBox ActualNormalOExternalClockBox
open scoped ENNReal

noncomputable section

variable {source target secondTarget : MoleculeData}

private abbrev freeOutput {M N : MoleculeData} (deletion : ODeletion M N) : MoleculeData :=
  generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

private abbrev normalThreeShape {M N : MoleculeData} (deletion : ODeletion M N) : Prop :=
  (generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ

/-- Both clock restrictions survive in the original test until their own
native integration. The remaining trace still has the actual twice-pulled
boxes, original graph and full signed clock/cap domain. -/
theorem two_normalKeep_clock_box_graph_bound (first : ODeletion source target) :
    let A := freeOutput first
    ∀ (second : ODeletion A secondTarget),
    let A₂ := freeOutput second
    ∀ (full : source.IsFull)
    (shape₁ : normalThreeShape first)
    (shape₂ : normalThreeShape second)
    (free : CutTree (A₂) (generalCutOutputData_wellFormed A second.sourceWellFormed
      (Finset.univ.erase second.site.atom) true)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    {d : ℕ} (_hd : 0 < d) {epsilon : ℝ} (_he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (_hL : 0 ≤ L)
    (later : (A₂).incidence.Atom) (upsilon₁ upsilon₂ : ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (_middlePresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A₂).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles next d),
    let middle := Selection.normalKeep second shape₂ free next
    let selection := Selection.normalKeep first shape₁ _ middle
    let full₁ := generalCutOutput_free_isFull source first.sourceWellFormed (Finset.univ.erase first.site.atom) full
    let full₂ := generalCutOutput_free_isFull A second.sourceWellFormed
      (Finset.univ.erase second.site.atom) full₁
    let j₁ := fun atom : (A).incidence.Atom =>
      (generalCutOutputAtomEquiv source first.sourceWellFormed (Finset.univ.erase first.site.atom) true atom).val
    let j₂ := fun atom : (A₂).incidence.Atom =>
      (generalCutOutputAtomEquiv A second.sourceWellFormed
        (Finset.univ.erase second.site.atom) true atom).val
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection selection d theta, output) ∈
          readbackGraph selection choices orientations full d epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        |output.2 first.site.atom - output.2 (j₁ second.site.atom)| ≤ epsilon ^ upsilon₁ ∧
        |output.2 (j₁ second.site.atom) - output.2 (j₁ (j₂ later))| ≤ epsilon ^ upsilon₂ ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A₂).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations full₂ d epsilon childPresentations ∧
        state ∈ edgePositionBox (A₂).incidence
          ((center ∘ originalFreeEdge source first.sourceWellFormed (Finset.univ.erase first.site.atom) full) ∘
            originalFreeEdge A second.sourceWellFormed (Finset.univ.erase second.site.atom) full₁)
          ((radius ∘ originalFreeEdge source first.sourceWellFormed (Finset.univ.erase first.site.atom) full) ∘
            originalFreeEdge A second.sourceWellFormed (Finset.univ.erase second.site.atom) full₁) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A₂).layers tau ∧
        ∀ edge : (A₂).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    let coefficient := fun upsilon : ℝ =>
      ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * epsilon ^ upsilon) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L)
    normalizedUnweightedTracePairing selection choices full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      (coefficient upsilon₁ * coefficient upsilon₂) *
        normalizedUnweightedTracePairing next choices full₂ d epsilon theta
          (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  intro A second A₂ full shape₁ shape₂ free next choices orientations d hd epsilon he
    tau L hL later upsilon₁ upsilon₂ center radius presentations middlePresentations
    childPresentations event theta middle selection full₁ full₂ j₁ j₂ chart whole inherited coefficient
  let retained : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
    {state | (parameterProjection middle d theta, state) ∈
        readbackGraph middle choices orientations full₁ d epsilon middlePresentations ∧
      state ∈ edgePositionBox (A).incidence
        (center ∘ originalFreeEdge source first.sourceWellFormed (Finset.univ.erase first.site.atom) full)
        (radius ∘ originalFreeEdge source first.sourceWellFormed (Finset.univ.erase first.site.atom) full) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
      (∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
      |state.2 second.site.atom - state.2 (j₂ later)| ≤ epsilon ^ upsilon₂}
  have firstStep : normalizedUnweightedTracePairing selection choices full d epsilon theta
      (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      coefficient upsilon₁ * normalizedUnweightedTracePairing middle choices full₁
        d epsilon theta (fun obs => retained.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    exact normalKeep_retained_clock_box_graph_bound first full shape₁ _ middle
      choices orientations hd he tau L hL second.site.atom (j₂ later) upsilon₁ upsilon₂
      center radius presentations middlePresentations event theta
  have secondStep : normalizedUnweightedTracePairing middle choices full₁ d epsilon theta
      (fun obs => retained.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      coefficient upsilon₂ * normalizedUnweightedTracePairing next choices full₂
        d epsilon theta (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    have known := normalKeep_external_clock_box_graph_bound second full₁ shape₂ free next
      choices orientations hd he tau L hL later upsilon₂
      (center ∘ originalFreeEdge source first.sourceWellFormed (Finset.univ.erase first.site.atom) full)
      (radius ∘ originalFreeEdge source first.sourceWellFormed (Finset.univ.erase first.site.atom) full)
      middlePresentations childPresentations Set.univ theta
    simpa only [Set.mem_univ, and_true] using known
  exact (firstStep.trans (mul_le_mul' le_rfl secondStep)).trans_eq
    (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates.ActualTwoClockBoxGain
