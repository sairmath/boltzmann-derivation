module

public import Boltzmann.Molecule.ActualLiteralSelectedFreeSpineAngular
public import Boltzmann.Molecule.ActualNormalThreeNormalization

/-!
# The actual epsilon factor stays on each retained native spine operator

Normalize the SAME selected mask, not just its leaf. Every kept node carries
its actual fixed child's associated epsilon factor on the complete native
continuation. The leaf carries its own factor. A selected normal-three node
uses the exact original/free cancellation with its one angular surface
factor, leaving the SAME flux and restoration at that position.

The recursive definition is independent of the outer original prefactor.
Its equality with that prefactor is proved from actual general-cut factor
multiplication and finite scalar homogeneity, without cancelling an integral
or asserting finite mass. The literal original input then consumes this
identity through C2304's already proved complete source chart.

Scope: separated selected normal nodes of the existing actual O free spine.
No arbitrary C/fixed-subtree coverage, fixed-theta source equality, or final
trace-flux identification is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineNormalization

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputNormalization
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualSelectedFreeSpineAngular ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- The normalization is attached recursively to the genuine leaf and
kept fixed-child operators. No outer-factor-times-pairing definition is
used, and selected nodes introduce neither a retained kernel nor a second
flux. Their one fixed-child factor has the proved surface cancellation. -/
def normalizedPairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles mask d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match mask with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, Q state ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free _rest next =>
      normalizedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂normalStepKernel deletion full shape d epsilon state)
  | .normalSelect deletion _shape _free _rest next =>
      normalizedPairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | .sameSideTwo deletion shape sameSide _free _rest next =>
      normalizedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output
            ∂sameSideStepKernel deletion full shape sameSide d epsilon state)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      _free _rest next =>
      normalizedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output
            ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
              upperFixed lowerFixed d epsilon state)

private theorem ofReal_cut_factor_product
    (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom) (d : ℕ)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source wf selection true).incidence epsilon) *
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData source wf selection false).incidence epsilon) := by
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData source wf selection true).incidence epsilon :=
    zpow_nonneg he.le _
  rw [← generalCutOutput_associatedEpsilonFactor_mul source wf selection d he.ne',
    ENNReal.ofReal_mul nonnegative]

/-- Pointwise normalization of the SAME recursive continuation. Kept
fixed factors are distributed, not removed. Only the geometrically proved
normal-three surface factor cancels at a selected node. Infinite integral
values are allowed throughout, and no measurability premise is needed for
this finite-scalar identity. -/
theorem originalFactor_mul_selectedPairing_eq_normalized
    (mask : Mask spine) (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ (full : data.IsFull) (choices : Choices mask) (theta : Angles mask d)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask) *
          selectedPairing mask choices full d epsilon theta Q =
        normalizedPairing mask choices full d epsilon theta Q := by
  induction mask with
  | leaf data wf =>
      intro full choices theta Q
      simp only [selectedCount, pow_zero, mul_one, selectedPairing, normalizedPairing]
  | normalKeep deletion shape free rest next ih =>
      intro full choices theta Q
      dsimp only [selectedCount, selectedPairing, normalizedPairing]
      rw [← ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta]
      rw [selectedPairing_const_mul next d epsilon
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta _ ENNReal.ofReal_ne_top]
      rw [ofReal_cut_factor_product _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      ac_rfl
  | normalSelect deletion shape free rest next ih =>
      intro full choices theta Q
      dsimp only [selectedCount, selectedPairing, normalizedPairing]
      rw [← ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2]
      rw [pow_succ', ← mul_assoc,
        ActualNormalThreeNormalization.ofReal_original_mul_surfaceScalar deletion shape d he]
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices theta Q
      dsimp only [selectedCount, selectedPairing, normalizedPairing]
      rw [← ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta]
      rw [selectedPairing_const_mul next d epsilon
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta _ ENNReal.ofReal_ne_top]
      rw [ofReal_cut_factor_product _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      ac_rfl
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices theta Q
      dsimp only [selectedCount, selectedPairing, normalizedPairing]
      rw [← ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta]
      rw [selectedPairing_const_mul next d epsilon
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta _ ENNReal.ofReal_ne_top]
      rw [ofReal_cut_factor_product _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d he]
      ac_rfl

/-- Distribute the original prefactor through the extracted angular
pairing to the actual normalized native operators. No retained fixed-child
factor or leaf factor is suppressed, and no integral is cancelled. -/
theorem originalFactor_mul_angularPairing_eq_normalized
    (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask) *
        angularPairing mask choices full d epsilon Q =
      ∫⁻ theta, normalizedPairing mask choices full d epsilon theta Q
        ∂selectedAngleMeasure mask d := by
  let c : ℝ≥0∞ := ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask
  have finite : c ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  change c * (∫⁻ theta, selectedPairing mask choices full d epsilon theta Q
    ∂selectedAngleMeasure mask d) = _
  rw [← lintegral_const_mul' _ _ finite]
  apply lintegral_congr
  intro theta
  exact originalFactor_mul_selectedPairing_eq_normalized mask d he full choices theta Q

/-- Complete actual source with the original prefactor equals the outer
selected angles applied to the independently normalized kept native word.
The same geometric choices precede all analytic inputs. -/
theorem exists_original_eq_normalized_selected_angular
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ choices : Choices mask, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ theta, normalizedPairing mask choices full d epsilon theta Q
          ∂selectedAngleMeasure mask d := by
  obtain ⟨choices, source⟩ :=
    exists_lintegral_original_eq_selected_angular mask full schedule presentations
  refine ⟨choices, ?_⟩
  intro d hd epsilon he Q hQ
  rw [source d hd epsilon he Q hQ, ← mul_assoc]
  exact originalFactor_mul_angularPairing_eq_normalized mask choices full d he Q

/-- Literal equation-(7.8) input and the SAME measurable event under the
original real-time zero extension. C2304 supplies its true complete chart
and source pairing; the present theorem only distributes the actual epsilon
normalization to each retained native operator and the leaf. -/
theorem exists_literal_indicator_eq_normalized_selected_native_angular
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ choices : Choices mask, ∀ (d : ℕ), 0 < d →
      ∀ (lowest : 1 ≤ data.layers.bounds.ellLo)
      (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
      (fA : ApproximateOneParticleDensity d) (epsilon : ℝ), 0 < epsilon →
      ∀ (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
      (event : Set (Definition73RealAssociatedVariables d data.incidence)),
      MeasurableSet event →
      let originalQ := event.indicator (fun input => ENNReal.ofReal
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest labels tau fA initialLinks) input))
      let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)
      schedule.definition73FullRegularAssociatedLIntegral full wf.linePathWellFormed
          presentations epsilon originalQ =
        ∫⁻ theta, normalizedPairing mask choices full d epsilon theta allEdgeQ
          ∂selectedAngleMeasure mask d := by
  obtain ⟨choices, literal⟩ :=
    ActualLiteralSelectedFreeSpineAngular.exists_literal_indicator_eq_selected_native_angular
      mask full schedule presentations
  refine ⟨choices, ?_⟩
  intro d hd lowest labels tau fA epsilon he initialLinks event hevent originalQ allEdgeQ
  exact (literal d hd lowest labels tau fA epsilon he initialLinks event hevent).trans
    (originalFactor_mul_angularPairing_eq_normalized mask choices full d he allEdgeQ)

end

end Boltzmann.Molecule.ActualSelectedSpineNormalization
