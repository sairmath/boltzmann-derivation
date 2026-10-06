module

public import Boltzmann.Molecule.ActualMixedUnweightedTrace
public import Boltzmann.Molecule.ActualMixedParameterGraphMajorant

/-!
# Extract the same finite common prefactor from the actual mixed word

The real prefactor B in the original P9.8 consumer is finite. Its ofReal
can therefore be moved through each actual nonnegative integral without
a measurable-test premise. All native kernels, their current inputs, the
selected restores and epsilon factors retain their original positions.
The actual graph-test corollary prepares B times the projected-clock volume
for the existing simultaneous bound; it never divides by B or a density.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedCommonScalar

open Classical MeasureTheory
open ActualProfileCutTree ActualGeneralFreeFullness ActualNativeFreeSpine
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

private theorem kept_scalar
    {X Y : Type*} [MeasurableSpace Y]
    (c : ℝ≥0∞) (finite : c ≠ ⊤)
    (R : (ℝ≥0∞ × X → ℝ≥0∞) → ℝ≥0∞)
    (homogeneous : ∀ U, R (fun obs => c * U obs) = c * R U)
    (factor : ℝ≥0∞) (K : X → Measure Y) (W : ℝ≥0∞ × Y → ℝ≥0∞) :
    R (fun obs => factor * ∫⁻ output, c * W (obs.1, output) ∂K obs.2) =
      c * R (fun obs => factor * ∫⁻ output, W (obs.1, output) ∂K obs.2) := by
  calc
    _ = R (fun obs => c * (factor * ∫⁻ output, W (obs.1, output) ∂K obs.2)) := by
      apply congrArg R
      funext obs
      rw [lintegral_const_mul' c _ finite]
      exact mul_left_comm factor c _
    _ = _ := homogeneous _

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Finite-scalar homogeneity of the SAME complete mixed retained word.
The observable can be arbitrary, including infinite and nonmeasurable
values. Only the extracted scalar is finite. -/
theorem normalizedUnweightedTracePairing_const_mul
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (c : ℝ≥0∞) (finite : c ≠ ⊤) :
    ∀ (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d)
      (W : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      normalizedUnweightedTracePairing selection choices full d epsilon theta
          (fun obs => c * W obs) =
        c * normalizedUnweightedTracePairing selection choices full d epsilon theta W := by
  induction selection with
  | leaf data wf =>
      intro full choices theta W
      simp only [normalizedUnweightedTracePairing]
      rw [lintegral_const_mul' c _ finite]
      exact mul_left_comm _ c _
  | normalKeep deletion shape free next ih =>
      intro full choices theta W
      exact kept_scalar c finite _
        (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta)
        _ (normalStepKernel deletion full shape d epsilon) W
  | normalSelect deletion shape free next ih =>
      intro full choices theta W
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices theta W
      exact kept_scalar c finite _
        (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta)
        _ (sameSideStepKernel deletion full shape sameSide d epsilon) W
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices theta W
      exact kept_scalar c finite _
        (ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) choices theta)
        _ (mixedStepKernel deletion full shape upper lower upperSide lowerSide
          upperFixed lowerFixed d epsilon) W
  | collisionKeep path site kind shape free next ih =>
      intro full choices theta W
      exact kept_scalar c finite _
        (ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2 theta)
        _ (ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
          d epsilon) W
  | collisionSelect path site kind shape free next ih =>
      intro full choices theta W
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices.2 theta.2 _

/-- Extract the actual real common B from the SAME retained graph test.
In particular Q may itself contain the unchanged literal input, radius
indicator and compensating exponential. No graph/support hypothesis is added. -/
theorem graph_test_ofReal_mul
    (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection) (full : data.IsFull)
    (d : ℕ) (epsilon B : ℝ) (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    normalizedUnweightedTracePairing selection choices full d epsilon theta
        (fun obs => if (parameterProjection selection d theta, obs.2) ∈
            readbackGraph selection choices orientations full d epsilon presentations then
          ENNReal.ofReal B * Q obs.2 else 0) =
      ENNReal.ofReal B * normalizedUnweightedTracePairing selection choices full d epsilon theta
        (fun obs => if (parameterProjection selection d theta, obs.2) ∈
            readbackGraph selection choices orientations full d epsilon presentations then
          Q obs.2 else 0) := by
  have same : (fun obs : ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      if (parameterProjection selection d theta, obs.2) ∈
          readbackGraph selection choices orientations full d epsilon presentations then
        ENNReal.ofReal B * Q obs.2 else 0) =
      (fun obs => ENNReal.ofReal B *
        if (parameterProjection selection d theta, obs.2) ∈
            readbackGraph selection choices orientations full d epsilon presentations then
          Q obs.2 else 0) := by
    funext obs
    split_ifs <;> simp only [mul_zero]
  rw [same]
  exact normalizedUnweightedTracePairing_const_mul selection d epsilon
    (ENNReal.ofReal B) ENNReal.ofReal_ne_top full choices theta _

end

end Boltzmann.Molecule.ActualMixedCommonScalar
