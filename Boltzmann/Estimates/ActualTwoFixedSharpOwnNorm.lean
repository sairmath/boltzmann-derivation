module

public import Boltzmann.Molecule.Definition91ActualTwoFixedBottomEvaluation
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopEvaluation
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm

/-!
# Same-side original two-fixed sources use the SAME sharp test's own norm


Locked Proposition9.1(1), equations(9.2)--(9.4), printed75--77.
The existing actual retained-bottom and retained-top kernels already have
their genuine zero/Dirac evaluation. In the top C case that evaluation
uses the proved velocity/time reversal; the O case uses its unchanged law.
Neither kernel is replaced by the other at the same boundary input.

The SAME continuous compact original Q is cut by its literal strict-time
domain. The existing ambient theorem gives its OWN sharp norm as an
EVERY-point bound, including norm zero. Applying the actual source
evaluation proves EVERY-fixed integrability and pointwise control,
measurable output and coefficient-one native retained-parameter norm.
No supplied numerical B, source-L1 or singular ambient-AE trace is used.

Original fixed-iff-bottom/top hypotheses remain explicit here. The native
parameter carriers are the existing retained fixed-bottom/top carriers;
the separate ALL-fixed chart and actual component classification are not
assumed identified by definition. All natural dimensions and real epsilon
are retained. No physical Delta, grazing-contact, whole Proposition9.1,
general cutting or pointwise profile-limit assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoFixedSharpOwnNorm

open Classical MeasureTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The genuine original bottom-fixed source has coefficient one against
the SAME sharp raw test's own ambient norm, with integrability derived. -/
theorem bottom_measurable_integrable_and_native_norm_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (fixed_iff_bottom : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ M.IsBottomEnd edge)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let output := fun fixed : FixedBottomPhase d M =>
      definition73AssociatedEpsilonFactor d M epsilon * ∫ state, sharpQ state ∂source fixed
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed : FixedBottomPhase d M,
        Integrable sharpQ (source fixed) ∧ |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedBottomPhase d M)) ≤
        eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
  let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
  let output := fun fixed : FixedBottomPhase d M =>
    definition73AssociatedEpsilonFactor d M epsilon * ∫ state, sharpQ state ∂source fixed
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have timeMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator timeMeasurable
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSharp.stronglyMeasurable.integral_kernel.measurable
  have pointwise (fixed : FixedBottomPhase d M) :
      Integrable sharpQ (source fixed) ∧ |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient :=
    ActualTwoFixedBottomEvaluation.integrable_and_abs_integral_le
      schedule presentations one fixed_iff_bottom epsilon fixed hpath sharpQ measurableSharp
      (lpNorm sharpQ ∞ rawAmbient) ambientFacts.2
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) := by
      rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
      apply eLpNormEssSup_le_of_ae_bound
      exact Filter.Eventually.of_forall fun fixed => by
        simpa only [Real.norm_eq_abs] using (pointwise fixed).2
    _ = eLpNorm sharpQ ∞ rawAmbient := ofReal_lpNorm ambientFacts.1

/-- The genuine original top-fixed source has the same coefficient-one
conclusion using its OWN reverse-C/unchanged-O law, not bottom relabeling. -/
theorem top_measurable_integrable_and_native_norm_le
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (fixed_iff_top : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ M.IsTopEnd edge)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed : FixedTopPhase d M =>
      definition73AssociatedEpsilonFactor d M epsilon * ∫ state, sharpQ state ∂source fixed
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed : FixedTopPhase d M,
        Integrable sharpQ (source fixed) ∧ |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let output := fun fixed : FixedTopPhase d M =>
    definition73AssociatedEpsilonFactor d M epsilon * ∫ state, sharpQ state ∂source fixed
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have timeMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator timeMeasurable
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSharp.stronglyMeasurable.integral_kernel.measurable
  have pointwise (fixed : FixedTopPhase d M) :
      Integrable sharpQ (source fixed) ∧ |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient :=
    ActualTwoFixedTopEvaluation.integrable_and_abs_integral_le
      schedule hpath presentations one fixed_iff_top epsilon fixed sharpQ measurableSharp
      (lpNorm sharpQ ∞ rawAmbient) ambientFacts.2
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) := by
      rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
      apply eLpNormEssSup_le_of_ae_bound
      exact Filter.Eventually.of_forall fun fixed => by
        simpa only [Real.norm_eq_abs] using (pointwise fixed).2
    _ = eLpNorm sharpQ ∞ rawAmbient := ofReal_lpNorm ambientFacts.1

end

end Boltzmann.Molecule.ActualTwoFixedSharpOwnNorm
