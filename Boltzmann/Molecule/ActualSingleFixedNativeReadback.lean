module

public import Boltzmann.Molecule.ActualSingleFixedNativeChart

/-!
# Literal ALL-fixed readback of actual single-fixed native kernels


Locked Definition7.3 and Proposition9.2(1),(4), printed64--65 and77--78.
The external parameters may be original fixed coordinates. The native
ALL-fixed chart preserves the literal reader at EVERY raw configuration,
not merely almost everywhere in ambient volume. On EACH native source
fiber, actual retained-side readback then returns the supplied ALL-fixed
tuple. This justifies freezing any function of the original fixed tuple
when applying a uniform external-parameter estimate.

The hypotheses are exactly the derived original singleton fixed carrier,
the existing schedule/path/family, and the original real epsilon. All
dimensions and all real epsilon are allowed by these readback identities.
No source finiteness, positivity, probability normalization, source law,
test regularity or singular restriction of ambient AE data is assumed.
The top and bottom sources remain distinct, and no physical Delta or
new analytic estimate is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedNativeReadback

open MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration

noncomputable section

/-- The inverse native bottom chart recovers the same literal fixed reader. -/
theorem bottomChart_symm_reader
    {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).bottomEdgeAtSlot 0)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d).symm
        (fixedBottomReader state) = definition73RestrictFixedPhase d M state.1 := by
  let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
  apply chart.injective
  rw [chart.apply_symm_apply]
  rfl

/-- The inverse native top chart recovers the same literal fixed reader. -/
theorem topChart_symm_reader
    {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).topEdgeAtSlot 0)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d).symm
        (fixedTopReader state) = definition73RestrictFixedPhase d M state.1 := by
  let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
  apply chart.injective
  rw [chart.apply_symm_apply]
  rfl

/-- EVERY native fixed-bottom source fiber retains ALL original fixed parameters. -/
theorem nativeBottomKernel_ae_readback
    {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).bottomEdgeAtSlot 0)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d M) :
    let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
    ∀ᵐ state ∂((retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
        chart chart.measurable) fixed,
      definition73RestrictFixedPhase d M state.1 = fixed := by
  let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
  change ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed), _
  filter_upwards [retainedFixedBottomKernel_ae_readback
    schedule hpath presentations epsilon (chart fixed)] with state readback
  rw [← bottomChart_symm_reader atom presentations fixed_shape state, readback]
  exact chart.symm_apply_apply fixed

/-- EVERY native fixed-top source fiber retains ALL original fixed parameters. -/
theorem nativeTopKernel_ae_readback
    {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).topEdgeAtSlot 0)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d M) :
    let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
    ∀ᵐ state ∂((retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
        chart chart.measurable) fixed,
      definition73RestrictFixedPhase d M state.1 = fixed := by
  let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
  change ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed), _
  filter_upwards [retainedFixedTopKernel_ae_readback
    schedule hpath presentations epsilon (chart fixed)] with state readback
  rw [← topChart_symm_reader atom presentations fixed_shape state, readback]
  exact chart.symm_apply_apply fixed

end

end Boltzmann.Molecule.ActualSingleFixedNativeReadback
