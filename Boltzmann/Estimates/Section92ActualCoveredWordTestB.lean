module

public import Boltzmann.Estimates.Section92ActualWordPairingB
public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordAlgebra
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The Covered graph-masked test on the extended co-spine

The `{33B}`-carrying analog of `coveredGraphOriginalTest` and
`coveredGraphRestoredTest` (`Section92ActualCanonicalPrefixJoint`): the
literal Covered source under its SAME original word cell and the
extended-co-spine parameter graph `wordReadbackGraphB`. Its original
support and single gain stay; the test is jointly measurable. No
`NoThirtyThreeB` is assumed; no integral bound or rate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordTestB

open Classical MeasureTheory Boltzmann.Molecule
open Boltzmann.HardSphere Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB
open ActualProfileCutTree ActualODeletionPrefixClockBlock
open Section92ActualWordReadbackB Section92ActualCoveredOriginalPlusSource
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The literal Covered source under its SAME original word cell and the
extended fixed-theta parameter graph. Its original support and single
gain stay. -/
def coveredGraphOriginalTestB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (allEdgeCellCore output leaf).indicator fun original =>
    if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, original) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
      coveredPlusPayload p hd two f0 finite input original else 0

/-- The actual deletion restoration of this same graph-masked source on
the extended co-spine. -/
def coveredGraphRestoredTestB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    (coveredGraphOriginalTestB p hd two f0 finite output leaf select noTwo choices orientations
      theta)

/-- The extended graph-masked source is measurable. -/
theorem measurable_original_graph_testB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredGraphOriginalTestB p hd two f0 finite output leaf select noTwo choices
      orientations theta) := by
  have graph : MeasurableSet
      {original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, original) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  exact ((measurable_coveredPlusPayload p hd two f0 finite input beta q ell before highest).ite
    graph measurable_const).indicator (measurableSet_allEdgeCellCore output leaf)

end

end Boltzmann.Estimates.Section92ActualCoveredWordTestB
